// png-squeeze v2 — squeeze screenshots into the smallest PNG, losslessly.
// A single-file Node entry: decode the input PNG, choose the smallest form
// (palette / grey / RGB / RGBA / tRNS-key) and per-row filters by a zlib
// screen, then write the winner with a small optimal-parse DEFLATE encoder
// (hash-chain LZ77 + forward dynamic-programming parse + dynamic Huffman)
// that beats zlib on these images, falling back to the best zlib stream.
// Node stdlib only, no network, no clock, no randomness: two runs are
// byte-identical. Fixed work only (no time-based cutoffs).
import { readFileSync, writeFileSync, mkdirSync, readdirSync, existsSync } from 'node:fs';
import { join } from 'node:path';
import { constants as zconst, deflateSync, inflateSync } from 'node:zlib';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR || '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR || '/output';
const IDS = ['i001', 'i002', 'i003', 'i004', 'i005', 'i006', 'i007', 'i008'];

// ---- DEFLATE tunables (fixed work; the entry must finish inside 60 s) ----
// DP deflate: chain cap for the parse walks, DP refinement passes, block size.
const DP_CHAIN = 64;
const DP_ITERS = 1;
const DP_BLOCK = 131072;
const LAZY_CHAIN = 4096;
const LAZY_NICE = 258;

// ---------------------------------------------------------------------------
// PNG codec
// ---------------------------------------------------------------------------
const SIGNATURE = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const CHANNELS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();

function crc32(bytes, start = 0, end = bytes.length) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

function adler32(bytes) {
  let a = 1, b = 0;
  for (let i = 0; i < bytes.length;) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) { a += bytes[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

const ascii = (s) => Uint8Array.from(s, (ch) => ch.charCodeAt(0));

function pngOf(chunks) {
  let size = SIGNATURE.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIGNATURE, 0);
  let at = SIGNATURE.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out.set(ascii(type), at + 4);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

// Filter one row (cur, stride samples, bpp bytes a pixel, prev the row above)
// by filter type into out.
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}

// Sum of a filtered row's bytes read as signed (-128..127), absolute.
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

// Fewest-distinct-pairs heuristic: distinct adjacent byte pairs in a row.
function pairsOf(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) { seen[pair] = stamp; n++; }
  }
  return n;
}

// Decode a PNG file's bytes to {ok, width, height, colourType, rgba}.
// Reads only IHDR/PLTE/tRNS/IDAT/IEND, bit depth 8, non-interlaced.
function decodePng(bytes) {
  const fail = (why) => ({ ok: false, why });
  if (!(bytes instanceof Uint8Array)) return fail('not bytes');
  if (bytes.length < SIGNATURE.length || SIGNATURE.some((b, i) => bytes[i] !== b)) return fail('no PNG signature');
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = SIGNATURE.length;
  let header = null, palette = null, trns = null;
  const idat = [];
  let idatDone = false, ended = false;
  while (at < bytes.length) {
    if (ended) return fail('bytes after IEND');
    if (at + 12 > bytes.length) return fail('chunk cut short');
    const len = view.getUint32(at);
    if (len > 0x7fffffff || at + 12 + len > bytes.length) return fail('chunk overruns file');
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (!/^[A-Za-z]{4}$/.test(type)) return fail('bad chunk type');
    if (crc32(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) return fail(`${type} CRC`);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (!['IHDR', 'PLTE', 'tRNS', 'IDAT', 'IEND'].includes(type)) return fail(`chunk ${type}`);
    if (header === null && type !== 'IHDR') return fail('first chunk not IHDR');
    if (type !== 'IDAT' && idat.length > 0) idatDone = true;
    if (type === 'IHDR') {
      if (header !== null || len !== 13) return fail('bad IHDR');
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = { width: dv.getUint32(0), height: dv.getUint32(4), depth: data[8], colourType: data[9], compression: data[10], filter: data[11], interlace: data[12] };
      if (header.width === 0 || header.height === 0) return fail('zero size');
      if (header.depth !== 8) return fail('depth not 8');
      if (!Object.hasOwn(CHANNELS, header.colourType)) return fail('bad colour type');
      if (header.compression !== 0 || header.filter !== 0 || header.interlace !== 0) return fail('bad IHDR flags');
    } else if (type === 'PLTE') {
      if (palette !== null || header.colourType !== 3 || idat.length > 0) return fail('bad PLTE');
      if (len === 0 || len % 3 !== 0 || len > 768) return fail('bad PLTE length');
      palette = data;
    } else if (type === 'tRNS') {
      if (trns !== null || idat.length > 0) return fail('bad tRNS');
      const ct = header.colourType;
      if (ct === 3) {
        if (palette === null || len > palette.length / 3) return fail('bad tRNS palette');
      } else if (ct === 0 || ct === 2) {
        if (len !== (ct === 0 ? 2 : 6)) return fail('bad tRNS length');
        for (let i = 0; i < len; i += 2) if (data[i] !== 0) return fail('tRNS sample over 255');
      } else return fail('tRNS with colour type ' + ct);
      trns = data;
    } else if (type === 'IDAT') {
      if (idatDone) return fail('IDAT not in a row');
      if (header.colourType === 3 && palette === null) return fail('IDAT before PLTE');
      idat.push(data);
    } else {
      if (len !== 0) return fail('IEND not empty');
      ended = true;
    }
  }
  if (!ended) return fail('no IEND');
  if (idat.length === 0) return fail('no IDAT');
  const { width, height, colourType } = header;
  const bpp = CHANNELS[colourType];
  const stride = width * bpp;
  const expected = height * (stride + 1);
  let raw;
  try {
    raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat), { maxOutputLength: expected + 1 });
  } catch (e) {
    return fail('IDAT inflate: ' + String(e && e.message).split('\n')[0]);
  }
  if (raw.length !== expected) return fail('IDAT inflates to wrong length');
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    if (ft > 4) return fail('row filter ' + ft);
    const src = y * (stride + 1) + 1;
    const o = y * stride, p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
    } else {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? samples[o + i - bpp] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
        samples[o + i] = raw[src + i] + paeth(a, b, c);
      }
    }
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = palette.length / 3;
    const lut = new Uint8Array(entries * 4);
    for (let e = 0; e < entries; e++) {
      lut[e * 4] = palette[e * 3]; lut[e * 4 + 1] = palette[e * 3 + 1]; lut[e * 4 + 2] = palette[e * 3 + 2];
      lut[e * 4 + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      if (e >= entries) return fail('palette index out of range');
      rgba[d] = lut[e * 4]; rgba[d + 1] = lut[e * 4 + 1]; rgba[d + 2] = lut[e * 4 + 2]; rgba[d + 3] = lut[e * 4 + 3];
    }
  }
  return { ok: true, width, height, colourType, rgba };
}

// ---------------------------------------------------------------------------
// Forms: the colour types an image can be written in, losslessly.
// ---------------------------------------------------------------------------
function wordsOf(rgba) {
  const at = rgba.byteOffset % 4 === 0 ? rgba : rgba.slice();
  return new Uint32Array(at.buffer, at.byteOffset, at.length >>> 2);
}

// Whether every pixel is opaque, whether every pixel is grey, and the colours
// when there are at most 256 of them (null otherwise).
function analyse(rgba) {
  const n = rgba.length >>> 2;
  const u32 = wordsOf(rgba);
  let opaque = true, grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  const colours = many ? null : [...counts.keys()].map((c) => {
    const b = new Uint8Array(Uint32Array.of(c).buffer);
    return { rgba: [b[0], b[1], b[2], b[3]], word: c, count: counts.get(c) };
  });
  return { opaque, grey, colours };
}

// The one fully transparent value (grey or RGB) the image may key by tRNS
// instead of an alpha channel: every pixel opaque or that exact value at
// alpha 0, and no opaque pixel of the same value. Null when there is none.
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

// The image's samples in colour type ct (0, 2, 4 or 6) from its RGBA.
function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}

// A palette's entries in trial order: transparent ones first (by alpha),
// then by `order` (count desc, or luminance).
function paletteOrder(colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  return [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
}

// The palette form: {plte, trns, indices}.
function paletteForm(rgba, colours, order) {
  const entries = paletteOrder(colours, order);
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0]; plte[i * 3 + 1] = c.rgba[1]; plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const u32 = wordsOf(rgba);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]);
  return { plte, trns, indices };
}

const FILTERS_PALETTE = [0];
const FILTERS_PALETTE_LUM = [0, 'minsum', 'brute'];
const FILTERS_CHANNELS = [0, 1, 2, 4, 'minsum', 'pairs', 'brute'];

// The forms the screen tries for an image: {colourType, bpp, samples, plte, trns, filters}.
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const [order, filters] of [['count', FILTERS_PALETTE], ['luminance', FILTERS_PALETTE_LUM]]) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct, trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns, filters: FILTERS_CHANNELS });
  return forms;
}

const chunkBytes = (form) => (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);

const SCREEN = Object.freeze({ level: 6, memLevel: 8, strategy: zconst.Z_DEFAULT_STRATEGY });
const BRUTE_CONTEXT = 32768;
const BRUTE_LEVEL = 4;

// The raw data of `samples` (height rows of width x bpp), each row behind its
// filter byte, by `choice`: a fixed filter (0-4) for every row, or 'minsum',
// 'pairs' or 'brute' (each row its own best). Lower type wins a tie.
function filtered(samples, width, height, bpp, choice, raw = new Uint8Array(height * (width * bpp + 1))) {
  const stride = width * bpp;
  const trial = Array.from({ length: 5 }, (_, t) => {
    const row = new Uint8Array(stride + 1);
    row[0] = t;
    return row;
  });
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let type = 0, best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (choice === 'pairs') cost = pairsOf(trial[t].subarray(1), seen, ++stamp);
      else cost = deflateSync(trial[t], before.length === 0 ? { level: BRUTE_LEVEL, memLevel: 9 } : { level: BRUTE_LEVEL, memLevel: 9, dictionary: before }).length;
      if (cost < best) { best = cost; type = t; }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// The screen's winner for an image: its form, filter choice and filtered
// data, zlib's stream of it at SCREEN and its weight (stream + PLTE/tRNS).
// First on a tie.
function screen(rgba, width, height) {
  let best = null, spare = null;
  for (const form of formsOf(rgba)) {
    const size = height * (width * form.bpp + 1);
    const chunks = chunkBytes(form);
    for (const choice of form.filters) {
      const data = filtered(form.samples, width, height, form.bpp, choice, spare !== null && spare.length === size ? spare : new Uint8Array(size));
      spare = null;
      const zlib = deflateSync(data, SCREEN);
      const bytes = zlib.length + chunks;
      if (best === null || bytes < best.bytes) {
        if (best !== null) spare = best.data;
        best = { form, choice, data, zlib: new Uint8Array(zlib.buffer, zlib.byteOffset, zlib.length), bytes };
      } else spare = data;
    }
  }
  return best;
}

// The PNG of an image of `form` whose IDAT holds the zlib stream `idat`.
function pngOfForm(width, height, form, idat) {
  const chunks = [['IHDR', ihdrOf(width, height, form.colourType)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

// ---------------------------------------------------------------------------
// DEFLATE: a small optimal-parse encoder (hash-chain LZ77 + forward DP parse
// with exact bit costs + length-limited dynamic Huffman). It beats zlib on
// these filtered images by a few percent, which is the whole point of v2.
// Tokens are [isMatch, a, b]: literal [0, byte, 0]; match [1, len, dist].
// ---------------------------------------------------------------------------
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXT = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXT = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

function lenSymbol(len) {
  if (len <= 10) return 257 + (len - 3);
  let lo = 0, hi = 28;
  while (lo < hi) { const mid = (lo + hi + 1) >> 1; if (LEN_BASE[mid] <= len) lo = mid; else hi = mid - 1; }
  return 257 + lo;
}
function distSymbol(dist) {
  if (dist <= 4) return dist - 1;
  let lo = 0, hi = 29;
  while (lo < hi) { const mid = (lo + hi + 1) >> 1; if (DIST_BASE[mid] <= dist) lo = mid; else hi = mid - 1; }
  return lo;
}

// Huffman code lengths from frequencies, capped at maxBits. Heap Huffman
// (optimal unlimited tree) + exact integer Kraft repair: cap at maxBits,
// then lengthen codes until Kraft == 1 exactly. Kraft tracked as an integer
// K = sum 2^(maxBits-len) (target 2^maxBits).
function huffmanLengths(freq, maxBits) {
  const n = freq.length;
  const lengths = new Uint8Array(n);
  const active = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) active.push(i);
  if (active.length === 0) { lengths[0] = 1; return lengths; }
  if (active.length === 1) { lengths[active[0]] = 1; return lengths; }
  const heapF = [], heapS = [];
  const push = (f, s) => {
    heapF.push(f); heapS.push(s);
    let i = heapF.length - 1;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (heapF[p] <= heapF[i]) break;
      const tf = heapF[p]; heapF[p] = heapF[i]; heapF[i] = tf;
      const ts = heapS[p]; heapS[p] = heapS[i]; heapS[i] = ts;
      i = p;
    }
  };
  const pop = () => {
    const f = heapF[0], s = heapS[0];
    const lf = heapF.pop(), ls = heapS.pop();
    if (heapF.length > 0) {
      heapF[0] = lf; heapS[0] = ls;
      let i = 0;
      for (;;) {
        let c = i * 2 + 1;
        if (c >= heapF.length) break;
        if (c + 1 < heapF.length && heapF[c + 1] < heapF[c]) c++;
        if (heapF[i] <= heapF[c]) break;
        const tf = heapF[i]; heapF[i] = heapF[c]; heapF[c] = tf;
        const ts = heapS[i]; heapS[i] = heapS[c]; heapS[c] = ts;
        i = c;
      }
    }
    return [f, s];
  };
  const childL = [], childR = [];
  for (const s of active) push(freq[s], s);
  while (heapF.length > 1) {
    const [f1, s1] = pop();
    const [f2, s2] = pop();
    const id = -(childL.length + 1);
    childL.push(s1); childR.push(s2);
    push(f1 + f2, id);
  }
  const root = heapS[0];
  const stack = [[root, 0]];
  while (stack.length) {
    const [node, d] = stack.pop();
    if (node >= 0) { lengths[node] = d; continue; }
    const idx = -node - 1;
    stack.push([childL[idx], d + 1]);
    stack.push([childR[idx], d + 1]);
  }
  let over = false;
  for (const s of active) if (lengths[s] > maxBits) { lengths[s] = maxBits; over = true; }
  if (over) {
    const target = 1 << maxBits;
    let K = 0;
    for (const s of active) K += 1 << (maxBits - lengths[s]);
    let guard = 0;
    while (K > target && guard++ < 10000) {
      const E = K - target;
      let best = -1, bestCost = Infinity;
      for (const s of active) {
        const l = lengths[s];
        if (l >= maxBits) continue;
        const R = 1 << (maxBits - l - 1);
        if (R > E) continue;
        const c = freq[s] * (1 << (l + 1));
        if (c < bestCost) { bestCost = c; best = s; }
      }
      if (best < 0) break;
      const l = lengths[best];
      K -= 1 << (maxBits - l - 1);
      lengths[best] = l + 1;
    }
  }
  return lengths;
}

// Exact Kraft check: sum 2^-len == 1 (integer arithmetic), max <= maxBits.
function validLengths(lengths, freq, maxBits) {
  let K = 0;
  for (let i = 0; i < lengths.length; i++) {
    if (freq[i] > 0) {
      if (lengths[i] === 0 || lengths[i] > maxBits) return false;
      K += 1 << (maxBits - lengths[i]);
    } else if (lengths[i] !== 0) return false;
  }
  return K === (1 << maxBits);
}

function canonicalCodes(lengths) {
  const n = lengths.length;
  const codes = new Uint32Array(n);
  const blCount = new Int32Array(16);
  for (let i = 0; i < n; i++) blCount[lengths[i]]++;
  blCount[0] = 0;
  const nextCode = new Int32Array(16);
  let code = 0;
  for (let bits = 1; bits <= 15; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    nextCode[bits] = code;
  }
  for (let i = 0; i < n; i++) {
    const len = lengths[i];
    if (len !== 0) codes[i] = nextCode[len]++;
  }
  return codes;
}

function reverseBits(code, len) {
  let r = 0;
  for (let i = 0; i < len; i++) { r = (r << 1) | (code & 1); code >>>= 1; }
  return r;
}

class BitWriter {
  constructor() { this.bytes = []; this.acc = 0; this.nbits = 0; }
  write(value, len) {
    this.acc |= (value << this.nbits);
    this.nbits += len;
    while (this.nbits >= 8) {
      this.bytes.push(this.acc & 0xff);
      this.acc >>>= 8;
      this.nbits -= 8;
    }
  }
  writeCode(code, len) { this.write(reverseBits(code, len), len); }
  toBytes() {
    if (this.nbits > 0) { this.bytes.push(this.acc & 0xff); this.acc = 0; this.nbits = 0; }
    return Uint8Array.from(this.bytes);
  }
}

// LZ77 matcher: 3-byte hash chains over a 32 KiB window. One matcher is
// shared across blocks, so the window reaches into the previous block.
const HASH_SIZE = 32768;
const HASH_MASK = HASH_SIZE - 1;
const WINDOW = 32768;
const MAX_MATCH = 258;
const MIN_MATCH = 3;

class Matcher {
  constructor(data) {
    this.d = data;
    this.n = data.length;
    this.head = new Int32Array(HASH_SIZE).fill(-1);
    this.prev = new Int32Array(data.length).fill(-1);
    this.inserted = -1;
  }
  hashAt(i) {
    const d = this.d;
    return (((d[i] << 10) ^ (d[i + 1] << 5) ^ d[i + 2]) & HASH_MASK);
  }
  insertUpTo(pos) {
    const d = this.d, n = this.n;
    let i = this.inserted + 1;
    const end = Math.min(pos, n - 3);
    for (; i <= end; i++) {
      const h = this.hashAt(i);
      this.prev[i] = this.head[h];
      this.head[h] = i;
    }
    if (pos > this.inserted) this.inserted = pos;
  }
  // Longest match at pos, not extending past endPos. Returns [len, dist].
  longest(pos, maxChain, endPos = this.n) {
    const d = this.d, n = this.n;
    if (pos + MIN_MATCH > endPos) return [0, 0];
    this.insertUpTo(pos);
    let cur = this.prev[pos];
    if (cur < 0) return [0, 0];
    let bestLen = 0, bestDist = 0;
    const maxLen = Math.min(MAX_MATCH, endPos - pos);
    const limit = pos - WINDOW;
    let chain = 0;
    const b0 = d[pos], b1 = d[pos + 1];
    let mc = maxChain;
    while (cur > limit && chain < mc) {
      chain++;
      if (d[cur] === b0 && d[cur + 1] === b1) {
        let l = 2;
        while (l < maxLen && d[cur + l] === d[pos + l]) l++;
        if (l > bestLen) {
          bestLen = l; bestDist = pos - cur;
          if (l >= maxLen) break;
          if (l >= 32) mc = Math.min(mc, Math.max(16, maxChain >> 2));
        }
      }
      cur = this.prev[cur];
    }
    return [bestLen, bestDist];
  }
  // Best match per distance-symbol class at pos (for the DP). outLen/outDist
  // are Int32Array(30); touched collects the classes written. Returns the
  // number of classes with a match >= 3. No chain-budget reduction here:
  // for common 3-byte patterns the most recent chain entries are all at
  // tiny distances, and cutting the walk hides the far matches (e.g. row
  // repeats) that the DP needs.
  collect(pos, maxChain, endPos, outLen, outDist, touched) {
    const d = this.d, n = this.n;
    if (pos + MIN_MATCH > endPos) return 0;
    this.insertUpTo(pos);
    let cur = this.prev[pos];
    if (cur < 0) return 0;
    const maxLen = Math.min(MAX_MATCH, endPos - pos);
    const limit = pos - WINDOW;
    let chain = 0;
    const b0 = d[pos], b1 = d[pos + 1];
    let mc = maxChain;
    let nTouched = 0;
    let bestOverall = 0;
    while (cur > limit && chain < mc) {
      chain++;
      if (d[cur] === b0 && d[cur + 1] === b1) {
        let l = 2;
        while (l < maxLen && d[cur + l] === d[pos + l]) l++;
        if (l >= MIN_MATCH) {
          const dist = pos - cur;
          const ds = dist <= 4 ? dist - 1 : distSymbol(dist);
          if (l > outLen[ds]) {
            if (outLen[ds] === 0) touched[nTouched++] = ds;
            outLen[ds] = l; outDist[ds] = dist;
          }
          if (l > bestOverall) {
            bestOverall = l;
            if (l >= maxLen) break;
          }
        }
      }
      cur = this.prev[cur];
    }
    return nTouched;
  }
}

// Parse 1: lazy matching over [start, end). Returns {toks, seedLen,
// seedDist}: the seed arrays record, for each position where the lazy parse
// starts a match, its length/distance — the DP uses them as guaranteed
// candidates so it can always reproduce (and improve on) the lazy parse.
function parseLazy(data, matcher, start, end, maxChain, niceLen) {
  const toks = [];
  const seedLen = new Uint16Array(end - start);
  const seedDist = new Int32Array(end - start);
  let pos = start;
  let [clen, cdist] = matcher.longest(pos, maxChain, end);
  while (pos < end) {
    if (clen >= niceLen) {
      toks.push([1, clen, cdist]);
      seedLen[pos - start] = clen; seedDist[pos - start] = cdist;
      const npos = pos + clen;
      matcher.insertUpTo(npos - 1);
      pos = npos;
      if (pos < end) [clen, cdist] = matcher.longest(pos, maxChain, end);
      continue;
    }
    let nlen = 0, ndist = 0;
    if (pos + 1 < end) [nlen, ndist] = matcher.longest(pos + 1, maxChain, end);
    if (clen >= MIN_MATCH && nlen <= clen) {
      toks.push([1, clen, cdist]);
      seedLen[pos - start] = clen; seedDist[pos - start] = cdist;
      const npos = pos + clen;
      matcher.insertUpTo(npos - 1);
      pos = npos;
      if (pos < end) [clen, cdist] = matcher.longest(pos, maxChain, end);
    } else {
      toks.push([0, data[pos], 0]);
      pos++;
      clen = nlen; cdist = ndist;
    }
  }
  return { toks, seedLen, seedDist };
}

// Parse 2: forward DP with exact bit costs. Candidates per position: a
// literal, plus the best match in each distance-symbol class (longest per
// class; within a class the bit cost is identical, so the longest dominates).
// Matches are inherited across positions: a match found at p with length L
// is still valid at p+1 with length L-1 (same distance), so a full chain
// walk runs only when the inherited best is short. litLen covers the
// literal/length alphabet (0-285).
function parseDP(data, matcher, start, end, maxChain, litLen, distLen, seedLen, seedDist) {
  const n = end - start;
  const cost = new Float64Array(n + 1);
  const choice = new Int32Array(n + 1);
  const choiceDist = new Int32Array(n + 1);
  cost.fill(Infinity);
  cost[0] = 0;
  const lenCost = new Float64Array(MAX_MATCH + 1);
  for (let l = MIN_MATCH; l <= MAX_MATCH; l++) {
    const s = lenSymbol(l);
    lenCost[l] = litLen[s] + LEN_EXT[s - 257];
  }
  const distCost = new Float64Array(30);
  for (let ds = 0; ds < 30; ds++) distCost[ds] = distLen[ds] + DIST_EXT[ds];
  const inhLen = new Int32Array(30);
  const inhDist = new Int32Array(30);
  const wLen = new Int32Array(30);
  const wDist = new Int32Array(30);
  const wTouched = new Int32Array(30);
  const active = [];
  const inActive = new Uint8Array(30);
  const WALK_THRESH = 12;
  for (let i = 0; i < n; i++) {
    const c = cost[i];
    if (c === Infinity) continue;
    const pos = start + i;
    let inhBest = 0;
    for (let a = active.length - 1; a >= 0; a--) {
      const ds = active[a];
      inhLen[ds]--;
      if (inhLen[ds] < MIN_MATCH) {
        inhLen[ds] = 0; inActive[ds] = 0;
        active[a] = active[active.length - 1];
        active.pop();
      } else if (inhLen[ds] > inhBest) inhBest = inhLen[ds];
    }
    const cap = inhBest < WALK_THRESH ? maxChain : 8;
    const nt = matcher.collect(pos, cap, end, wLen, wDist, wTouched);
    for (let t = 0; t < nt; t++) {
      const ds = wTouched[t];
      if (wLen[ds] > inhLen[ds]) {
        inhLen[ds] = wLen[ds]; inhDist[ds] = wDist[ds];
        if (!inActive[ds]) { inActive[ds] = 1; active.push(ds); }
      }
      wLen[ds] = 0;
    }
    const sl = seedLen ? seedLen[i] : 0;
    if (sl >= MIN_MATCH) {
      const sd = seedDist[i];
      const ds = sd <= 4 ? sd - 1 : distSymbol(sd);
      if (sl > inhLen[ds]) {
        inhLen[ds] = sl; inhDist[ds] = sd;
        if (!inActive[ds]) { inActive[ds] = 1; active.push(ds); }
      }
    }
    const lc = c + litLen[data[pos]];
    if (lc < cost[i + 1]) { cost[i + 1] = lc; choice[i + 1] = 0; }
    for (let a = 0; a < active.length; a++) {
      const ds = active[a];
      const l = inhLen[ds];
      const mc = c + lenCost[l] + distCost[ds];
      const j = i + l;
      if (mc < cost[j]) { cost[j] = mc; choice[j] = l; choiceDist[j] = inhDist[ds]; }
    }
  }
  const toks = [];
  let j = n;
  while (j > 0) {
    const l = choice[j];
    if (l === 0) { toks.push([0, data[start + j - 1], 0]); j--; }
    else { toks.push([1, l, choiceDist[j]]); j -= l; }
  }
  toks.reverse();
  return toks;
}

// Huffman tables from a token set.
function tablesFromTokens(toks) {
  const litFreq = new Int32Array(286);
  const distFreq = new Int32Array(30);
  for (const [m, a, b] of toks) {
    if (m) { litFreq[lenSymbol(a)]++; distFreq[distSymbol(b)]++; }
    else litFreq[a]++;
  }
  litFreq[256] = 1;
  const litLen = huffmanLengths(litFreq, 15);
  const distLen = huffmanLengths(distFreq, 15);
  return { litLen, distLen, litCode: canonicalCodes(litLen), distCode: canonicalCodes(distLen) };
}

const FIXED_LIT_LEN = new Uint8Array(288);
for (let i = 0; i < 144; i++) FIXED_LIT_LEN[i] = 8;
for (let i = 144; i < 256; i++) FIXED_LIT_LEN[i] = 9;
for (let i = 256; i < 280; i++) FIXED_LIT_LEN[i] = 7;
for (let i = 280; i < 288; i++) FIXED_LIT_LEN[i] = 8;
const FIXED_DIST_LEN = new Uint8Array(30).fill(5);

function encodeFixedBlock(toks, bfinal, w) {
  const litCode = canonicalCodes(FIXED_LIT_LEN);
  const distCode = canonicalCodes(FIXED_DIST_LEN);
  w.write(bfinal ? 1 : 0, 1);
  w.write(1, 2);
  for (const [m, a, b] of toks) {
    if (!m) w.writeCode(litCode[a], FIXED_LIT_LEN[a]);
    else {
      const s = lenSymbol(a);
      w.writeCode(litCode[s], FIXED_LIT_LEN[s]);
      const e = LEN_EXT[s - 257];
      if (e) w.write(a - LEN_BASE[s - 257], e);
      const ds = distSymbol(b);
      w.writeCode(distCode[ds], FIXED_DIST_LEN[ds]);
      const de = DIST_EXT[ds];
      if (de) w.write(b - DIST_BASE[ds], de);
    }
  }
  w.writeCode(litCode[256], FIXED_LIT_LEN[256]);
}

// Encode tokens as one dynamic-Huffman block into a shared BitWriter.
// Blocks share one bitstream; a block must NOT byte-align (the next block
// starts at the very next bit). Falls back to a fixed-Huffman block if the
// dynamic tables fail exact validation.
function encodeBlock(toks, bfinal, w) {
  const { litLen, distLen, litCode, distCode } = tablesFromTokens(toks);
  const litFreq = new Int32Array(286);
  const distFreq = new Int32Array(30);
  for (const [mm, a, b] of toks) {
    if (mm) { litFreq[lenSymbol(a)]++; distFreq[distSymbol(b)]++; }
    else litFreq[a]++;
  }
  litFreq[256] = 1;
  if (!validLengths(litLen, litFreq, 15) || !validLengths(distLen, distFreq, 15)) {
    encodeFixedBlock(toks, bfinal, w);
    return;
  }
  let hlit = 286, hdist = 30;
  while (hlit > 257 && litLen[hlit - 1] === 0) hlit--;
  while (hdist > 1 && distLen[hdist - 1] === 0) hdist--;
  const all = new Uint8Array(hlit + hdist);
  all.set(litLen.subarray(0, hlit), 0);
  all.set(distLen.subarray(0, hdist), hlit);
  const clSyms = [];
  const clFreq = new Int32Array(19);
  let i = 0;
  while (i < all.length) {
    const v = all[i];
    let run = 1;
    while (i + run < all.length && all[i + run] === v) run++;
    if (v === 0) {
      let r = run;
      while (r >= 11) { const take = Math.min(r, 138); clSyms.push([18, take]); clFreq[18]++; r -= take; }
      if (r >= 3) { clSyms.push([17, r]); clFreq[17]++; r = 0; }
      while (r > 0) { clSyms.push([0, 1]); clFreq[0]++; r--; }
    } else {
      clSyms.push([v, 1]); clFreq[v]++;
      let r = run - 1;
      while (r >= 3) { const take = Math.min(r, 6); clSyms.push([16, take]); clFreq[16]++; r -= take; }
      while (r > 0) { clSyms.push([v, 1]); clFreq[v]++; r--; }
    }
    i += run;
  }
  const clLen = huffmanLengths(clFreq, 7);
  if (!validLengths(clLen, clFreq, 7)) {
    encodeFixedBlock(toks, bfinal, w);
    return;
  }
  const clCode = canonicalCodes(clLen);
  let hclen = 19;
  while (hclen > 4 && clLen[CL_ORDER[hclen - 1]] === 0) hclen--;
  w.write(bfinal ? 1 : 0, 1);
  w.write(2, 2);
  w.write(hlit - 257, 5);
  w.write(hdist - 1, 5);
  w.write(hclen - 4, 4);
  for (let k = 0; k < hclen; k++) w.write(clLen[CL_ORDER[k]], 3);
  for (const [s, extra] of clSyms) {
    w.writeCode(clCode[s], clLen[s]);
    if (s === 16) w.write(extra - 3, 2);
    else if (s === 17) w.write(extra - 3, 3);
    else if (s === 18) w.write(extra - 11, 7);
  }
  for (const [m, a, b] of toks) {
    if (!m) w.writeCode(litCode[a], litLen[a]);
    else {
      const s = lenSymbol(a);
      w.writeCode(litCode[s], litLen[s]);
      const e = LEN_EXT[s - 257];
      if (e) w.write(a - LEN_BASE[s - 257], e);
      const ds = distSymbol(b);
      w.writeCode(distCode[ds], distLen[ds]);
      const de = DIST_EXT[ds];
      if (de) w.write(b - DIST_BASE[ds], de);
    }
  }
  w.writeCode(litCode[256], litLen[256]);
}

// Encode data as one zlib stream: header 0x78 0x9C + deflate blocks + Adler-32.
// Per block, keep whichever token set encodes smallest: lazy, DP, DP-refreshed.
function encodeZlib(data) {
  const w = new BitWriter();
  const matcher = new Matcher(data);
  for (let off = 0; off < data.length; off += DP_BLOCK) {
    const end = Math.min(data.length, off + DP_BLOCK);
    const last = end >= data.length;
    const lazy = parseLazy(data, matcher, off, end, LAZY_CHAIN, LAZY_NICE);
    const sizeOf = (t) => { const ww = new BitWriter(); encodeBlock(t, false, ww); return ww.toBytes().length; };
    let best = lazy.toks, bestSize = sizeOf(lazy.toks);
    for (let it = 0; it < DP_ITERS; it++) {
      const tt = tablesFromTokens(best);
      const dd = parseDP(data, matcher, off, end, DP_CHAIN, tt.litLen, tt.distLen, lazy.seedLen, lazy.seedDist);
      const ss = sizeOf(dd);
      if (ss < bestSize) { best = dd; bestSize = ss; } else break;
    }
    encodeBlock(best, last, w);
  }
  const deflate = w.toBytes();
  const out = new Uint8Array(2 + deflate.length + 4);
  out[0] = 0x78; out[1] = 0x9c;
  out.set(deflate, 2);
  const ad = adler32(data);
  const p = 2 + deflate.length;
  out[p] = (ad >>> 24) & 0xff;
  out[p + 1] = (ad >>> 16) & 0xff;
  out[p + 2] = (ad >>> 8) & 0xff;
  out[p + 3] = ad & 0xff;
  return out;
}

// Best zlib stream of data over a few level/memLevel/strategy settings.
function bestZlib(data) {
  let best = null;
  for (const [level, memLevel, strategy] of [
    [9, 9, zconst.Z_DEFAULT_STRATEGY],
    [9, 8, zconst.Z_DEFAULT_STRATEGY],
    [9, 9, zconst.Z_FILTERED],
    [6, 8, zconst.Z_DEFAULT_STRATEGY],
  ]) {
    const s = deflateSync(data, { level, memLevel, strategy });
    if (best === null || s.length < best.length) best = s;
  }
  return best;
}

// ---------------------------------------------------------------------------
// Driver: squeeze every input image and write the smallest valid PNG.
// ---------------------------------------------------------------------------
function squeezeOne(id) {
  const bytes = readFileSync(join(INPUT_DIR, id, 'image.png'));
  const dec = decodePng(new Uint8Array(bytes.buffer, bytes.byteOffset, bytes.byteLength));
  if (!dec.ok) throw new Error(`${id}: cannot decode input (${dec.why})`);
  const { width, height, rgba } = dec;
  const win = screen(rgba, width, height);
  // Final deflate: the optimal-parse encoder, and the best zlib stream;
  // keep whichever is smaller for this image.
  const mine = encodeZlib(win.data);
  const zlibBest = bestZlib(win.data);
  const idat = mine.length <= zlibBest.length
    ? new Uint8Array(mine.buffer, mine.byteOffset, mine.length)
    : new Uint8Array(zlibBest.buffer, zlibBest.byteOffset, zlibBest.length);
  const png = pngOfForm(width, height, win.form, idat);
  const dir = join(OUTPUT_DIR, id);
  mkdirSync(dir, { recursive: true });
  writeFileSync(join(dir, 'image.png'), png);
  return png.length;
}

function main() {
  mkdirSync(OUTPUT_DIR, { recursive: true });
  for (const id of IDS) {
    try {
      const n = squeezeOne(id);
      process.stderr.write(`${id}: ${n} bytes\n`);
    } catch (e) {
      process.stderr.write(`${id}: FAILED ${e && e.message}\n`);
    }
  }
}

main();
