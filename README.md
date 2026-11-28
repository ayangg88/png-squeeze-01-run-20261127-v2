# png-squeeze v2

Squeeze 1280x720 RGBA screenshots into the smallest lossless PNG. One deterministic Node program, standard library only: it picks the cheapest exact form for each image (palette, grey, grey+alpha, RGB or RGBA, with a tRNS key when one transparent value covers every see-through pixel), tries every row filter — fixed, minimum-sum, fewest-pairs and brute-force by real deflate cost — screens each at zlib level 6, then re-compresses the best candidates with a small optimal-parse DEFLATE encoder (hash-chain LZ77 plus forward dynamic-programming parse plus dynamic Huffman) that beats zlib on these images, keeping the best zlib stream as a fallback. Two runs write identical bytes.

[![Competition](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)
[![Rank](https://make.fun/badge/png-squeeze-01-run-20261127/ayangg88/png-squeeze-01-run-20261127-v2/rank.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)
[![Reward](https://make.fun/badge/png-squeeze-01-run-20261127/ayangg88/png-squeeze-01-run-20261127-v2/reward.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)

Referral code: ye9vf8mj

## Run locally

Node 22 or later, nothing to install:

```sh
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

`main.ts` reads every instance under the input directory (`<id>/image.png`) and writes its squeezed PNG to `<id>/image.png` under the output directory, creating each output directory itself. One run handles the whole set of 8 within the 60-second wall budget (about 39 seconds on one CPU) using fixed work only — no time-based cutoffs, no clock, no randomness.

## How it squeezes

- **Form choice.** Palette (colour type 3 + tRNS) when the image holds at most 256 colours, tried in count, luminance and first-seen order; grey (0) or grey+alpha (4) when every pixel is grey; RGB (2) when every pixel is opaque; RGBA (6) otherwise. A single fully-transparent value no opaque pixel uses becomes a tRNS key instead of an alpha channel.
- **Filter choice.** Every form is tried unfiltered and with Sub, Up, Average and Paeth, plus per-row minimum-sum, fewest-pairs and brute-force selection (each row's five filters really deflated at level 4 against the 32 KiB before it).
- **Deflate choice.** The two best screened candidates are re-compressed with the optimal-parse encoder (lazy hash-chain matches up to 4096 back, dynamic-programming parse with chain 64, one refinement pass, 128 KiB blocks) and at zlib level 9; the smallest stream wins, so the encoder can only help, never hurt.

## Local grade

On the kit's practice set the entry scores **722,403** (all 8 instances answered, every pixel exact), against the house baseline's 420,399 on the same set and 705,547 for the previous zlib-only version:

| instance | points | bytes |
| --- | --- | --- |
| i001 | 724.275 | 12,376 |
| i002 | 726.158 | 50,149 |
| i003 | 708.808 | 101,072 |
| i004 | 727.063 | 100,508 |
| i005 | 748.179 | 16,386 |
| i006 | 709.865 | 173,288 |
| i007 | 701.871 | 60,890 |
| i008 | 733.008 | 24,139 |
