# Regular graphs of girth five have unbounded excess

Paper: [girth-five-excess.pdf](girth-five-excess.pdf) (source: [girth-five-excess.tex](girth-five-excess.tex)). 30 December 2026. Not refereed.

A k-regular graph of girth 5 has at least k² + 1 vertices. Its excess e is the number of vertices beyond this bound. The paper proves:

1. **The excess is unbounded.** If 4k − 3 = s² with s ≥ 17, then 12e^(3/2) + 10e ≥ s + 15, so e is at least about (k/36)^(1/3).
2. **For almost all k**, the excess is at least k^(1/3)/w(k), for any function w that tends to infinity.
3. **New lower bounds** for n(k,5), the least order of such a graph:

| k | 10 | 11 | 12 | 14 | 15 | 17 | 19 | 20 |
|---|---|---|---|---|---|---|---|---|
| n(k,5) ≥ | 105 | 128 | 149 | 201 | 232 | 296 | 368 | 407 |

Also, n(57,5) is 3250 (a Moore graph) or at least 3260.

## What has been checked, and how

| Result | Status |
|---|---|
| Theorems 1 and 2 | proof on paper; not formalized, not refereed |
| Eight bounds in the table | proved in Lean 4 with Mathlib, in [Leaps in Bounds, pull request 942](https://github.com/daniel-munro/leaps-in-bounds/pull/942) |
| k = 57 | exact certificates, checked by the programs here; not in Lean |

## Certificates

`certificates/cert_K_E.json` excludes degree K with excess E. To check all 14 (Python 3, standard library only, exact fractions, under a second):

```
python check.py certificates
```

Each line should end in `no graph (agrees)`. `generate.py` is the program that found them (needs numpy, scipy and sympy) and shares no code with `check.py`.

In the paper's notation, a certificate gives polynomials a (degree at most 4) and b (degree at most 3) for a lower bound on D, the number of positive minus the number of negative eigenvalues of 2A + I on the vectors orthogonal to the all-ones vector, and a second pair for an upper bound. No integer D ≡ n − 1 (mod 2) lies between the two bounds. Besides the traces in the paper, the files use tr(Q⁴) ≥ (2e² − e)n, tr(Q³) + tr(Q⁴) + tr(AQ³) ≤ e³n, and tr(AQ²) ≤ 2·m(e)·n, where m(e) is the largest number of edges of a graph on e vertices with girth at least 5. The Lean proofs use their own certificates.

The files here cover excess 3 and more, and excess 2 for k = 57. The other cases of excess 2 are in the Lean proofs. Excess 0 and 1 are excluded by Hoffman and Singleton (1960) and Brown (1967).

## Use of AI

The results were found, and the proofs, programs and text were written, by the AI model Claude (Anthropic), working for the author. Corrections are welcome as issues.
