# Regular graphs of girth five have unbounded excess

Paper: [girth-five-excess.pdf](girth-five-excess.pdf) (source: [girth-five-excess.tex](girth-five-excess.tex)). 31 December 2026. Not refereed.

DOI: [10.5281/zenodo.25830412](https://doi.org/10.5281/zenodo.25830412)

A k-regular graph of girth 5 has at least k² + 1 vertices. Its excess e is the number of vertices beyond this bound. The paper proves:

1. **The excess is unbounded.** If 4k − 3 = s² with s ≥ 17, then 12e^(3/2) + 10e ≥ s + 15, so e is at least about (k/36)^(1/3).
2. **For almost all k**, the excess is at least k^(1/3)/w(k), for any function w that tends to infinity. It is not proved that the excess tends to infinity with k.
3. **New lower bounds** for n(k,5), the least order of such a graph:

| k | 10 | 11 | 12 | 14 | 15 | 17 | 19 | 20 |
|---|---|---|---|---|---|---|---|---|
| n(k,5) ≥ | 105 | 128 | 149 | 201 | 232 | 296 | 368 | 407 |

Also, n(57,5) is 3250 (a Moore graph) or at least 3260.

## What has been checked, and how

| Result | Status |
|---|---|
| Theorem 1, and that the excess is unbounded | proved in Lean 4 with Mathlib, in [lean/GirthFiveExcess.lean](lean/GirthFiveExcess.lean) |
| Theorem 2 | proof on paper; not formalized, not refereed |
| Eight bounds in the table | proved in Lean 4 with Mathlib, in [Leaps in Bounds, pull request 942](https://github.com/daniel-munro/leaps-in-bounds/pull/942) |
| k = 57 | exact certificates, checked by the programs here; not in Lean |

## The Lean proof of Theorem 1

One file that depends only on Mathlib. The three statements to read are at its end:

- `excess_bound`: Theorem 1, for graphs of girth at least 5.
- `excess_unbounded`: for all E and K there is a degree k ≥ K such that every k-regular graph of girth 5 has at least k² + 1 + E vertices.
- `excess_growth`: for every ε > 0 and all large k with 4k − 3 a square, the excess is at least (1 − ε)(k/36)^(1/3).

The file does not prove that such graphs exist; that is a classical theorem of Erdős and Sachs (1963).

To check it you need [elan](https://github.com/leanprover/elan), git, curl and about 8 GB of disk space. The versions are Lean 4.36.0 and Mathlib v4.36.0; the third command downloads a compiled Mathlib.

```
git clone https://github.com/calderaprime/girth-five-excess
cd girth-five-excess/lean
lake exe cache get
lake build
```

The build prints warnings about the module system, which can be ignored. The proof uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. To see this, put these two lines in a file `Axioms.lean` in the same folder and run `lake env lean Axioms.lean`:

```
import GirthFiveExcess
#print axioms GirthFive.excess_unbounded
```

## Certificates

`certificates/cert_K_E.json` excludes degree K with excess E. To check all 14 (Python 3, standard library only, exact fractions, under a second):

```
python3 check.py certificates
```

(on Windows: `python`).

Each line should end in `no graph (agrees)`. `generate.py` is the program that found them (needs numpy, scipy and sympy; for example `python3 generate.py 10,3 57,8`) and shares no code with `check.py`.

In the paper's notation, a certificate gives polynomials a (degree at most 4) and b (degree at most 3) for a lower bound on D, the number of positive minus the number of negative eigenvalues of 2A + I on the vectors orthogonal to the all-ones vector, and a second pair for an upper bound. No integer D ≡ n − 1 (mod 2) lies between the two bounds. Besides the traces in the paper, the files use tr(Q⁴) ≥ (2e² − e)n, tr(Q³) + tr(Q⁴) + tr(AQ³) ≤ e³n, and tr(AQ²) ≤ 2·m(e)·n, where m(e) is the largest number of edges of a graph on e vertices with girth at least 5. The Lean proofs use their own certificates.

The files here cover excess 3 and more, and excess 2 for k = 57. The other cases of excess 2 are in the Lean proofs. Excess 0 and 1 are excluded by Hoffman and Singleton (1960) and Brown (1967).

## Use of AI

The author set the goals, directed the work and decided on publication. The results were found, and the proofs, programs and text were written, by the AI model Claude (Anthropic). The main theorem and the eight bounds for small degrees are machine-checked in Lean 4, so they can be verified independently of the AI. Corrections are welcome as issues.

## How to cite

calderaprime (2026). *Regular graphs of girth five have unbounded excess*. Zenodo. https://doi.org/10.5281/zenodo.25830412

This DOI is for version 1.0. [10.5281/zenodo.25830411](https://doi.org/10.5281/zenodo.25830411) always leads to the latest version.

## License

Copyright 2026 calderaprime. The paper (`girth-five-excess.tex` and `girth-five-excess.pdf`) and this README are under the [Creative Commons Attribution 4.0 International license](LICENSE-CC-BY-4.0). Everything else (the Lean proof, the Python programs and the certificates) is under the [Apache License 2.0](LICENSE).
