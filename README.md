# Graded Associative Algebras for a Degree-`-1` Derivation (`ARXM-30092`, Problem 45)

[![Verify Lean 4 Proof & Exact-Arithmetic Verifier](https://github.com/sntntHb/graded-derivation-algebras-problem45/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/graded-derivation-algebras-problem45/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24692284.svg)](https://doi.org/10.5281/zenodo.24692284)

- **Zenodo Archive (v1.0.0):** [https://doi.org/10.5281/zenodo.24692284](https://doi.org/10.5281/zenodo.24692284) ([Record 24692284](https://zenodo.org/records/24692284))
- **Concept DOI (all versions):** [https://doi.org/10.5281/zenodo.24692283](https://doi.org/10.5281/zenodo.24692283)

A **pure Lean 4 (`v4.36.0`) core, machine-checked resolution** of **Problem 45** from Dale R. Worley's *On the combinatorics of tableaux — A notebook of open problems* (`arXiv:2509.25446v3`, attributed to S. Fomin 1994, Sec. 2.3):

> Given a graded vector space $V = \bigoplus_{i=0}^\infty V_i$ and a degree-`-1` linear operator $D$ ($D(V_0) = \{0\}$, $D(V_{i+1}) \subseteq V_i$), is it always possible to define a graded unital associative algebra product on $V$ for which $D$ is a derivation?
>
> **Answer:** **No in general.** We prove a complete necessary-and-sufficient classification.

---

## Main Results Verified in Lean 4

1. **Degree-$0$ Unit Obstruction (`identity_in_deg_zero`, `no_unital_of_zero_deg0`):** Every two-sided identity of a graded bilinear product lies in $V_0$; hence if $V_0 = \{0\}$ and $V \neq \{0\}$, no graded unital product exists.
2. **Explicit Counterexample for $\mathrm{char}(K) \neq 2$ (`exists_counterexample_not_char_two`):** On $V_0 = K$, $V_1 = K$, $V_{\ge 2} = \{0\}$ with $D_0 = \mathrm{id}_K$, any graded unital derivation forces $0 = D(u \cdot u) = 2u \neq 0$ whenever $2 \neq 0$ in $K$ (even without associativity).
3. **Complete Characteristic-$0$ Dichotomy (`main_classification_charZero`):** When $\mathrm{char}(K) = 0$ and $V_0 \neq \{0\}$, the following are equivalent:
   - $V$ admits a **commutative, associative**, unital graded algebra product with derivation $D$;
   - $V$ admits an **associative**, unital graded algebra product with derivation $D$;
   - $V$ admits **any** graded unital bilinear product with derivation $D$;
   - Either $D_0 : V_1 \to V_0$ is **not surjective**, or $D_n : V_{n+1} \to V_n$ is **surjective for every $n \ge 0$**.
4. **Characteristic-Free Divided-Power Construction & Fomin's Relation (`exists_comm_assoc_of_surjective_all`, `fomin_weyl_relation`):** In the globally surjective regime, an integer-binomial divided-power algebra built from linear right inverses $U_n : V_n \to V_{n+1}$ realizes Fomin's commutation relation $D(u \cdot x) - u \cdot D(x) = x$ ($DU - UD = \mathrm{id}_V$).
5. **Characteristic-$2$ Separation (`char_two_separation`, `gf2_example`):** Over $\mathbb{F}_2$ (or any field with $2 = 0$), $K[x]/(x^2)$ gives a valid commutative, associative graded algebra with derivation on the truncated space.

---

## Repository Contents

- [`GradedDerivationAlgebra.lean`](GradedDerivationAlgebra.lean) — Self-contained Lean 4 (`v4.36.0`) formalization (3,514 lines, zero external imports, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only, including self-contained Zorn's lemma and linear right-inverse construction).
- [`verify_problem45.py`](verify_problem45.py) — Exact `fractions.Fraction` and `GF(2)` independent checks.
- [`paper/graded_derivation_problem45.tex`](paper/graded_derivation_problem45.tex) — Standalone LaTeX manuscript.
- [`lean-toolchain`](lean-toolchain), [`CITATION.cff`](CITATION.cff), [`.zenodo.json`](.zenodo.json), [`LICENSE`](LICENSE).

---

## Verification

```bash
lean GradedDerivationAlgebra.lean
python verify_problem45.py
```

## License

MIT License — see [`LICENSE`](LICENSE).
