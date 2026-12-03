/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Basic

import Mathlib.Data.List.OfFn

/-!
# Staged Satake recursion and unnormalized factorization of the `GL_N` Hecke polynomial

In the pro-`p` Iwahori theory of `GL_N` over a non-archimedean local field with residue cardinality
`q`, evaluating an exponent `ℓ` on the partial Hecke sums `T_{r, j} x` (`0 ≤ r ≤ N`, `j ≥ 0`) of a
spherical vector `x` yields a family `a r j = ℓ (T_{r, j} x)` satisfying `a r 0 = w₀` (`r ≤ N`),
`a N (j + 1) = 0`, and the staged recursion
`q ^ j • (a r (j + 1) - a (r + 1) (j + 1)) = y r • a (r + 1) j`.

Multiplying by `q ^ j.choose 2` avoids division and gives the integral staged Satake formula
`q ^ j.choose 2 • a r j = e_j(y_r, …, y_{N-1}) • w₀` over any commutative ring `R` and `R`-module
`W`. At `r = 0`, when `a 0 j = t j • w₀` on a faithful vector `w₀`, this factors
`TauCeti.glnHeckePolynomial N q t` as `∏ i, (X - C (y i))` without choosing a square root of `q`.

## Main results

* `TauCeti.pow_choose_two_smul_eq_esymm_smul`: integral staged Satake formula over any commutative
  ring and module.
* `TauCeti.pow_choose_two_smul_zero_eq_esymm_smul`: `r = 0` specialization via `Finset.univ`.
* `TauCeti.eq_esymm_div_pow_choose_two_smul`: field-level staged Satake formula from the
  hyperplane-count and shifted-eigenvalue equations.
* `TauCeti.glnHeckePolynomial_eq_prod_X_sub_C_of_pow_choose_two_mul`: unnormalized Satake
  factorization of `TauCeti.glnHeckePolynomial`.
* `TauCeti.glnHeckePolynomial_eq_prod_X_sub_C_of_satake_recursion`: factorization of
  `TauCeti.glnHeckePolynomial` directly from the staged recursion on a faithful vector.

## References

* W. Casselman, *The unramified principal series of `p`-adic groups. I*, Compositio Math. **40**
  (1980), 387–406; I. G. Macdonald, *Spherical functions on a group of `p`-adic type* (1971).

## Provenance

* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/LocalGL/Iwahori/HeckeDegrees.lean` (`New.IsExponent.apply_partialHecke`).
-/

public section

open Polynomial

namespace TauCeti

section Integral

variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W] {N : ℕ}

/-- **Integral staged Satake formula.** Let `a : ℕ → ℕ → W` satisfy `a r 0 = w₀` for `r ≤ N`,
`a N (j + 1) = 0`, and the staged hyperplane-eigenvalue recursion
`q ^ j • (a r (j + 1) - a (r + 1) (j + 1)) = y r • a (r + 1) j` for `r : Fin N`. Then
`q ^ j.choose 2 • a r j = e_j(y_r, …, y_{N-1}) • w₀` for all `r ≤ N` and `j : ℕ`, with no
invertibility assumption on `q`. -/
theorem pow_choose_two_smul_eq_esymm_smul {q : R} {y : Fin N → R} {w₀ : W} {a : ℕ → ℕ → W}
    (h0 : ∀ r ≤ N, a r 0 = w₀) (hN : ∀ j : ℕ, a N (j + 1) = 0)
    (hrec : ∀ (r : Fin N) (j : ℕ),
      q ^ j • (a r (j + 1) - a (r + 1) (j + 1)) = y r • a (r + 1) j)
    {r : ℕ} (hr : r ≤ N) (j : ℕ) :
    q ^ j.choose 2 • a r j = Multiset.esymm ((List.ofFn y).drop r : Multiset R) j • w₀ := by
  induction hr using Nat.decreasingInduction generalizing j with
  | self =>
    cases j <;> simp [h0 N le_rfl, hN, Multiset.esymm]
  | of_succ r hr ih =>
    cases j with
    | zero => simp [h0 r hr.le, Multiset.esymm]
    | succ j =>
      have hch : j.choose 2 + j = (j + 1).choose 2 := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      have hstep := congrArg (q ^ j.choose 2 • ·) (hrec ⟨r, hr⟩ j)
      rw [smul_smul, ← pow_add, smul_sub, smul_comm (q ^ j.choose 2) (y ⟨r, hr⟩), ih j, hch,
        sub_eq_iff_eq_add, ih (j + 1), smul_smul, ← add_smul] at hstep
      rw [hstep, List.drop_eq_getElem_cons (i := r) (by simpa using hr), add_comm]
      simp [Multiset.esymm, Multiset.sum_map_mul_left, ← Multiset.cons_coe]

/-- Specialization of `TauCeti.pow_choose_two_smul_eq_esymm_smul` at `r = 0`, expressed using
`(Finset.univ.val.map y).esymm j`. -/
theorem pow_choose_two_smul_zero_eq_esymm_smul {q : R} {y : Fin N → R} {w₀ : W} {a : ℕ → ℕ → W}
    (h0 : ∀ r ≤ N, a r 0 = w₀) (hN : ∀ j : ℕ, a N (j + 1) = 0)
    (hrec : ∀ (r : Fin N) (j : ℕ),
      q ^ j • (a r (j + 1) - a (r + 1) (j + 1)) = y r • a (r + 1) j)
    (j : ℕ) :
    q ^ j.choose 2 • a 0 j = (Finset.univ.val.map y).esymm j • w₀ := by
  have h := pow_choose_two_smul_eq_esymm_smul h0 hN hrec (Nat.zero_le N) j
  have hmap : ((List.ofFn y).drop 0 : Multiset R) = Finset.univ.val.map y := by
    rw [List.drop_zero, List.ofFn_eq_map]
    rfl
  rwa [hmap] at h

end Integral

section Field

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {N : ℕ}

/-- **Field-level staged Satake formula.** From the residue-field hyperplane count
`q ^ r.rev.val • b r j = q ^ j • (a r (j + 1) - a (r + 1) (j + 1))` and the shifted exponent
eigenvalue equation `b r j = (y r / q ^ r.rev.val) • a (r + 1) j` for nonzero `q`, one recovers
`a r j = (e_j(y_r, …, y_{N-1}) / q ^ j.choose 2) • w₀` for all `r ≤ N` and `j : ℕ`. -/
theorem eq_esymm_div_pow_choose_two_smul {q : K} (hq : q ≠ 0) {y : Fin N → K} {w₀ : W}
    {a : ℕ → ℕ → W} {b : Fin N → ℕ → W}
    (h0 : ∀ r ≤ N, a r 0 = w₀) (hN : ∀ j : ℕ, a N (j + 1) = 0)
    (hcount : ∀ (r : Fin N) (j : ℕ),
      q ^ r.rev.val • b r j = q ^ j • (a r (j + 1) - a (r + 1) (j + 1)))
    (heig : ∀ (r : Fin N) (j : ℕ), b r j = (y r / q ^ r.rev.val) • a (r + 1) j)
    {r : ℕ} (hr : r ≤ N) (j : ℕ) :
    a r j = (Multiset.esymm ((List.ofFn y).drop r : Multiset K) j / q ^ j.choose 2) • w₀ := by
  have hrec (r : Fin N) (k : ℕ) :
      q ^ k • (a r (k + 1) - a (r + 1) (k + 1)) = y r • a (r + 1) k := by
    rw [← hcount r k, heig r k, smul_smul, mul_div_cancel₀ _ (pow_ne_zero _ hq)]
  have hint := pow_choose_two_smul_eq_esymm_smul h0 hN hrec hr j
  have hqpow : q ^ j.choose 2 ≠ 0 := pow_ne_zero _ hq
  calc
    a r j = (q ^ j.choose 2)⁻¹ • (q ^ j.choose 2 • a r j) := by
      rw [smul_smul, inv_mul_cancel₀ hqpow, one_smul]
    _ = (Multiset.esymm ((List.ofFn y).drop r : Multiset K) j / q ^ j.choose 2) • w₀ := by
      rw [hint, smul_smul, div_eq_inv_mul]

end Field

section HeckePolynomial

variable {R : Type*} [CommRing R] {N : ℕ}

/-- **Unnormalized Satake factorization of `TauCeti.glnHeckePolynomial`.** If `t : Fin (N + 1) → R`
satisfies `q ^ j.choose 2 * t j = e_j(y)` for every `j : Fin (N + 1)`, then
`glnHeckePolynomial N q t = ∏ i, (X - C (y i))`. Unlike `glnHeckePolynomial_pow_mul_esymm`, no
square root of `q` is required. -/
theorem glnHeckePolynomial_eq_prod_X_sub_C_of_pow_choose_two_mul {q : R} {y : Fin N → R}
    {t : Fin (N + 1) → R}
    (ht : ∀ j : Fin (N + 1), q ^ (j : ℕ).choose 2 * t j = (Finset.univ.val.map y).esymm j) :
    glnHeckePolynomial N q t = ∏ i : Fin N, (X - C (y i)) := by
  have hprod : ∏ i : Fin N, (X - C (y i)) =
      ((Finset.univ.val.map y).map fun s ↦ X - C s).prod := by
    simp only [Multiset.map_map, Function.comp_def, Finset.prod_map_val]
  rw [hprod, Multiset.prod_X_sub_X_eq_sum_esymm]
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_range, glnHeckePolynomial_def]
  refine Fintype.sum_congr _ _ fun j ↦ ?_
  rw [← ht j]
  simp only [C_mul, C_pow, C_neg, C_1]
  ring

end HeckePolynomial

section HeckePolynomialModule

variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W] {N : ℕ}

/-- **Satake factorization from the staged recursion on a faithful vector.** If `a` satisfies the
staged Satake recursion with parameters `y`, `a 0 j = t j • w₀` for all `j : Fin (N + 1)`, and
scalar multiplication on `w₀` is injective, then `glnHeckePolynomial N q t = ∏ i, (X - C (y i))`. -/
theorem glnHeckePolynomial_eq_prod_X_sub_C_of_satake_recursion {q : R} {y : Fin N → R}
    {t : Fin (N + 1) → R} {w₀ : W} {a : ℕ → ℕ → W}
    (hreg : ∀ r s : R, r • w₀ = s • w₀ → r = s)
    (h0 : ∀ r ≤ N, a r 0 = w₀) (hN : ∀ j : ℕ, a N (j + 1) = 0)
    (hrec : ∀ (r : Fin N) (j : ℕ),
      q ^ j • (a r (j + 1) - a (r + 1) (j + 1)) = y r • a (r + 1) j)
    (ht : ∀ j : Fin (N + 1), a 0 j = t j • w₀) :
    glnHeckePolynomial N q t = ∏ i : Fin N, (X - C (y i)) := by
  refine glnHeckePolynomial_eq_prod_X_sub_C_of_pow_choose_two_mul fun j ↦ hreg _ _ ?_
  rw [mul_smul, ← ht j]
  exact pow_choose_two_smul_zero_eq_esymm_smul h0 hN hrec j

end HeckePolynomialModule

end TauCeti
