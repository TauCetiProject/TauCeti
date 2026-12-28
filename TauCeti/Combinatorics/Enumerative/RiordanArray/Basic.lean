/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Riordan arrays

The *Riordan array* `(d, h)` of two power series is the infinite matrix whose entry in row `n` and
column `k` is the coefficient of `tⁿ` in `d hᵏ`. When `h(0) = 0` it is lower triangular, so its
product with any other infinite matrix is given by finite sums. This file proves the fundamental
theorem of Riordan arrays, the product of two Riordan arrays, and that Pascal's triangle is the
array `(1 / (1 - t), t / (1 - t))`.

The definition makes sense for all `d` and `h`. If `h(0) ≠ 0` the array need not be lower
triangular, and the theorems that use triangularity assume `h(0) = 0`.

## Main definitions

* `TauCeti.riordanArray d h`: the matrix with entries `[tⁿ] d hᵏ`.

## Main results

* `TauCeti.riordanArray_eq_zero_of_lt`, `TauCeti.riordanArray_self`: if `h(0) = 0`, the array is
  lower triangular with diagonal entries `d(0) h'(0)ⁿ`.
* `TauCeti.sum_riordanArray_mul_coeff`: the fundamental theorem
  `∑_{k ≤ n} d_{n,k} aₖ = [tⁿ] d A(h)`, for `A = ∑ aₖ tᵏ` and `h(0) = 0`.
* `TauCeti.sum_riordanArray_mul_riordanArray`: the product of `(d, h)` and `(e, g)` is
  `(d · e(h), g(h))`, for `h(0) = 0`.
* `TauCeti.riordanArray_mk_one_X_mul_mk_one`: Pascal's triangle.

## References

* L. Shapiro, R. Sprugnoli, P. Barry, G.-S. Cheon, T.-X. He, D. Merlini, W. Wang,
  *The Riordan Group and Applications*, Springer, 2022, Sections 3.1 and 3.2.

The definition and the proofs are adapted from B. Braams, `lean-COMB`
(<https://github.com/bjbraams/lean-COMB>), file `COMB/RiordanArray/Basic.lean`.
-/

public section

open PowerSeries Finset

namespace TauCeti

section Semiring

variable {R : Type*} [Semiring R]

/-- The **Riordan array** `(d, h)`: the infinite matrix with entries `[tⁿ] d hᵏ` (Shapiro et al.,
Definition 3.1). It is lower triangular when `h(0) = 0`, see
`TauCeti.riordanArray_eq_zero_of_lt`. -/
noncomputable def riordanArray (d h : R⟦X⟧) : Matrix ℕ ℕ R :=
  Matrix.of fun n k ↦ coeff n (d * h ^ k)

/-- The entries of a Riordan array. -/
theorem riordanArray_apply (d h : R⟦X⟧) (n k : ℕ) : riordanArray d h n k = coeff n (d * h ^ k) :=
  (rfl)

/-- Column `0` of `(d, h)` is the coefficient sequence of `d`. -/
@[simp]
theorem riordanArray_zero_right (d h : R⟦X⟧) (n : ℕ) : riordanArray d h n 0 = coeff n d := by
  rw [riordanArray_apply, pow_zero, mul_one]

/-- A Riordan array `(d, h)` with `h(0) = 0` is lower triangular. -/
theorem riordanArray_eq_zero_of_lt (d : R⟦X⟧) {h : R⟦X⟧} (hh : constantCoeff h = 0)
    {n k : ℕ} (hnk : n < k) : riordanArray d h n k = 0 := by
  rw [riordanArray_apply, coeff_mul]
  refine sum_eq_zero fun p hp ↦ ?_
  have := mem_antidiagonal.mp hp
  rw [coeff_pow_eq_zero_of_lt hh (by omega : p.2 < k), mul_zero]

/-- The diagonal entries of `(d, h)` with `h(0) = 0` are `d(0) h'(0)ⁿ`. -/
theorem riordanArray_self (d : R⟦X⟧) {h : R⟦X⟧} (hh : constantCoeff h = 0) (n : ℕ) :
    riordanArray d h n n = constantCoeff d * coeff 1 h ^ n := by
  have hpow : coeff n (h ^ n) = coeff 1 h ^ n := by
    simpa using coeff_pow_mul_of_le_order (n := 1)
      (by simpa using one_le_order_iff_constCoeff_eq_zero.mpr hh) n
  rw [riordanArray_apply, coeff_mul, sum_eq_single (0, n), hpow, coeff_zero_eq_constantCoeff_apply]
  · intro p hp hne
    have hadd := mem_antidiagonal.mp hp
    have hfst : p.1 ≠ 0 := fun h ↦ hne (Prod.ext h (by omega))
    rw [coeff_pow_eq_zero_of_lt hh (by omega : p.2 < n), mul_zero]
  · simp

/-- **Pascal's triangle** (Shapiro et al., Example 3.2): the Riordan array
`(1 / (1 - t), t / (1 - t))`, with `1 / (1 - t)` written as the series `PowerSeries.mk 1` with all
coefficients `1`, has the binomial coefficients as entries. -/
theorem riordanArray_mk_one_X_mul_mk_one (n k : ℕ) :
    riordanArray (PowerSeries.mk 1 : R⟦X⟧) (X * PowerSeries.mk 1) n k = (n.choose k : R) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => rw [riordanArray_eq_zero_of_lt _ (by simp) k.succ_pos, Nat.choose_zero_succ,
        Nat.cast_zero]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      -- `p = 1 / (1 - t)` satisfies `p = 1 + t p`, which gives Pascal's recurrence.
      set p : R⟦X⟧ := PowerSeries.mk 1
      have hp : p = X * p + 1 := by
        ext (_ | j) <;> simp [p, coeff_succ_X_mul, coeff_one]
      have hc (j : ℕ) : Commute p ((X * p) ^ j) :=
        (((commute_X p).mul_right (.refl p))).pow_right j
      have key : p * (X * p) ^ (k + 1) = X * (p * (X * p) ^ (k + 1) + p * (X * p) ^ k) := by
        calc p * (X * p) ^ (k + 1) = X * (p * (p * (X * p) ^ k)) := by
              rw [(hc _).eq, pow_succ', mul_assoc, mul_assoc, (hc _).eq]
          _ = X * (p * (X * p) ^ (k + 1) + p * (X * p) ^ k) := by
              nth_rewrite 1 [hp]
              rw [add_mul, one_mul, (hc (k + 1)).eq, pow_succ', mul_assoc (X * p), (hc k).eq]
      rw [riordanArray_apply, key, coeff_succ_X_mul, map_add, ← riordanArray_apply,
        ← riordanArray_apply, ih, ih, Nat.choose_succ_succ', Nat.cast_add, add_comm]

end Semiring

section CommRing

variable {R : Type*} [CommRing R]

/-- **The fundamental theorem of Riordan arrays** (Shapiro et al., Theorem 3.1): if `h(0) = 0`,
then `∑_{k ≤ n} d_{n,k} aₖ = [tⁿ] d A(h)` for every power series `A = ∑ aₖ tᵏ`. -/
theorem sum_riordanArray_mul_coeff (d A : R⟦X⟧) {h : R⟦X⟧} (hh : constantCoeff h = 0) (n : ℕ) :
    ∑ k ∈ range (n + 1), riordanArray d h n k * coeff k A = coeff n (d * A.subst h) := by
  rw [coeff_mul_subst_eq_sum_range d A hh n]
  exact sum_congr rfl fun k _ ↦ by rw [riordanArray_apply, smul_eq_mul, mul_comm]

/-- **The product of Riordan arrays** (Shapiro et al., (3.1.2)): if `h(0) = 0`, the matrix product
of `(d, h)` and `(e, g)` is `(d · e(h), g(h))`. The sums are finite because `(d, h)` is lower
triangular; `g(0)` is arbitrary. -/
theorem sum_riordanArray_mul_riordanArray (d e g : R⟦X⟧) {h : R⟦X⟧} (hh : constantCoeff h = 0)
    (n k : ℕ) :
    ∑ j ∈ range (n + 1), riordanArray d h n j * riordanArray e g j k =
      riordanArray (d * e.subst h) (g.subst h) n k := by
  have hs : HasSubst h := .of_constantCoeff_zero' hh
  rw [riordanArray_apply, ← subst_pow hs, mul_assoc, ← subst_mul hs]
  exact sum_riordanArray_mul_coeff d (e * g ^ k) hh n

end CommRing

end TauCeti
