/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.RingTheory.Polynomial.Bernstein
public import TauCeti.LinearAlgebra.Matrix.Hankel
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Nat.Choose.WithoutReplacement
import TauCeti.RingTheory.Polynomial.Bernstein

/-!
# Completely monotone sequences

A real sequence `m` is *completely monotone* when `∑_{j ≤ n} (-1) ^ j C(n, j) m (k + j) ≥ 0` for
all `n` and `k`, that is `(-1) ^ n Δⁿ m ≥ 0` for the forward difference `Δ`. The sum is the Riesz
functional `L_m` of `X ^ k (1 - X) ^ n`, so `L_m` is nonnegative on the Bernstein polynomials
`bernsteinPolynomial ℝ n j = C(n, j) X ^ j (1 - X) ^ (n - j)`.

The weights `w n j = L_m (bernsteinPolynomial ℝ n j)` sum to `m 0` and satisfy
`∑_j C(j, k) w n j = C(n, k) m k`. For `k ≤ n` it follows that the `k`-th moment
`∑_j w n j (j / n) ^ k` of the atoms `j / n` lies in `[m k, m k + m 0 * C(k, 2) / n]`. This is
the step of Hausdorff's theorem (`TauCeti.isCompletelyMonotoneSeq_iff_exists_represents`) that
does not use measures.

## Main definitions

* `TauCeti.IsCompletelyMonotoneSeq m`: `m` is completely monotone.

## Main statements

* `TauCeti.isCompletelyMonotoneSeq_iff_fwdDiff`: the definition with Mathlib's forward
  difference.
* `TauCeti.isCompletelyMonotoneSeq_iff_rieszFunctional_nonneg`: the definition with the Riesz
  functional.
* `TauCeti.sum_choose_mul_rieszFunctional_bernsteinPolynomial`: the binomial moments of the
  Riesz functional values of the Bernstein polynomials.
* `TauCeti.IsCompletelyMonotoneSeq.sum_rieszFunctional_bernsteinPolynomial_mul_div_pow_sub_mem`:
  the bound on the moments of the atoms `j / n`.

## References

* K. Schmüdgen, *Ten Lectures on the Moment Problem*, Theorem 1.18, p. 16.
-/

public section

open Polynomial Finset

namespace TauCeti

variable {m : ℕ → ℝ}

/-- A real sequence `m` is *completely monotone* when
`∑_{j ≤ n} (-1) ^ j C(n, j) m (k + j) ≥ 0` for all `n` and `k`. -/
def IsCompletelyMonotoneSeq (m : ℕ → ℝ) : Prop :=
  ∀ n k : ℕ, 0 ≤ ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) * m (k + j)

/-- The defining property of `TauCeti.IsCompletelyMonotoneSeq`. -/
theorem isCompletelyMonotoneSeq_iff : IsCompletelyMonotoneSeq m ↔
    ∀ n k : ℕ, 0 ≤ ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) * m (k + j) :=
  Iff.rfl

/-- The Riesz functional of `X ^ k (1 - X) ^ n` is `∑_{j ≤ n} (-1) ^ j C(n, j) m (k + j)`. -/
theorem rieszFunctional_X_pow_mul_one_sub_X_pow {R : Type*} [CommRing R] (m : ℕ → R)
    (k n : ℕ) : rieszFunctional m (X ^ k * (1 - X) ^ n) =
      ∑ j ∈ range (n + 1), (-1 : R) ^ j * (n.choose j : R) * m (k + j) := by
  rw [sub_eq_neg_add, add_pow, mul_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  have hj : (X : R[X]) ^ k * ((-X) ^ j * 1 ^ (n - j) * (n.choose j : R[X])) =
      C ((-1 : R) ^ j * n.choose j) * X ^ (k + j) := by
    simp only [neg_pow (X : R[X]), one_pow, mul_one, pow_add, map_mul, map_pow, map_neg,
      map_one, map_natCast]
    ring
  rw [hj, C_mul_X_pow_eq_monomial, rieszFunctional_monomial]

/-- A sequence is completely monotone iff its Riesz functional is nonnegative on every
`X ^ k (1 - X) ^ n`. -/
theorem isCompletelyMonotoneSeq_iff_rieszFunctional_nonneg :
    IsCompletelyMonotoneSeq m ↔ ∀ n k : ℕ, 0 ≤ rieszFunctional m (X ^ k * (1 - X) ^ n) := by
  simp only [rieszFunctional_X_pow_mul_one_sub_X_pow, isCompletelyMonotoneSeq_iff]

/-- A sequence is completely monotone iff `(-1) ^ n Δⁿ m ≥ 0` for Mathlib's forward difference
`Δ = fwdDiff 1`. -/
theorem isCompletelyMonotoneSeq_iff_fwdDiff :
    IsCompletelyMonotoneSeq m ↔ ∀ n k : ℕ, 0 ≤ (-1 : ℝ) ^ n * (fwdDiff 1)^[n] m k := by
  have h (n k : ℕ) : (-1 : ℝ) ^ n * (fwdDiff 1)^[n] m k =
      ∑ j ∈ range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) * m (k + j) := by
    rw [fwdDiff_iter_eq_sum_shift, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (mem_range.mp hj))
    have h1 : (-1 : ℝ) ^ i * (-1) ^ i = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [Nat.add_sub_cancel_left, smul_eq_mul, mul_one, zsmul_eq_mul, pow_add]
    push_cast
    linear_combination ((-1 : ℝ) ^ j * ((j + i).choose j : ℝ) * m (k + j)) * h1
  simp only [h, isCompletelyMonotoneSeq_iff]

/-- The terms of a completely monotone sequence are nonnegative. -/
theorem IsCompletelyMonotoneSeq.nonneg (h : IsCompletelyMonotoneSeq m) (k : ℕ) : 0 ≤ m k := by
  simpa using isCompletelyMonotoneSeq_iff.mp h 0 k

/-- A completely monotone sequence is antitone. -/
theorem IsCompletelyMonotoneSeq.antitone (h : IsCompletelyMonotoneSeq m) : Antitone m :=
  antitone_nat_of_succ_le fun k => by
    simpa [sum_range_succ, ← sub_eq_add_neg] using isCompletelyMonotoneSeq_iff.mp h 1 k

/-- The Riesz functional of a completely monotone sequence is nonnegative on the Bernstein
polynomials. -/
theorem IsCompletelyMonotoneSeq.rieszFunctional_bernsteinPolynomial_nonneg
    (h : IsCompletelyMonotoneSeq m) (n j : ℕ) :
    0 ≤ rieszFunctional m (bernsteinPolynomial ℝ n j) := by
  rw [bernsteinPolynomial, ← map_natCast C, mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul]
  exact mul_nonneg (Nat.cast_nonneg _) (isCompletelyMonotoneSeq_iff_rieszFunctional_nonneg.mp h _ _)

/-- The Riesz functional values of the Bernstein polynomials of degree `n` sum to `m 0`. -/
theorem sum_rieszFunctional_bernsteinPolynomial {R : Type*} [CommRing R] (m : ℕ → R) (n : ℕ) :
    ∑ j ∈ range (n + 1), rieszFunctional m (bernsteinPolynomial R n j) = m 0 := by
  rw [← map_sum, bernsteinPolynomial.sum, rieszFunctional_one]

/-- The binomial moments of the Riesz functional values of the Bernstein polynomials:
`∑_{j ≤ n} C(j, k) L_m (bernsteinPolynomial R n j) = C(n, k) m k`. -/
theorem sum_choose_mul_rieszFunctional_bernsteinPolynomial {R : Type*} [CommRing R]
    (m : ℕ → R) (n k : ℕ) :
    ∑ j ∈ range (n + 1), (j.choose k : R) * rieszFunctional m (bernsteinPolynomial R n j) =
      n.choose k * m k := by
  have h := congrArg (rieszFunctional m) (bernsteinPolynomial.sum_choose_smul R n k)
  simp only [map_sum, map_nsmul, rieszFunctional_X_pow] at h
  simpa only [nsmul_eq_mul] using h

/-- For a completely monotone `m` and `k ≤ n`, the `k`-th moment
`∑_{j ≤ n} L_m (bernsteinPolynomial ℝ n j) (j / n) ^ k` of the Bernstein atoms exceeds `m k` by
at most `m 0 * C(k, 2) / n`. -/
theorem IsCompletelyMonotoneSeq.sum_rieszFunctional_bernsteinPolynomial_mul_div_pow_sub_mem
    (h : IsCompletelyMonotoneSeq m) {n k : ℕ} (hkn : k ≤ n) :
    ∑ j ∈ range (n + 1), rieszFunctional m (bernsteinPolynomial ℝ n j) * ((j : ℝ) / n) ^ k -
      m k ∈ Set.Icc 0 (m 0 * ((k.choose 2 : ℝ) / n)) := by
  have hC : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
  have hmk : ∑ j ∈ range (n + 1), rieszFunctional m (bernsteinPolynomial ℝ n j) *
      ((j.choose k : ℝ) / n.choose k) = m k := by
    simp_rw [mul_div_assoc', ← sum_div, mul_comm (rieszFunctional m _)]
    rw [sum_choose_mul_rieszFunctional_bernsteinPolynomial, mul_div_cancel_left₀ _ hC]
  have hjn {j : ℕ} (hj : j ∈ range (n + 1)) : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [← hmk, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine ⟨sum_nonneg fun j hj => mul_nonneg (h.rieszFunctional_bernsteinPolynomial_nonneg n j)
    (sub_nonneg.mpr (Nat.choose_div_choose_le_div_pow (hjn hj) k)), ?_⟩
  rw [← sum_rieszFunctional_bernsteinPolynomial m n, sum_mul]
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
    (Nat.div_pow_sub_choose_div_choose_le (hjn hj) k)
    (h.rieszFunctional_bernsteinPolynomial_nonneg n j)

/-! ### Checks -/

/-- `(1, 1/2, 0, 0, …)` is not completely monotone: `n = 3`, `k = 0` gives `-1/2`. -/
example : ¬ IsCompletelyMonotoneSeq fun k => if k = 0 then 1 else if k = 1 then 1 / 2 else 0 :=
  fun h => by
    have := isCompletelyMonotoneSeq_iff.mp h 3 0
    norm_num [sum_range_succ, Nat.choose] at this

/-- The moments `2 ^ k` of `δ₂` fail at `n = 1`, `k = 0`. -/
example : ¬ IsCompletelyMonotoneSeq fun k => (2 : ℝ) ^ k := fun h => by
  have := isCompletelyMonotoneSeq_iff.mp h 1 0
  norm_num [sum_range_succ] at this

/-- The moments `(-1) ^ k` of `δ₋₁` fail at `n = 0`, `k = 1`. -/
example : ¬ IsCompletelyMonotoneSeq fun k => (-1 : ℝ) ^ k := fun h => by
  have := isCompletelyMonotoneSeq_iff.mp h 0 1
  norm_num at this

end TauCeti
