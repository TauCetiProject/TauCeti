/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Discrepancy.Star
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Convergents
import TauCeti.Algebra.Order.Floor.BigOperators
import TauCeti.Algebra.Order.Floor.Abs
import TauCeti.Algebra.Order.Floor.Ring

/-!
# Discrepancy of rotation blocks

A reduced rational rotation visits an equally spaced grid. If its lifted points move by
amounts in `[a, b]`, the size-weighted star discrepancy of their fractional parts is at most
`1 + q * (b - a)`. The estimate allows points to cross an integer: strict cut counts are sums
of differences of floors, and Hermite's identity evaluates the bounding sums.

For a rotation whose continued fraction has not terminated at `k + 1` and a convergent
denominator `qₖ`, the displacements all have the same sign and lie between zero and the
convergent error `qₖ α - pₖ`. The strict error estimate
then gives a size-weighted star discrepancy less than `1 + qₖ / qₖ₊₁`, uniformly in the
starting point. This uniformity allows consecutive orbit blocks to be concatenated.

## References

* H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods*, CBMS-NSF
  Regional Conference Series in Applied Mathematics 63, SIAM, 1992, proof of Theorem 3.3.
-/

public section

open Finset

namespace TauCeti

/-- A sample whose lifts differ from a reduced rational grid by amounts in `[a, b]` has
size-weighted star discrepancy at most `1 + q * (b - a)`. No restriction on crossing integers
is needed. -/
theorem mul_starDiscrepancy_fract_le_of_sub_mem_Icc {q : ℕ} (y : Fin q → ℝ)
    (p : ℤ) (hpq : IsCoprime p (q : ℤ)) (x a b : ℝ)
    (hy : ∀ j, y j - (x + j * p / q) ∈ Set.Icc a b) :
    q * starDiscrepancy (fun j ↦ Int.fract (y j)) ≤ 1 + q * (b - a) := by
  apply (mul_starDiscrepancy_le_iff _).mpr
  intro t ht
  have hsum (u v : ℝ) :
      ∑ j : Fin q, (⌊u + j * p / q⌋ - ⌊v + j * p / q⌋) =
        ⌊q * u⌋ - ⌊q * v⌋ := by
    exact (Fin.sum_univ_eq_sum_range
      (fun j : ℕ ↦ ⌊u + j * p / (q : ℝ)⌋ - ⌊v + j * p / (q : ℝ)⌋) q).trans
        (Int.sum_floor_sub_floor_mul_div p q hpq u v)
  have hcount : ((univ.filter fun j ↦ Int.fract (y j) < t).card : ℤ) =
      ∑ j, (⌊y j⌋ - ⌊y j - t⌋) := by
    simp_rw [Int.floor_sub_floor_sub_eq_ite _ ht]
    exact (sum_boole _ _).symm
  have hlo : ⌊q * (x + a)⌋ - ⌊q * (x + b - t)⌋ ≤
      ((univ.filter fun j ↦ Int.fract (y j) < t).card : ℤ) := by
    rw [hcount, ← hsum]
    apply sum_le_sum
    intro j _
    apply sub_le_sub <;> apply Int.floor_mono
    · linarith [(hy j).1]
    · linarith [(hy j).2]
  have hhi : ((univ.filter fun j ↦ Int.fract (y j) < t).card : ℤ) ≤
      ⌊q * (x + b)⌋ - ⌊q * (x + a - t)⌋ := by
    rw [hcount, ← hsum]
    apply sum_le_sum
    intro j _
    apply sub_le_sub <;> apply Int.floor_mono
    · linarith [(hy j).2]
    · linarith [(hy j).1]
  have hloR := (Int.cast_le (R := ℝ)).mpr hlo
  have hhiR := (Int.cast_le (R := ℝ)).mpr hhi
  have h₁ := (abs_lt.mp (Int.abs_floor_sub_floor_sub_lt
    (q * (x + b - t)) (q * (x + a)))).1
  have h₂ := (abs_lt.mp (Int.abs_floor_sub_floor_sub_lt
    (q * (x + a - t)) (q * (x + b)))).2
  push_cast at hloR hhiR h₁ h₂
  exact (abs_lt.mpr ⟨by nlinarith, by nlinarith⟩).le

/-- A rotation block at a convergent denominator has size-weighted star discrepancy less than
`1 + qₖ / qₖ₊₁`, for every starting point, provided the continued fraction has not terminated
at `k + 1`. -/
theorem convDen_mul_starDiscrepancy_block_lt {α : ℝ} {k : ℕ}
    (h : ¬(GenContFract.of α).TerminatedAt (k + 1)) (x : ℝ) :
    α.convDen k * starDiscrepancy (fun j : Fin (α.convDen k) ↦
      Int.fract (x + j * α)) < 1 + (α.convDen k : ℝ) / α.convDen (k + 1) := by
  let e := α.convErr k
  have hq := α.cast_convDen_pos k
  have happrox := mul_starDiscrepancy_fract_le_of_sub_mem_Icc
    (fun j : Fin (α.convDen k) ↦ x + j * α) (α.convNum k)
    (α.isCoprime_convNum_convDen k) x (min 0 e) (max 0 e) ?_
  · have hwidth : max 0 e - min 0 e = |e| := by
      rw [max_sub_min_eq_abs]
      simp
    rw [hwidth] at happrox
    have herr := Real.abs_convErr_lt_inv_convDen_succ h
    exact happrox.trans_lt (by
      simpa only [e, mul_one_div, add_comm] using
        add_lt_add_left (mul_lt_mul_of_pos_left herr hq) 1)
  · intro j
    have hj : (0 : ℝ) ≤ (j : ℝ) / α.convDen k ∧ (j : ℝ) / α.convDen k ≤ 1 := by
      constructor
      · positivity
      · apply (div_le_one hq).mpr
        exact_mod_cast j.isLt.le
    have heq : (x + j * α) - (x + j * α.convNum k / α.convDen k) =
        ((j : ℝ) / α.convDen k) * e := by
      dsimp [e]
      rw [Real.convErr_def]
      field_simp
      ring
    rw [heq]
    constructor <;> by_cases he : 0 ≤ e
    · simp only [min_eq_left he]
      exact mul_nonneg hj.1 he
    · rw [min_eq_right (le_of_not_ge he)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hj.2) (neg_nonneg.mpr (le_of_not_ge he))]
    · rw [max_eq_right he]
      nlinarith [mul_nonneg (sub_nonneg.mpr hj.2) he]
    · rw [max_eq_left (le_of_not_ge he)]
      exact mul_nonpos_of_nonneg_of_nonpos hj.1 (le_of_not_ge he)

end TauCeti
