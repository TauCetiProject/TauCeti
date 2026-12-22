/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Residual bounds for ordered reciprocal sums

If `d j` is positive, each denominator with index in `[j, k)` is at least `d j`, and the first
`k` reciprocals sum to one, then the residual after the first `j` terms is at most
`(k - j) / d j`. This is the elementary tail bound used in effective arguments for finite
unit-fraction decompositions. No ordering assumption outside the finite tail is needed.
-/

public section

open scoped BigOperators

namespace TauCeti

/-- **Residual bound for an ordered unit-fraction sum.** If `d j` is positive, each denominator
with index in `[j, k)` is at least `d j`, and the first `k` reciprocals sum to one, then the
residual after the first `j` terms is at most `(k - j) / d j`. -/
theorem one_sub_sum_range_one_div_le (d : ℕ → ℕ) (k j : ℕ)
    (hmono : ∀ i ∈ Finset.Ico j k, d j ≤ d i) (hdj : 0 < d j)
    (hsum : ∑ i ∈ Finset.range k, (1 : ℚ) / d i = 1) :
    1 - ∑ i ∈ Finset.range j, (1 : ℚ) / d i ≤ ((k - j : ℕ) : ℚ) / d j := by
  by_cases hjk : j ≤ k
  · have hsplit : (∑ i ∈ Finset.range j, (1 : ℚ) / d i) +
        ∑ i ∈ Finset.Ico j k, (1 : ℚ) / d i = 1 := by
      rw [Finset.sum_range_add_sum_Ico _ hjk]
      exact hsum
    rw [(eq_sub_of_add_eq' hsplit).symm]
    calc
      ∑ i ∈ Finset.Ico j k, (1 : ℚ) / d i ≤
          ∑ _i ∈ Finset.Ico j k, (1 : ℚ) / d j := by
        apply Finset.sum_le_sum
        intro i hi
        exact one_div_le_one_div_of_le (by exact_mod_cast hdj)
          (by exact_mod_cast hmono i hi)
      _ = ((k - j : ℕ) : ℚ) / d j := by simp [Nat.card_Ico, hjk, div_eq_mul_inv]
  · have hkj : k ≤ j := le_of_not_ge hjk
    have hsplit : ∑ i ∈ Finset.range j, (1 : ℚ) / d i =
        1 + ∑ i ∈ Finset.Ico k j, (1 : ℚ) / d i := by
      calc
        ∑ i ∈ Finset.range j, (1 : ℚ) / d i =
            (∑ i ∈ Finset.range k, (1 : ℚ) / d i) +
              ∑ i ∈ Finset.Ico k j, (1 : ℚ) / d i :=
          (Finset.sum_range_add_sum_Ico (fun i ↦ (1 : ℚ) / d i) hkj).symm
        _ = 1 + ∑ i ∈ Finset.Ico k j, (1 : ℚ) / d i := by rw [hsum]
    have htail_nonneg : 0 ≤ ∑ i ∈ Finset.Ico k j, (1 : ℚ) / d i :=
      Finset.sum_nonneg fun i _hi ↦ one_div_nonneg.mpr (by exact_mod_cast Nat.zero_le (d i))
    rw [hsplit, Nat.sub_eq_zero_of_le hkj, Nat.cast_zero, zero_div]
    simpa only [sub_add_cancel_left] using neg_nonpos.mpr htail_nonneg

end TauCeti
