/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Order.Interval.Finset.Nat

/-!
# Integral residuals of finite unit-fraction sums

Clearing the denominators in a proper prefix of a positive finite unit-fraction decomposition of
one gives a positive integer. This is the arithmetic input to effective denominator recurrences.
-/

public section

open scoped BigOperators

namespace TauCeti

/-- **Prefix integrality for a unit-fraction sum.** If positive natural denominators have reciprocal
sum one, then the product of the denominators in any proper prefix times the remaining sum is a
positive natural number. -/
theorem exists_pos_nat_eq_prod_mul_one_sub_sum_range_one_div (d : ℕ → ℕ) (k j : ℕ)
    (hd : ∀ i ≤ j, 0 < d i) (hjk : j < k)
    (hsum : ∑ i ∈ Finset.range k, (1 : ℚ) / d i = 1) :
    ∃ t : ℕ, 0 < t ∧
      ((∏ i ∈ Finset.range j, d i : ℕ) : ℚ) *
        (1 - ∑ i ∈ Finset.range j, (1 : ℚ) / d i) = t := by
  let P := ∏ i ∈ Finset.range j, d i
  let A := ∑ i ∈ Finset.range j, P / d i
  have hdvd (i : ℕ) (hi : i ∈ Finset.range j) : d i ∣ P := by
    exact Finset.dvd_prod_of_mem d hi
  have hterm (i : ℕ) (hi : i ∈ Finset.range j) :
      (P : ℚ) * ((1 : ℚ) / d i) = (P / d i : ℕ) := by
    rw [Nat.cast_div_charZero (hdvd i hi)]
    simp [div_eq_mul_inv]
  have hclear :
      (P : ℚ) * (1 - ∑ i ∈ Finset.range j, (1 : ℚ) / d i) = (P : ℚ) - A := by
    rw [mul_sub, mul_one, Finset.mul_sum]
    congr 1
    simpa [A] using Finset.sum_congr rfl hterm
  have hsplit : (∑ i ∈ Finset.range j, (1 : ℚ) / d i) +
      ∑ i ∈ Finset.Ico j k, (1 : ℚ) / d i = 1 := by
    rw [Finset.sum_range_add_sum_Ico _ hjk.le]
    exact hsum
  have hres_pos : (0 : ℚ) < 1 - ∑ i ∈ Finset.range j, (1 : ℚ) / d i := by
    rw [(eq_sub_of_add_eq' hsplit).symm]
    apply Finset.sum_pos'
    · intro i _hi
      exact one_div_nonneg.mpr (by exact_mod_cast Nat.zero_le (d i))
    · refine ⟨j, Finset.mem_Ico.mpr ⟨le_rfl, hjk⟩, ?_⟩
      exact one_div_pos.mpr (by exact_mod_cast hd j le_rfl)
  have hP_pos : 0 < P := Nat.pos_of_ne_zero <| Finset.prod_ne_zero_iff.mpr fun i hi ↦
    (hd i (Finset.mem_range.1 hi).le).ne'
  have hPA_pos : (0 : ℚ) < (P : ℚ) - A := by
    rw [← hclear]
    exact mul_pos (by exact_mod_cast hP_pos) hres_pos
  have hAP : A ≤ P := by exact_mod_cast (sub_pos.mp hPA_pos).le
  refine ⟨P - A, Nat.sub_pos_of_lt (by exact_mod_cast sub_pos.mp hPA_pos), ?_⟩
  rw [hclear]
  exact (Nat.cast_sub hAP).symm

end TauCeti
