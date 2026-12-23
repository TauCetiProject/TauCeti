/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Cast.Field

/-!
# Integral residuals of finite unit-fraction sums

Clearing the denominators in any finite family of positive unit fractions with sum less than one
gives a positive integer residual. The proper-prefix case is the arithmetic input to effective
denominator recurrences.
-/

public section

open scoped BigOperators

/-- **Integrality of a cleared unit-fraction residual.** A finite family of positive natural
denominators whose reciprocal sum is less than one has a positive natural residual after
clearing denominators. -/
theorem Finset.exists_pos_nat_eq_prod_mul_one_sub_sum_one_div {ι : Type*} (s : Finset ι)
    (d : ι → ℕ) (hd : ∀ i ∈ s, 0 < d i) (hs : ∑ i ∈ s, (1 : ℚ) / d i < 1) :
    ∃ t : ℕ, 0 < t ∧
      ((∏ i ∈ s, d i : ℕ) : ℚ) * (1 - ∑ i ∈ s, (1 : ℚ) / d i) = t := by
  let P := ∏ i ∈ s, d i
  let A := ∑ i ∈ s, P / d i
  have hdvd (i : ι) (hi : i ∈ s) : d i ∣ P := by
    exact Finset.dvd_prod_of_mem d hi
  have hterm (i : ι) (hi : i ∈ s) :
      (P : ℚ) * ((1 : ℚ) / d i) = (P / d i : ℕ) := by
    rw [Nat.cast_div_charZero (hdvd i hi)]
    simp [div_eq_mul_inv]
  have hclear :
      (P : ℚ) * (1 - ∑ i ∈ s, (1 : ℚ) / d i) = (P : ℚ) - A := by
    rw [mul_sub, mul_one, Finset.mul_sum]
    congr 1
    simpa [A] using Finset.sum_congr rfl hterm
  have hP_pos : 0 < P := Nat.pos_of_ne_zero <| Finset.prod_ne_zero_iff.mpr fun i hi ↦
    (hd i hi).ne'
  have hPA_pos : (0 : ℚ) < (P : ℚ) - A := by
    rw [← hclear]
    exact mul_pos (by exact_mod_cast hP_pos) (sub_pos.mpr hs)
  have hAP : A ≤ P := by exact_mod_cast (sub_pos.mp hPA_pos).le
  refine ⟨P - A, Nat.sub_pos_of_lt (by exact_mod_cast sub_pos.mp hPA_pos), ?_⟩
  rw [hclear]
  exact (Nat.cast_sub hAP).symm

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
  apply Finset.exists_pos_nat_eq_prod_mul_one_sub_sum_one_div (Finset.range j) d
    (fun i hi ↦ hd i (Finset.mem_range.mp hi).le)
  exact (Finset.sum_lt_sum_of_subset (Finset.range_subset_range.mpr hjk.le)
    (Finset.mem_range.mpr hjk) Finset.notMem_range_self
    (one_div_pos.mpr (by exact_mod_cast hd j le_rfl))
    fun i _ _ ↦ one_div_nonneg.mpr (by exact_mod_cast Nat.zero_le (d i))).trans_eq hsum

end TauCeti
