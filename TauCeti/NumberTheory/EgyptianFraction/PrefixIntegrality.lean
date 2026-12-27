/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Cast.Field

/-!
# Integral residuals of finite unit-fraction sums

Clearing the denominators in any finite family of positive unit fractions with sum less than one
gives a positive integer residual. The proper-prefix case is the arithmetic input to effective
denominator recurrences.
-/

public section

open scoped BigOperators

/-- A positive common multiple clears a finite unit-fraction residual to a positive natural
number whenever the reciprocal sum is less than one. -/
theorem Finset.exists_pos_nat_eq_mul_one_sub_sum_one_div {ι K : Type*}
    [DivisionRing K] [PartialOrder K] [IsStrictOrderedRing K] (s : Finset ι) (d : ι → ℕ)
    {m : ℕ} (hm : 0 < m) (hdvd : ∀ i ∈ s, d i ∣ m)
    (hs : ∑ i ∈ s, (1 : K) / d i < 1) :
    ∃ t : ℕ, 0 < t ∧ (m : K) * (1 - ∑ i ∈ s, (1 : K) / d i) = t := by
  let A := ∑ i ∈ s, m / d i
  have hterm (i : ι) (hi : i ∈ s) :
      (m : K) * ((1 : K) / d i) = (m / d i : ℕ) := by
    rw [Nat.cast_div_charZero (hdvd i hi)]
    simp [div_eq_mul_inv]
  have hclear :
      (m : K) * (1 - ∑ i ∈ s, (1 : K) / d i) = (m : K) - A := by
    rw [mul_sub, mul_one, Finset.mul_sum]
    congr 1
    simpa [A] using Finset.sum_congr rfl hterm
  have hmA_pos : (0 : K) < (m : K) - A := by
    rw [← hclear]
    exact mul_pos (by exact_mod_cast hm) (sub_pos.mpr hs)
  have hAm : A ≤ m := by exact_mod_cast (sub_pos.mp hmA_pos).le
  refine ⟨m - A, Nat.sub_pos_of_lt (by exact_mod_cast sub_pos.mp hmA_pos), ?_⟩
  rw [hclear]
  exact (Nat.cast_sub hAm).symm

/-- The product of positive natural denominators clears a finite unit-fraction residual to a
positive natural number whenever the reciprocal sum is less than one. -/
theorem Finset.exists_pos_nat_eq_prod_mul_one_sub_sum_one_div {ι K : Type*}
    [DivisionRing K] [PartialOrder K] [IsStrictOrderedRing K] (s : Finset ι) (d : ι → ℕ)
    (hd : ∀ i ∈ s, 0 < d i) (hs : ∑ i ∈ s, (1 : K) / d i < 1) :
    ∃ t : ℕ, 0 < t ∧
      ((∏ i ∈ s, d i : ℕ) : K) * (1 - ∑ i ∈ s, (1 : K) / d i) = t := by
  exact s.exists_pos_nat_eq_mul_one_sub_sum_one_div d (Finset.prod_pos hd)
    (fun i hi ↦ Finset.dvd_prod_of_mem d hi) hs

namespace TauCeti

/-- If a reciprocal sum is at most one and its denominators are positive through a proper
prefix's first omitted term, the prefix product clears its residual to a positive natural number. -/
theorem exists_pos_nat_eq_prod_mul_one_sub_sum_range_one_div {K : Type*}
    [DivisionRing K] [PartialOrder K] [IsStrictOrderedRing K] [PosMulReflectLT K]
    (d : ℕ → ℕ) (k j : ℕ)
    (hd : ∀ i ≤ j, 0 < d i) (hjk : j < k)
    (hsum : ∑ i ∈ Finset.range k, (1 : K) / d i ≤ 1) :
    ∃ t : ℕ, 0 < t ∧
      ((∏ i ∈ Finset.range j, d i : ℕ) : K) *
        (1 - ∑ i ∈ Finset.range j, (1 : K) / d i) = t := by
  apply Finset.exists_pos_nat_eq_prod_mul_one_sub_sum_one_div (Finset.range j) d
    (fun i hi ↦ hd i (Finset.mem_range.mp hi).le)
  exact (Finset.sum_lt_sum_of_subset (Finset.range_subset_range.mpr hjk.le)
    (Finset.mem_range.mpr hjk) Finset.notMem_range_self
    (one_div_pos.mpr (by exact_mod_cast hd j le_rfl))
    fun i _ _ ↦ one_div_nonneg.mpr (by exact_mod_cast Nat.zero_le (d i))).trans_le hsum

end TauCeti
