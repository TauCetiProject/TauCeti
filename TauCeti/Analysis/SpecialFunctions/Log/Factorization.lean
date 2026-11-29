/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Logarithmic subtotals of prime multiplicities

The logarithm of a natural number bounds the log-weighted sum of its prime multiplicities
on any finite set. The sum may include composite indices, which have zero multiplicity.
-/

public section

namespace Real

/-- Restricting the log-weighted factorization sum to a finite set can only decrease it. -/
theorem sum_factorization_mul_log_le (n : ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, (n.factorization p : ℝ) * log p ≤ log n := by
  rw [log_nat_eq_sum_factorization n, Finsupp.sum]
  calc
    _ = ∑ p ∈ S ∩ n.factorization.support, (n.factorization p : ℝ) * log p := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro p hp hp'
      have h : p ∉ n.factorization.support := fun h ↦ hp' (Finset.mem_inter.mpr ⟨hp, h⟩)
      simp [Finsupp.notMem_support_iff.mp h]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun p _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg p))

end Real
