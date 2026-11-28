/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Logarithmic sums of prime multiplicities

The logarithm of a natural number bounds its prime multiplicities weighted by the
logarithms of the primes, even when the sum uses only some of the prime factors.
-/

public section

open Finset

namespace Nat

/-- A finite sum of logarithmically weighted prime multiplicities is at most the logarithm
of the integer being factored. This also holds at zero with the totalized multiplicity. -/
theorem sum_multiplicity_mul_log_le_log (n : ℕ) (s : Finset Nat.Primes) :
    ∑ p ∈ s, (multiplicity p.val n : ℝ) * Real.log p.val ≤ Real.log n := by
  let e : Nat.Primes ↪ ℕ := ⟨Subtype.val, Nat.Primes.coe_nat_injective⟩
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  calc
    _ = ∑ p ∈ s.map e, (n.factorization p : ℝ) * Real.log p := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [Nat.multiplicity_eq_factorization p.prop]
        rfl
    _ = ∑ p ∈ s.map e ∩ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro p hp hout
      have h : p ∉ n.factorization.support := by
        rw [Nat.support_factorization]
        exact fun hin ↦ hout (Finset.mem_inter.mpr ⟨hp, hin⟩)
      simp [Finsupp.notMem_support_iff.mp h]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun p _ _ ↦
      mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

end Nat
