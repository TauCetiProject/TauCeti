/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Sums of interleaving sequences

For two interleaving sequences, the excess of the longer sum lies between its two endpoints.
-/

public section

namespace Finset

/-- If the first `n` entries of `b` interleave the first `n + 1` entries of `a`, the difference
between the two sums lies between the last and the first entry of `a`. -/
theorem sum_range_succ_sub_sum_range_mem_Icc {G : Type*} [AddCommGroup G] [PartialOrder G]
    [IsOrderedAddMonoid G] {n : ℕ} {a b : ℕ → G}
    (h₁ : ∀ i < n, b i ≤ a i) (h₂ : ∀ i < n, a (i + 1) ≤ b i) :
    (∑ i ∈ range (n + 1), a i) - ∑ i ∈ range n, b i ∈ Set.Icc (a n) (a 0) := by
  constructor
  · rw [le_sub_iff_add_le, sum_range_succ, add_comm (a n)]
    exact add_le_add_left (sum_le_sum fun i hi ↦ h₁ i (mem_range.mp hi)) _
  · rw [sub_le_iff_le_add, sum_range_succ', add_comm (a 0)]
    exact add_le_add_left (sum_le_sum fun i hi ↦ h₂ i (mem_range.mp hi)) _

end Finset
