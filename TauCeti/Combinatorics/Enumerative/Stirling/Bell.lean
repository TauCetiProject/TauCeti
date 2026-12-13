/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Bell
public import TauCeti.Combinatorics.Enumerative.Stirling.Binomial

/-!
# Bell numbers as row sums of Stirling numbers

Summing the binomial recurrence for Stirling numbers of the second kind over the columns
gives the recurrence for the Bell numbers.

## References

* L. Comtet, *Advanced Combinatorics*, §5.4, [4a], p. 210.
-/

public section

open Finset

namespace Nat

/-- The `n`-th Bell number is the sum of the second-kind Stirling numbers in row `n`. -/
theorem bell_eq_sum_stirlingSecond (n : ℕ) :
    Nat.bell n = ∑ k ∈ range (n + 1), stirlingSecond n k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ n =>
      -- Reflect the Bell sum to replace `(n - i).bell` by `i.bell`, and peel off column zero.
      rw [bell_succ, ← range_succ_eq_Iic, ← sum_range_reflect]
      rw [sum_range_succ' _ (n + 1), stirlingSecond_succ_zero, add_zero]
      simp_rw [stirlingSecond_succ_succ_eq_sum_choose]
      rw [sum_comm]
      refine sum_congr rfl fun i hi ↦ ?_
      have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      have hrow : ∑ k ∈ range (n + 1), stirlingSecond i k = i.bell := by
        rw [ih i (mem_range.mp hi)]
        symm
        exact sum_subset (range_mono (Nat.succ_le_succ hin)) fun k _ hk ↦
          stirlingSecond_eq_zero_of_lt (by simpa using hk)
      simp only [Nat.add_sub_cancel, choose_symm hin, Nat.sub_sub_self hin, ← mul_sum, hrow]

end Nat
