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

Truncating the row sum after column `n` keeps the Bell number `B(m)` exactly when no column is
lost, that is when `m ≤ n`; otherwise the last term `S(m, m) = 1` is missing. Since `S(m, j)`
counts the partitions of an `m`-element set into `j` blocks, the truncated sum counts those with
at most `n` blocks, and this says when every partition has at most `n` blocks.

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

/-- If `m ≤ n`, the sum of the Stirling numbers `S(m, j)` over `j ≤ n` is the Bell number
`B(m)`. -/
theorem sum_range_stirlingSecond_eq_bell {m n : ℕ} (h : m ≤ n) :
    ∑ j ∈ range (n + 1), stirlingSecond m j = Nat.bell m := by
  rw [bell_eq_sum_stirlingSecond]
  exact (sum_subset (range_mono (Nat.succ_le_succ h)) fun j _ hj =>
    stirlingSecond_eq_zero_of_lt (by simpa using hj)).symm

/-- If `n < m`, the sum of the Stirling numbers `S(m, j)` over `j ≤ n` is less than the Bell
number `B(m)`: the term `S(m, m) = 1` is missing. -/
theorem sum_range_stirlingSecond_lt_bell {m n : ℕ} (h : n < m) :
    ∑ j ∈ range (n + 1), stirlingSecond m j < Nat.bell m := by
  rw [bell_eq_sum_stirlingSecond]
  exact sum_lt_sum_of_subset (range_mono (Nat.succ_le_succ h.le)) (self_mem_range_succ m)
    (by simpa using h.not_ge) (by simp [stirlingSecond_self]) fun _ _ _ => Nat.zero_le _

/-- The sum of the Stirling numbers `S(m, j)` over `j ≤ n` is the Bell number `B(m)` if and only
if `m ≤ n`. -/
theorem sum_range_stirlingSecond_eq_bell_iff {m n : ℕ} :
    ∑ j ∈ range (n + 1), stirlingSecond m j = Nat.bell m ↔ m ≤ n :=
  ⟨fun h => le_of_not_gt fun hnm => (sum_range_stirlingSecond_lt_bell hnm).ne h,
    sum_range_stirlingSecond_eq_bell⟩

end Nat
