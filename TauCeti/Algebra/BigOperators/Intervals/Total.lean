/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Reindexing a double sum over natural intervals by the total

A sum of `G k m` over `1 ≤ k ≤ N` and `m ≤ N`, whose terms with `k + m > N` vanish, is the sum
over the totals `1 ≤ n ≤ N` of the sums of `G k (n - k)` over `1 ≤ k ≤ n`
(`Finset.sum_Icc_sum_range_eq_sum_Icc_sum_Icc`). This is Mathlib's triangular exchange
`Finset.sum_Ico_Ico_comm` after substituting `n = k + m`.
-/

public section

namespace Finset

/-- Reindexing a double sum over `1 ≤ k ≤ N` and `m ≤ N` by the total `n = k + m`, when the
terms with `k + m > N` vanish. -/
theorem sum_Icc_sum_range_eq_sum_Icc_sum_Icc {M : Type*} [AddCommMonoid M] {N : ℕ}
    (G : ℕ → ℕ → M) (hG : ∀ k m, N < k + m → G k m = 0) :
    ∑ k ∈ Icc 1 N, ∑ m ∈ range (N + 1), G k m = ∑ n ∈ Icc 1 N, ∑ k ∈ Icc 1 n, G k (n - k) := by
  simp_rw [← Ico_add_one_right_eq_Icc]
  rw [← sum_Ico_Ico_comm 1 (N + 1) fun k n ↦ G k (n - k)]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_Ico_eq_sum_range]
  simp_rw [Nat.add_sub_cancel_left]
  refine (sum_subset (range_subset_range.2 (Nat.sub_le _ _)) fun m _ hm ↦ hG k m ?_).symm
  simp only [mem_range] at hm
  omega

end Finset
