/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel

/-!
# Splitting a rectangle of indices along a diagonal band

A double sum of `f j k` over the rectangle `j < m`, `k < m + N` of natural numbers splits into the
sum over the pairs with `j + N < k`, the sum over the pairs with `k + N < j`, and the sum over the
diagonal band `|j - k| ≤ N`; the rectangle is just wide enough to contain the band. This is the
index bookkeeping of Bony's decomposition of a product of two truncated Littlewood–Paley series
into two paraproducts and a resonant part.

## Main results

* `Finset.sum_range_sum_range_add_eq`: the splitting of the rectangle.
-/

public section

namespace Finset

/-- **Splitting a rectangle of indices along a diagonal band.** The sum of `f j k` over `j < m` and
`k < m + N` is the sum over the pairs with `j + N < k`, plus the sum over the pairs with
`k + N < j`, plus the sum over the band `|j - k| ≤ N`. -/
theorem sum_range_sum_range_add_eq {A : Type*} [AddCommMonoid A] (f : ℕ → ℕ → A) (N m : ℕ) :
    ∑ j ∈ range m, ∑ k ∈ range (m + N), f j k =
      ∑ k ∈ range (m + N), ∑ j ∈ range (k - N), f j k +
        ∑ j ∈ range m, ∑ k ∈ range (j - N), f j k +
        ∑ j ∈ range m, ∑ k ∈ Icc (j - N) (j + N), f j k := by
  have hswap : ∑ k ∈ range (m + N), ∑ j ∈ range (k - N), f j k =
      ∑ j ∈ range m, ∑ k ∈ Ico (j + N + 1) (m + N), f j k :=
    sum_comm' fun k j ↦ by simp only [mem_range, mem_Ico]; omega
  rw [hswap, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [mem_range] at hj
  have hIcc : Icc (j - N) (j + N) = Ico (j - N) (j + N + 1) := by
    ext k
    simp only [mem_Icc, mem_Ico]
    omega
  rw [hIcc, range_eq_Ico, range_eq_Ico,
    ← sum_Ico_consecutive _ (Nat.zero_le (j + N + 1)) (by omega : _ ≤ m + N),
    ← sum_Ico_consecutive _ (Nat.zero_le (j - N)) (by omega : _ ≤ j + N + 1)]
  abel

end Finset
