/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Sums of sliding windows of nonnegative sequences

A window `∑ i < M, x (i + j)` of a nonnegative sequence that ends before `n` is at most the partial
sum `∑ i < n, x i`. Summing the weighted windows `∑ j ≤ k, c_j x (i + j)` over `i + k ≤ n` with
nonnegative weights counts `x n` once, with the weight `c_k`, and each `x i` with `i < n` with
total weight at most `∑ j, c_j`. Such bounds turn the local errors of a multistep recurrence into a
discrete Grönwall inequality.

## Main statements

* `Finset.sum_range_add_le_sum_range`: a window ending before `n` is at most the partial sum up
  to `n`.
* `Finset.sum_range_sum_mul_le`: the bound for the sum of the weighted windows.
-/

public section

namespace Finset

/-- A window sum `∑ i < M, x (i + j)` of a nonnegative sequence that ends before `n` is at most
`∑ i < n, x i`. -/
theorem sum_range_add_le_sum_range {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] {x : ℕ → M} (hx : ∀ i, 0 ≤ x i) {j l n : ℕ} (h : j + l ≤ n) :
    ∑ i ∈ range l, x (i + j) ≤ ∑ i ∈ range n, x i := by
  have hIco : ∑ i ∈ range l, x (i + j) = ∑ i ∈ Ico j (j + l), x i := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    simp only [add_comm j]
  rw [hIco]
  exact sum_le_sum_of_subset_of_nonneg (fun i hi ↦ by simp only [mem_Ico, mem_range] at hi ⊢; omega)
    fun i _ _ ↦ hx i

/-- Summing the windows `∑ j, c_j x (i + j)` over `i + k ≤ n`, with nonnegative weights `c` and a
nonnegative sequence `x`, counts `x n` once, with the weight `c_k`, and each `x i` with `i < n`
with total weight at most `∑ j, c_j`. -/
theorem sum_range_sum_mul_le {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {k : ℕ} {c : Fin (k + 1) → R} (hc : ∀ j, 0 ≤ c j) {x : ℕ → R} (hx : ∀ i, 0 ≤ x i) (n : ℕ) :
    ∑ i ∈ range (n + 1 - k), ∑ j : Fin (k + 1), c j * x (i + j) ≤
      c (Fin.last k) * x n + (∑ j, c j) * ∑ i ∈ range n, x i := by
  rcases lt_or_ge n k with hn | hn
  · rw [Nat.sub_eq_zero_of_le (by omega), sum_range_zero]
    exact add_nonneg (mul_nonneg (hc _) (hx n))
      (mul_nonneg (sum_nonneg fun j _ ↦ hc j) (sum_nonneg fun i _ ↦ hx i))
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hn
  -- the windows of the older indices `j < k` end before `l + k`
  have hold (j : Fin k) : ∑ i ∈ range (l + 1), x (i + j) ≤ ∑ i ∈ range (l + k), x i :=
    sum_range_add_le_sum_range hx (by omega)
  -- the window of the newest index ends at `l + k`
  have hnew : ∑ i ∈ range (l + 1), x (i + k) ≤ x (l + k) + ∑ i ∈ range (l + k), x i := by
    rw [sum_range_succ, add_comm (∑ i ∈ range l, x (i + k))]
    exact add_le_add_right (sum_range_add_le_sum_range hx (by omega)) _
  rw [show l + k + 1 - k = l + 1 by omega, sum_comm, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [← mul_sum, Fin.val_castSucc, Fin.val_last]
  calc _ ≤ ∑ j : Fin k, c j.castSucc * ∑ i ∈ range (l + k), x i +
        c (Fin.last k) * (x (l + k) + ∑ i ∈ range (l + k), x i) :=
      add_le_add (sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hold j) (hc _))
        (mul_le_mul_of_nonneg_left hnew (hc _))
    _ = _ := by rw [← sum_mul]; ring

end Finset
