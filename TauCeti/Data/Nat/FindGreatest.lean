/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Find

/-!
# The last grid point at or before a point

Let `u 0, …, u k` be a grid in an ordered type and `ξ` a point. The index
`Nat.findGreatest (fun i ↦ u i ≤ ξ) k` of the last grid point at or before `ξ` locates `ξ` in the
grid; it is `0` if there is no such grid point. This file proves the two facts that are used when a
function is sampled along the grid.

* `MonotoneOn.filter_range_eq_range_findGreatest`: if the grid is monotone, then the cells
  `[u i, u (i + 1)]` that are completed at `ξ`, that is, those with `i < k` and `u (i + 1) ≤ ξ`, are
  exactly the cells before this index.
* `TauCeti.le_apply_findGreatest_add`: if `ξ ≤ u k` and the gaps of the grid are at most `δ`, then
  `ξ` exceeds the grid point with this index by at most `δ`.
-/

public section

/-- For a grid `u 0, …, u k` that is monotone, the indices `i < k` with `u (i + 1) ≤ ξ` are those
below the last index `i ≤ k` with `u i ≤ ξ`. If there is no such last index, both sets are empty. -/
theorem MonotoneOn.filter_range_eq_range_findGreatest {α : Type*} [Preorder α] [DecidableLE α]
    {u : ℕ → α} {k : ℕ} (hu : MonotoneOn u (Set.Iic k)) (ξ : α) :
    {i ∈ Finset.range k | u (i + 1) ≤ ξ} =
      Finset.range (Nat.findGreatest (fun i ↦ u i ≤ ξ) k) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h ↦ Nat.le_findGreatest h.1 h.2, fun h ↦ ?_⟩
  have hk : Nat.findGreatest (fun i ↦ u i ≤ ξ) k ≤ k := Nat.findGreatest_le k
  exact ⟨h.trans_le hk, (hu (Set.mem_Iic.2 (h.trans_le hk)) (Set.mem_Iic.2 hk) h).trans
    (Nat.findGreatest_of_ne_zero (P := fun i ↦ u i ≤ ξ) rfl (by omega))⟩

/-- Let `u 0, …, u k` be a grid with gaps at most `δ`, where `0 ≤ δ`, and let `ξ ≤ u k`. Then `ξ`
is at most `δ` above the last grid point at or before `ξ`, and at most `δ` above `u 0` if there is
no such grid point. The grid need not be monotone. -/
theorem TauCeti.le_apply_findGreatest_add {α : Type*} [LinearOrder α] [AddZeroClass α]
    [AddLeftMono α] {u : ℕ → α} {k : ℕ} {ξ δ : α} (hξ : ξ ≤ u k) (hδ : 0 ≤ δ)
    (hu : ∀ i < k, u (i + 1) ≤ u i + δ) :
    ξ ≤ u (Nat.findGreatest (fun i ↦ u i ≤ ξ) k) + δ := by
  rcases (Nat.findGreatest_le (P := fun i ↦ u i ≤ ξ) k).lt_or_eq with h | h
  · exact (not_le.1 (Nat.findGreatest_is_greatest (P := fun i ↦ u i ≤ ξ)
      (Nat.lt_succ_self _) h)).le.trans (hu _ h)
  · rw [h]
    exact le_add_of_le_of_nonneg hξ hδ
