/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz
-/
module

public import Mathlib.Order.Iterate

/-!
# Comparison at a finite iteration step

If the total growth along a finite sequence is bounded by the iterates of a monotone map,
then at some step of the sequence the map bounds the next term.
-/

public section

open Function

/-- If a sequence ends at or below the corresponding iterate of a monotone map applied to its
initial term, some step of the sequence ends at or below the map applied to the preceding term. -/
theorem Monotone.exists_lt_step_le_of_le_iterate {α : Type*} [Preorder α]
    [Std.Total (α := α) (· ≤ ·)]
    {f : α → α} (hf : Monotone f) {u : ℕ → α} {n : ℕ} (hn : 0 < n)
    (h : u n ≤ f^[n] (u 0)) : ∃ k < n, u (k + 1) ≤ f (u k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  by_contra hfail
  have hstep (j : ℕ) (hj : j < m + 1) : f (u j) < u (j + 1) := by
    have hnot : ¬u (j + 1) ≤ f (u j) := fun hle ↦ hfail ⟨j, hj, hle⟩
    exact lt_of_le_not_ge ((total_of (· ≤ ·) _ _).resolve_right hnot) hnot
  have hbound (j : ℕ) (hj : j ≤ m) : f^[j] (u 0) ≤ u j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [iterate_succ_apply']
      exact (hf (ih (by omega))).trans (hstep j (by omega)).le
  rw [iterate_succ_apply'] at h
  exact ((hf (hbound m le_rfl)).trans_lt (hstep m (Nat.lt_succ_self m))).not_ge h
