/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Lattice.Fold
import TauCeti.Data.ZMod.FinEquiv

/-!
# Closest predecessors on a cycle

In `ZMod n`, the forward distance from `x` to `y` is `(y - x).val`. In a nonempty finite
set of marked positions, the closest predecessor of `y` is the mark minimizing that distance.
This includes wrap-around and permits `y` itself when it is marked.
-/

public section

namespace ZMod

/-- The first position in `s` reached by moving backwards from `y`, starting at `y` itself. -/
def closestPredecessor {n : ℕ} [NeZero n] (y : ZMod n) (s : Finset (ZMod n))
    (hs : s.Nonempty) : ZMod n :=
  y - finEquiv n ⟨s.inf' hs (fun x ↦ (y - x).val), by
    obtain ⟨x, hx⟩ := hs
    exact (s.inf'_le (fun z ↦ (y - z).val) hx).trans_lt (val_lt _)⟩

/-- Subtracting the least forward distance gives the closest predecessor. -/
lemma closestPredecessor_def {n : ℕ} [NeZero n] (y : ZMod n) (s : Finset (ZMod n))
    (hs : s.Nonempty) : y.closestPredecessor s hs = y - (s.inf' hs fun x ↦ (y - x).val : ℕ) := by
  simp only [closestPredecessor, finEquiv_apply]

/-- The closest predecessor is a marked position. -/
@[simp] theorem closestPredecessor_mem {n : ℕ} [NeZero n] (y : ZMod n) {s : Finset (ZMod n)}
    (hs : s.Nonempty) : y.closestPredecessor s hs ∈ s := by
  obtain ⟨x, hx, he⟩ := s.exists_mem_eq_inf' hs (fun x ↦ (y - x).val)
  simpa only [closestPredecessor_def, he, natCast_zmod_val, sub_sub_cancel] using hx

/-- The closest predecessor minimizes the forward distance to `y` among the marks. -/
theorem val_sub_closestPredecessor_le {n : ℕ} [NeZero n] (y : ZMod n)
    {s : Finset (ZMod n)} (hs : s.Nonempty) {x : ZMod n} (hx : x ∈ s) :
    (y - y.closestPredecessor s hs).val ≤ (y - x).val := by
  have hlt : s.inf' hs (fun x ↦ (y - x).val) < n :=
    (s.inf'_le (fun x ↦ (y - x).val) hx).trans_lt (val_lt _)
  simpa only [closestPredecessor_def, sub_sub_cancel, val_natCast_of_lt hlt] using
    s.inf'_le (fun x ↦ (y - x).val) hx

/-- Membership and minimal distance characterize the closest predecessor. -/
theorem closestPredecessor_eq_iff {n : ℕ} [NeZero n] (y : ZMod n) {s : Finset (ZMod n)}
    (hs : s.Nonempty) {x : ZMod n} :
    y.closestPredecessor s hs = x ↔ x ∈ s ∧ ∀ z ∈ s, (y - x).val ≤ (y - z).val := by
  constructor
  · rintro rfl
    exact ⟨y.closestPredecessor_mem hs, fun _ hz ↦ y.val_sub_closestPredecessor_le hs hz⟩
  · rintro ⟨hx, hmin⟩
    have he := val_injective n (le_antisymm (y.val_sub_closestPredecessor_le hs hx)
      (hmin _ (y.closestPredecessor_mem hs)))
    simpa using congrArg (y - ·) he

/-- The closest predecessor is the starting point exactly when it is marked. -/
@[simp] theorem closestPredecessor_eq_self_iff {n : ℕ} [NeZero n] (y : ZMod n)
    {s : Finset (ZMod n)} (hs : s.Nonempty) : y.closestPredecessor s hs = y ↔ y ∈ s := by
  simp [closestPredecessor_eq_iff]

end ZMod
