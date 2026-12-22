/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# When a cycle factor recovers the permutation

`Equiv.Perm.cycleOf_eq_self_iff` characterizes `σ.cycleOf k = σ` by requiring every point
moved by `σ` to lie in the cycle of `k`. In particular, `Equiv.Perm.IsCycleOn.cycleOf_eq`
applies when `σ` is cyclic on a set containing all its moved points and `k` belongs to that
set. Neither result requires the ambient type to be finite.
-/

public section

namespace Equiv.Perm

variable {α : Type*} {σ : Perm α} [DecidableRel σ.SameCycle]

/-- The cycle of `k` in `σ` equals `σ` itself if and only if every point moved by `σ` lies in the
cycle of `k`. -/
theorem cycleOf_eq_self_iff {k : α} :
    σ.cycleOf k = σ ↔ ∀ x, σ x ≠ x → σ.SameCycle k x := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ Equiv.ext fun x ↦ ?_⟩
  · by_contra hsc
    exact hx (h ▸ cycleOf_apply_of_not_sameCycle hsc)
  · by_cases hx : σ x = x
    · rw [cycleOf_apply, hx, ite_self]
    · exact (h x hx).cycleOf_apply

/-- For a permutation cyclic on a set containing all of its moved points, the cycle of any point in
the set is the permutation itself. This also holds when the set is a singleton, where both sides
are the identity. -/
theorem IsCycleOn.cycleOf_eq {s : _root_.Set α}
    (hσ : σ.IsCycleOn s) (hs : {x | σ x ≠ x} ⊆ s) {k : α} (hk : k ∈ s) :
    σ.cycleOf k = σ :=
  cycleOf_eq_self_iff.mpr fun _ hx ↦ hσ.2 hk (hs hx)

end Equiv.Perm
