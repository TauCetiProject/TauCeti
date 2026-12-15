/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.DepthFirstForest.Basic
public import TauCeti.RepresentationTheory.Quiver.Acyclic.Basic

/-!
# Depth-first forests and acyclicity

This file applies depth-first forests (`TauCeti.IsDFSForest`) to a quiver, with an arc from `a`
to `b` when there is an arrow `a ⟶ b`. The finishing times detect cycles: a back arc closes a
cycle with the tree path from its head to its tail, and every other arc points to a vertex that
finishes earlier.

## Main statements

* `TauCeti.IsDFSForest.isAcyclic_iff`: a quiver is acyclic exactly when the finishing times of a
  depth-first forest decrease strictly along every arrow.

## References

* Jeff Erickson, *Algorithms*, first edition (2019), Chapter 6, "Depth-First Search": §6.2 and
  §6.3 for acyclicity.
-/

public section

namespace TauCeti.IsDFSForest

open _root_.Quiver

variable {V : Type*} [_root_.Quiver V] {pre post : V → ℕ} {parent : V → Option V}

/-- A quiver is acyclic exactly when the finishing times of a depth-first forest decrease
strictly along every arrow. -/
theorem isAcyclic_iff (h : IsDFSForest (fun a b : V ↦ Nonempty (a ⟶ b)) pre post parent) :
    TauCeti.Quiver.IsAcyclic V ↔ ∀ u v : V, Nonempty (u ⟶ v) → post v < post u := by
  refine ⟨fun hV u v ⟨e⟩ ↦ ?_,
    fun hpost ↦ TauCeti.Quiver.isAcyclic_of_forall_hom_lt (f := post) fun a b e ↦ hpost a b ⟨e⟩⟩
  -- A back arc, a loop included, closes a cycle with the tree path from its head.
  have hvu : ¬IsAncestor parent v u := fun hvu ↦
    (hvu.nonempty_path h.rel_of_parent_eq_some).elim fun p ↦ (hV.isEmpty_hom_of_path p).false e
  rcases h.isAncestor_or_isAncestor_or_post_lt ⟨e⟩ with huv | huv | huv
  · refine lt_of_le_of_ne ((h.isAncestor_iff u v).1 huv).2 fun hp ↦ ?_
    obtain rfl := h.post_injective hp
    exact hvu .rfl
  · exact absurd huv hvu
  · exact huv.trans (h.pre_lt_post u)

end TauCeti.IsDFSForest
