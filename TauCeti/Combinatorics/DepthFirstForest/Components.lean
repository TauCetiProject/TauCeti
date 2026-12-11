/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.DepthFirstForest.Basic
public import TauCeti.Combinatorics.Quiver.StronglyConnectedComponent
public import TauCeti.RepresentationTheory.Quiver.Acyclic.Basic
import TauCeti.RepresentationTheory.Quiver.Acyclic.Rank

/-!
# Depth-first forests: acyclicity and strongly connected components

This file applies depth-first forests (`TauCeti.IsDFSForest`) to a quiver, with an arc from `a`
to `b` when there is an arrow `a ⟶ b`. The finishing times detect cycles, and each strongly
connected component is the set of descendants, inside the component, of its vertex discovered
first. The vertex discovered first finishes last in its component, and these largest finishing
times decrease strictly along the reachability order of the components.

## Main statements

* `TauCeti.IsDFSForest.isAcyclic_iff`: a quiver is acyclic exactly when the finishing times of a
  depth-first forest decrease strictly along every arrow.
* `TauCeti.IsDFSForest.exists_mk_eq_forall_isAncestor`: every strongly connected component has
  a vertex that is an ancestor of all its vertices.
* `TauCeti.IsDFSForest.existsUnique_parent_notMem`: every strongly connected component contains
  exactly one vertex with no parent in the component.
* `TauCeti.IsDFSForest.exists_forall_post_lt`: if the component of `u` is strictly below that of
  `v`, some vertex of the component of `u` finishes after every vertex of the component of `v`.

## References

* Jeff Erickson, *Algorithms*, first edition (2019), Chapter 6, "Depth-First Search": §6.2 and
  §6.3 for acyclicity, §6.6, Lemma 6.2 and the root of a component, and Lemma 6.3, the special
  case of `TauCeti.IsDFSForest.exists_forall_post_lt` for the vertex that finishes last.
-/

public section

namespace TauCeti.IsDFSForest

open _root_.Quiver

variable {V : Type*} [_root_.Quiver V] {pre post : V → ℕ} {parent : V → Option V} {u v : V}

/-- The component of an ancestor lies below the component of its descendant: the tree edges are
arrows. -/
theorem mk_le_mk_of_isAncestor
    (h : IsDFSForest (fun a b : V ↦ Nonempty (a ⟶ b)) pre post parent)
    (huv : IsAncestor parent u v) :
    StronglyConnectedComponent.mk u ≤ StronglyConnectedComponent.mk v := by
  induction huv using IsAncestor.tail_induction_on with
  | refl => exact le_rfl
  | tail _ hbc ih =>
    obtain ⟨e⟩ := h.rel_of_parent_eq_some _ _ hbc
    exact ih.trans (StronglyConnectedComponent.mk_le_mk.2 ⟨e.toPath⟩)

/-- A quiver is acyclic exactly when the finishing times of a depth-first forest decrease
strictly along every arrow. -/
theorem isAcyclic_iff (h : IsDFSForest (fun a b : V ↦ Nonempty (a ⟶ b)) pre post parent) :
    TauCeti.Quiver.IsAcyclic V ↔ ∀ u v : V, Nonempty (u ⟶ v) → post v < post u := by
  refine ⟨fun hV u v ⟨e⟩ ↦ ?_,
    fun hpost ↦ TauCeti.Quiver.isAcyclic_of_forall_hom_lt (f := post) fun a b e ↦ hpost a b ⟨e⟩⟩
  -- A back arc, a loop included, closes a cycle.
  have hvu : ¬IsAncestor parent v u := fun hvu ↦
    (StronglyConnectedComponent.mk_le_mk.1 (h.mk_le_mk_of_isAncestor hvu)).elim
      fun p ↦ (hV.isEmpty_hom_of_path p).false e
  rcases h.isAncestor_or_isAncestor_or_post_lt ⟨e⟩ with huv | huv | huv
  · refine lt_of_le_of_ne ((h.isAncestor_iff u v).1 huv).2 fun hp ↦ ?_
    obtain rfl := h.post_injective hp
    exact hvu .rfl
  · exact absurd huv hvu
  · exact huv.trans (h.pre_lt_post u)

/-- If `u` is discovered first in its strongly connected component, then every vertex `v` whose
component lies above that of `u` finishes no later than `u`. -/
theorem post_le_post_of_mk_le
    (h : IsDFSForest (fun a b : V ↦ Nonempty (a ⟶ b)) pre post parent)
    (hu : ∀ w, StronglyConnectedComponent.mk w = StronglyConnectedComponent.mk u → pre u ≤ pre w)
    (huv : StronglyConnectedComponent.mk u ≤ StronglyConnectedComponent.mk v) :
    post v ≤ post u := by
  obtain ⟨p⟩ := StronglyConnectedComponent.mk_le_mk.1 huv
  clear huv
  induction p with
  | nil => exact le_rfl
  | @cons b c p e ih =>
    have hcb : pre c < post b := h.pre_lt_post_of_rel b c ⟨e⟩
    rcases le_or_gt (pre u) (pre c) with huc | hcu
    · exact h.post_le_post_of_pre_mem_Ico ⟨huc, hcb.trans_le ih⟩
    rcases lt_or_ge (pre u) (post c) with huc | hcu'
    · -- Then `c` is an ancestor of `u`, so it lies in the component of `u`, against `hu`.
      have hcu'' : IsAncestor parent c u := (h.isAncestor_iff_pre_mem_Ico c u).2 ⟨hcu.le, huc⟩
      have hmk : StronglyConnectedComponent.mk c = StronglyConnectedComponent.mk u :=
        le_antisymm (h.mk_le_mk_of_isAncestor hcu'')
          (StronglyConnectedComponent.mk_le_mk.2 ⟨p.cons e⟩)
      exact absurd (hu c hmk) hcu.not_ge
    · exact hcu'.trans (h.pre_lt_post u).le

/-- If `u` is discovered first in its strongly connected component, then `u` is an ancestor of
every vertex of that component. -/
theorem isAncestor_of_mk_eq
    (h : IsDFSForest (fun a b : V ↦ Nonempty (a ⟶ b)) pre post parent)
    (hu : ∀ w, StronglyConnectedComponent.mk w = StronglyConnectedComponent.mk u → pre u ≤ pre w)
    (hv : StronglyConnectedComponent.mk v = StronglyConnectedComponent.mk u) :
    IsAncestor parent u v :=
  (h.isAncestor_iff u v).2 ⟨hu v hv, h.post_le_post_of_mk_le hu hv.ge⟩

/-- Every strongly connected component contains a vertex that is an ancestor of all its vertices:
the vertex of the component discovered first. -/
theorem exists_mk_eq_forall_isAncestor
    (h : IsDFSForest (fun a b : V ↦ Nonempty (a ⟶ b)) pre post parent)
    (C : StronglyConnectedComponent V) :
    ∃ v, StronglyConnectedComponent.mk v = C ∧
      ∀ w, StronglyConnectedComponent.mk w = C → IsAncestor parent v w := by
  obtain ⟨x, hx, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun w ↦ StronglyConnectedComponent.mk w = C) pre (StronglyConnectedComponent.mk_surjective C)
  have hxC : ∀ w, StronglyConnectedComponent.mk w = StronglyConnectedComponent.mk x →
      pre x ≤ pre w := fun w hw ↦ (le_total (pre x) (pre w)).elim id (hmin (hw.trans hx))
  exact ⟨x, hx, fun w hw ↦ h.isAncestor_of_mk_eq hxC (hw.trans hx.symm)⟩

/-- Every strongly connected component contains exactly one vertex with no parent in the
component: either the vertex is a root or its parent lies in another component (Erickson,
Lemma 6.2). -/
theorem existsUnique_parent_notMem
    (h : IsDFSForest (fun a b : V ↦ Nonempty (a ⟶ b)) pre post parent)
    (C : StronglyConnectedComponent V) :
    ∃! v, StronglyConnectedComponent.mk v = C ∧
      ∀ u, parent v = some u → StronglyConnectedComponent.mk u ≠ C := by
  obtain ⟨x, hx, hxC⟩ := h.exists_mk_eq_forall_isAncestor C
  refine ⟨x, ⟨hx, fun p hp hpC ↦ ?_⟩, fun w ⟨hw, hwp⟩ ↦ ?_⟩
  · have hpx : p = x := h.isAncestor_antisymm (isAncestor_of_parent_eq_some hp) (hxC p hpC)
    exact (h.pre_lt_pre_of_parent_eq_some hp).ne (congrArg pre hpx)
  obtain rfl | ⟨p, hp, hxp⟩ := isAncestor_iff_eq_or_exists.1 (hxC w hw)
  · rfl
  -- The parent `p` of `w` lies between `x` and `w`, hence in `C`.
  refine absurd (le_antisymm ?_ ?_) (hwp p hp)
  · exact (h.mk_le_mk_of_isAncestor (isAncestor_of_parent_eq_some hp)).trans_eq hw
  · exact hx.symm.trans_le (h.mk_le_mk_of_isAncestor hxp)

/-- If the strongly connected component of `u` lies strictly below that of `v`, then some vertex
of the component of `u` finishes after every vertex of the component of `v`. -/
theorem exists_forall_post_lt
    (h : IsDFSForest (fun a b : V ↦ Nonempty (a ⟶ b)) pre post parent)
    (huv : StronglyConnectedComponent.mk u < StronglyConnectedComponent.mk v) :
    ∃ x, StronglyConnectedComponent.mk x = StronglyConnectedComponent.mk u ∧
      ∀ y, StronglyConnectedComponent.mk y = StronglyConnectedComponent.mk v →
        post y < post x := by
  obtain ⟨x, hx, hxu⟩ := h.exists_mk_eq_forall_isAncestor (StronglyConnectedComponent.mk u)
  have hxmin : ∀ w, StronglyConnectedComponent.mk w = StronglyConnectedComponent.mk x →
      pre x ≤ pre w := fun w hw ↦ ((h.isAncestor_iff x w).1 (hxu w (hw.trans hx))).1
  refine ⟨x, hx, fun y hy ↦ lt_of_le_of_ne ?_ fun hyx ↦ ?_⟩
  · exact h.post_le_post_of_mk_le hxmin (hx.trans_le (huv.le.trans_eq hy.symm))
  · obtain rfl := h.post_injective hyx
    exact huv.ne (hx.symm.trans hy)

end TauCeti.IsDFSForest
