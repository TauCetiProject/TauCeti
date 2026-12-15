/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.DepthFirstForest.Basic
public import TauCeti.Combinatorics.Quiver.StronglyConnectedComponent

/-!
# Depth-first forests and strongly connected components

This file applies depth-first forests (`TauCeti.IsDFSForest`) to a quiver, with an arc from `a`
to `b` when there is an arrow `a ⟶ b`. Each strongly connected component is the set of
descendants, inside the component, of its vertex discovered first. The vertex discovered first
finishes last in its component, and these largest finishing times decrease strictly along the
reachability order of the components.

## Main statements

* `TauCeti.IsDFSForest.exists_mk_eq_forall_isAncestor`: every strongly connected component has
  a vertex that is an ancestor of all its vertices.
* `TauCeti.IsDFSForest.existsUnique_mk_eq_forall_parent_mk_ne`: every strongly connected
  component contains exactly one vertex with no parent in the component.
* `TauCeti.IsDFSForest.forall_parent_mk_ne_iff_forall_pre_le`: a vertex has no parent in its
  component exactly when it is discovered first in its component.
* `TauCeti.IsDFSForest.exists_forall_post_lt`: if the component of `u` is strictly below that of
  `v`, some vertex of the component of `u` finishes after every vertex of the component of `v`.

## References

* Jeff Erickson, *Algorithms*, first edition (2019), Chapter 6, "Depth-First Search": §6.6,
  Lemma 6.2 and the root of a component, and Lemma 6.3 (p. 240): the vertex that finishes last
  overall lies in a source component, a component with no other component below it. This is a
  consequence of `TauCeti.IsDFSForest.exists_forall_post_lt`.
-/

public section

namespace TauCeti

open _root_.Quiver

variable {V : Type*} [_root_.Quiver V] {pre post : V → ℕ} {parent : V → Option V} {u v : V}

/-- If every parent edge is an arrow, then the component of an ancestor lies below the component
of its descendant. -/
theorem IsAncestor.mk_le_mk (hparent : ∀ a b, parent b = some a → Nonempty (a ⟶ b))
    (huv : IsAncestor parent u v) :
    StronglyConnectedComponent.mk u ≤ StronglyConnectedComponent.mk v :=
  StronglyConnectedComponent.mk_le_mk.2 (huv.nonempty_path hparent)

namespace IsDFSForest

/-- Every strongly connected component contains a vertex discovered first in it. -/
private theorem exists_mk_eq_forall_pre_le (pre : V → ℕ) (C : StronglyConnectedComponent V) :
    ∃ x, StronglyConnectedComponent.mk x = C ∧
      ∀ w, StronglyConnectedComponent.mk w = StronglyConnectedComponent.mk x → pre x ≤ pre w := by
  obtain ⟨x, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun w ↦ StronglyConnectedComponent.mk w = C) pre (StronglyConnectedComponent.mk_surjective C)
  exact ⟨x, hmin.prop, fun w hw ↦ hmin.le (hw.trans hmin.prop)⟩

/-- If `u` is discovered first in its strongly connected component, then every vertex `v` whose
component lies above that of `u` finishes no later than `u`. -/
theorem post_le_post_of_mk_ge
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
        le_antisymm (hcu''.mk_le_mk h.rel_of_parent_eq_some)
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
  (h.isAncestor_iff u v).2 ⟨hu v hv, h.post_le_post_of_mk_ge hu hv.ge⟩

/-- Every strongly connected component contains a vertex that is an ancestor of all its vertices:
the vertex of the component discovered first. -/
theorem exists_mk_eq_forall_isAncestor
    (h : IsDFSForest (fun a b : V ↦ Nonempty (a ⟶ b)) pre post parent)
    (C : StronglyConnectedComponent V) :
    ∃ v, StronglyConnectedComponent.mk v = C ∧
      ∀ w, StronglyConnectedComponent.mk w = C → IsAncestor parent v w := by
  obtain ⟨x, hx, hxC⟩ := exists_mk_eq_forall_pre_le pre C
  exact ⟨x, hx, fun w hw ↦ h.isAncestor_of_mk_eq hxC (hw.trans hx.symm)⟩

/-- Every strongly connected component contains exactly one vertex with no parent in the
component: either the vertex is a root or its parent lies in another component (Erickson,
Lemma 6.2). -/
theorem existsUnique_mk_eq_forall_parent_mk_ne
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
  · exact ((isAncestor_of_parent_eq_some hp).mk_le_mk h.rel_of_parent_eq_some).trans_eq hw
  · exact hx.symm.trans_le (hxp.mk_le_mk h.rel_of_parent_eq_some)

/-- A vertex has no parent in its own strongly connected component exactly when it is discovered
first in that component. Then it is an ancestor of every vertex of the component, by
`TauCeti.IsDFSForest.isAncestor_of_mk_eq`. -/
theorem forall_parent_mk_ne_iff_forall_pre_le
    (h : IsDFSForest (fun a b : V ↦ Nonempty (a ⟶ b)) pre post parent) :
    (∀ u, parent v = some u → StronglyConnectedComponent.mk u ≠ StronglyConnectedComponent.mk v) ↔
      ∀ w, StronglyConnectedComponent.mk w = StronglyConnectedComponent.mk v → pre v ≤ pre w := by
  refine ⟨fun hv ↦ ?_, fun hv u hu huv ↦ (h.pre_lt_pre_of_parent_eq_some hu).not_ge (hv u huv)⟩
  obtain ⟨x, hx, hxC⟩ := exists_mk_eq_forall_pre_le pre (StronglyConnectedComponent.mk v)
  obtain rfl : v = x := (h.existsUnique_mk_eq_forall_parent_mk_ne _).unique ⟨rfl, hv⟩
    ⟨hx, fun u hu huv ↦ (h.pre_lt_pre_of_parent_eq_some hu).not_ge (hxC u (huv.trans hx.symm))⟩
  exact hxC

/-- If the strongly connected component of `u` lies strictly below that of `v`, then some vertex
of the component of `u` finishes after every vertex of the component of `v`. -/
theorem exists_forall_post_lt
    (h : IsDFSForest (fun a b : V ↦ Nonempty (a ⟶ b)) pre post parent)
    (huv : StronglyConnectedComponent.mk u < StronglyConnectedComponent.mk v) :
    ∃ x, StronglyConnectedComponent.mk x = StronglyConnectedComponent.mk u ∧
      ∀ y, StronglyConnectedComponent.mk y = StronglyConnectedComponent.mk v →
        post y < post x := by
  obtain ⟨x, hx, hxmin⟩ := exists_mk_eq_forall_pre_le pre (StronglyConnectedComponent.mk u)
  refine ⟨x, hx, fun y hy ↦ lt_of_le_of_ne ?_ fun hyx ↦ ?_⟩
  · exact h.post_le_post_of_mk_ge hxmin (hx.trans_le (huv.le.trans_eq hy.symm))
  · obtain rfl := h.post_injective hyx
    exact huv.ne (hx.symm.trans hy)

end IsDFSForest

end TauCeti
