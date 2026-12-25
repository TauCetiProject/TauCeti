/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.DepthFirstForest.Basic
public import TauCeti.Combinatorics.Quiver.StronglyConnectedComponent
import TauCeti.Combinatorics.Quiver.Reachable

/-!
# Depth-first forests and strongly connected components

This file applies depth-first forests (`TauCeti.IsDFSForest`) to a quiver, with an arc from `a`
to `b` when there is an arrow `a ⟶ b`. Each strongly connected component is the set of
descendants, inside the component, of its vertex discovered first. The vertex discovered first
finishes last in its component, and these largest finishing times decrease strictly along the
reachability order of the components.

A second search with all arrows reversed, starting each tree at a remaining vertex that
finished last in the first search, recovers every component. Within a single search the
low-link values identify the first vertex of each sink component.

## Main statements

* `TauCeti.IsDFSForest.exists_mk_eq_forall_isAncestor`: every strongly connected component has
  a vertex that is an ancestor of all its vertices.
* `TauCeti.IsDFSForest.existsUnique_mk_eq_forall_parent_mk_ne`: every strongly connected
  component contains exactly one vertex with no parent in the component.
* `TauCeti.IsDFSForest.forall_parent_mk_ne_iff_forall_pre_le`: a vertex has no parent in its
  component exactly when it is discovered first in its component.
* `TauCeti.IsDFSForest.exists_forall_post_lt`: if the component of `u` is strictly below that of
  `v`, some vertex of the component of `u` finishes after every vertex of the component of `v`.
* `TauCeti.IsDFSForest.isAncestor_iff_mk_eq_of_rootsByKey` is the Kosaraju–Sharir theorem.
  A search of the reversed quiver with roots chosen by decreasing finishing time
  has the strongly connected components as its trees.
* `TauCeti.IsDFSForest.isMax_and_le_iff_lowLink` is Tarjan's criterion. The first vertex of
  a sink component is characterized by equality of low-link and discovery times there
  and a low-link value below the discovery time at every proper descendant.

## Proofs

Erickson runs the first search on the reversed graph. Here the second search runs on
the reversed graph so that we can apply the finishing-time comparison above directly
to the original component order. When a root is chosen, earlier vertices have finished
and cannot reach any remaining vertex in the second search. Thus the entire component
of a remaining vertex is still available, with no need to construct a graph of components.

For Tarjan's criterion, equality at a vertex makes its subtree closed under reachability.
This lets us rule out equality at proper descendants without finding a first arc leaving
their subtrees. For the converse, choose the earliest vertex among all components strictly above
the given one, if any exist. An arc witnessing strict inequality there would contradict
this choice.

## References

* Jeff Erickson, *Algorithms*, first edition (2019), Chapter 6, "Depth-First Search": §6.6,
  Lemma 6.2 and the root of a component, and Lemma 6.3 (p. 240): the vertex that finishes last
  overall lies in a source component, a component with no other component below it. This is a
  consequence of `TauCeti.IsDFSForest.exists_forall_post_lt`.
* Jeff Erickson, *Algorithms*, first edition (2019), §6.6, Kosaraju and Sharir's algorithm
  (p. 240) and Tarjan's algorithm (Lemma 6.4, p. 242).
* M. Sharir, *A strong-connectivity algorithm and its applications in data flow analysis*
  (1981). Erickson also credits S. R. Kosaraju with an unpublished algorithm.
* R. Tarjan, *Depth-First Search and Linear Graph Algorithms* (1972).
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

open StronglyConnectedComponent (mk_le_mk)

/-- **Kosaraju–Sharir theorem.** Run a second depth-first search with the arrows reversed,
choosing each root to finish last in the first search among the remaining vertices.
The descendants of each second-search root are precisely the vertices in its component. -/
theorem isAncestor_iff_mk_eq_of_rootsByKey
    {pre' post' : V → ℕ} {parent' : V → Option V}
    (h : IsDFSForest (fun a b : V ↦ Nonempty (a ⟶ b)) pre post parent)
    (h' : IsDFSForest (fun a b : V ↦ Nonempty (b ⟶ a)) pre' post' parent')
    (hroot : RootsByKey post pre' parent') {x : V} (hx : parent' x = none) (v : V) :
    IsAncestor parent' x v ↔ StronglyConnectedComponent.mk v = StronglyConnectedComponent.mk x := by
  -- Reachable means Nonempty (Path _ _). Swapping the arc relation reverses this order.
  have hrev (a b : V) := (Relation.reflTransGen_swap (a := a) (b := b)
    (r := fun i j : V ↦ Nonempty (i ⟶ j))).trans (mk_le_mk.trans reachable_iff_reflTransGen).symm
  rw [h'.isAncestor_iff_pre_le_and_reflTransGen_of_parent_eq_none hx, hrev]
  constructor
  · rintro ⟨hv, hvx⟩
    by_contra hne
    obtain ⟨y, hy, hpost⟩ := h.exists_forall_post_lt (lt_of_le_of_ne hvx hne)
    have hxy := h'.pre_le_of_parent_eq_none_of_reflTransGen hx hv ((hrev y v).2 hy.ge)
    exact (hpost x rfl).not_ge (rootsByKey_iff.1 hroot x hx y hxy)
  · intro hv
    exact ⟨h'.pre_le_of_parent_eq_none_of_reflTransGen hx le_rfl ((hrev v x).2 hv.ge), hv.le⟩

/-- **Tarjan's low-link criterion** (Erickson, Lemma 6.4). A vertex is the first discovered
in a sink component exactly when its low-link value equals its discovery time and every
proper descendant has low-link value strictly below its own discovery time. -/
theorem isMax_and_le_iff_lowLink
    (h : IsDFSForest (fun a b : V ↦ Nonempty (a ⟶ b)) pre post parent) (v : V) :
    (IsMax (StronglyConnectedComponent.mk v) ∧
      ∀ w, StronglyConnectedComponent.mk w = StronglyConnectedComponent.mk v → pre v ≤ pre w) ↔
      (lowLink (fun a b : V ↦ Nonempty (a ⟶ b)) pre parent v = pre v ∧
        ∀ w, IsAncestor parent v w → w ≠ v →
          lowLink (fun a b : V ↦ Nonempty (a ⟶ b)) pre parent w < pre w) := by
  -- Express subtree closure in the component order, both at v and at its descendants.
  -- Reachable is path nonemptiness, the right side of mk_le_mk.
  have hclosed := h.lowLink_eq_pre_iff_forall_isAncestor
  simp only [← mk_le_mk.trans reachable_iff_reflTransGen] at hclosed
  rw [hclosed]
  constructor
  · rintro ⟨hmax, hfirst⟩
    refine ⟨fun w hw ↦ h.isAncestor_of_mk_eq hfirst (hmax.eq_of_le hw).symm, ?_⟩
    intro w hw hne
    refine lt_of_le_of_ne lowLink_le_pre fun heq ↦ ?_
    have hwv := hmax (hw.mk_le_mk h.rel_of_parent_eq_some)
    exact hne (h.isAncestor_antisymm ((hclosed w).1 heq v hwv) hw)
  · rintro ⟨hall, hlow⟩
    refine ⟨?_, fun w hw ↦ ((h.isAncestor_iff v w).1 (hall w hw.ge)).1⟩
    rw [isMax_iff_forall_not_lt, StronglyConnectedComponent.mk_surjective.forall]
    intro u hu
    -- Take the earliest vertex strictly above the component of `v`.
    obtain ⟨w, hw⟩ := exists_minimalFor_of_wellFoundedLT
      (fun w ↦ StronglyConnectedComponent.mk v < StronglyConnectedComponent.mk w) pre ⟨u, hu⟩
    have hne : w ≠ v := ne_of_apply_ne StronglyConnectedComponent.mk hw.prop.ne'
    obtain hlt | ⟨y, x, hy, ⟨e⟩, hx⟩ := lowLink_lt_iff.1 (hlow w (hall w hw.prop.le) hne)
    · exact hlt.false
    have hwx := (hy.mk_le_mk h.rel_of_parent_eq_some).trans (mk_le_mk.2 e.reachable)
    exact hx.not_ge (hw.le (hw.prop.trans_le hwx))

end IsDFSForest

end TauCeti
