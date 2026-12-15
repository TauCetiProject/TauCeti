/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Logic.Relation
public import Mathlib.Order.Interval.Set.Defs

/-!
# Depth-first forests: parentheses and white paths

Depth-first search of a relation `r : V → V → Prop` (an arc from `u` to `v` when `r u v`) gives
each vertex a discovery time `pre v` and a finishing time `post v` on one clock, and a parent map
`parent : V → Option V` whose tree edges are arcs. This file describes such a search by its
output rather than by a procedure: `TauCeti.IsDFSForest r pre post parent` is a list of six
axioms on the times and the parent map, and the theorems below hold for every forest satisfying
them, on an arbitrary vertex type.

The axioms say that the times are distinct, that every vertex is discovered before it finishes,
that an interval starting inside another ends inside it, that the parent of a vertex is the
innermost interval strictly containing its own, that tree edges are arcs, and that every
out-neighbour of a vertex is discovered before that vertex finishes.

## Main definitions

* `TauCeti.IsAncestor parent u v`: `u` is a (reflexive) ancestor of `v` in the forest of the
  parent map.
* `TauCeti.IsDFSForest r pre post parent`: the times and parent map form a depth-first forest of
  `r`.

## Main results

* `TauCeti.IsDFSForest.isAncestor_iff`: the parenthesis theorem; `u` is an ancestor of `v`
  exactly when the time interval of `v` lies inside that of `u`.
* `TauCeti.IsDFSForest.isAncestor_iff_pre_mem_Ico`: `u` is an ancestor of `v` exactly when `v` is
  discovered while `u` is open.
* `TauCeti.IsDFSForest.isAncestor_iff_reflTransGen`: the white-path theorem; `u` is an ancestor
  of `v` exactly when a path of arcs leads from `u` to `v` through vertices discovered no earlier
  than `u`.
* `TauCeti.IsDFSForest.isAncestor_or_isAncestor_or_post_lt`: every arc is a tree or forward arc,
  a back arc, or a cross arc to a vertex that finished before its tail was discovered.

## References

* Jeff Erickson, *Algorithms* (2019), Chapter 6, "Depth-First Search": the search of Figure 6.3,
  the classification of edges in §6.1 and Figure 6.5, and Lemma 6.1.
-/

public section

namespace TauCeti

variable {V : Type*}

/-- `u` is an ancestor of `v` in the forest given by the parent map `parent`: the reflexive
transitive closure of the relation "`b` has parent `a`". Every vertex is its own ancestor. -/
def IsAncestor (parent : V → Option V) : V → V → Prop :=
  Relation.ReflTransGen fun a b ↦ parent b = some a

section IsAncestor

variable {parent : V → Option V} {u v w : V}

/-- Unfold `TauCeti.IsAncestor` to the reflexive transitive closure of the parent relation. -/
theorem isAncestor_def :
    IsAncestor parent u v ↔ Relation.ReflTransGen (fun a b ↦ parent b = some a) u v :=
  Iff.rfl

/-- Every vertex is its own ancestor. -/
@[refl, simp]
protected theorem IsAncestor.refl (parent : V → Option V) (v : V) : IsAncestor parent v v :=
  Relation.ReflTransGen.refl

/-- Every vertex is its own ancestor. -/
protected theorem IsAncestor.rfl : IsAncestor parent v v :=
  IsAncestor.refl parent v

/-- Being an ancestor is transitive. -/
theorem IsAncestor.trans (huv : IsAncestor parent u v) (hvw : IsAncestor parent v w) :
    IsAncestor parent u w :=
  Relation.ReflTransGen.trans huv hvw

/-- An ancestor of the parent of `w` is an ancestor of `w`. -/
theorem IsAncestor.tail (huv : IsAncestor parent u v) (hw : parent w = some v) :
    IsAncestor parent u w :=
  Relation.ReflTransGen.tail huv hw

/-- The parent of `v` is an ancestor of every descendant of `v`. -/
theorem IsAncestor.head (hv : parent v = some u) (hvw : IsAncestor parent v w) :
    IsAncestor parent u w :=
  Relation.ReflTransGen.head hv hvw

/-- The parent of a vertex is its ancestor. -/
theorem isAncestor_of_parent_eq_some (h : parent v = some u) : IsAncestor parent u v :=
  Relation.ReflTransGen.single h

/-- `u` is an ancestor of `v` exactly when `u = v` or `u` is an ancestor of the parent of `v`. -/
theorem isAncestor_iff_eq_or_exists :
    IsAncestor parent u v ↔ u = v ∨ ∃ p, parent v = some p ∧ IsAncestor parent u p := by
  rw [isAncestor_def, Relation.ReflTransGen.cases_tail_iff, eq_comm]
  simp only [isAncestor_def, and_comm]

/-- Induction on the ancestors relation, adding one parent edge at the bottom at each step: to
prove a property of every descendant of `u`, prove it for `u` and pass it from the parent of a
vertex to the vertex. -/
@[elab_as_elim]
theorem IsAncestor.tail_induction_on {motive : ∀ v, IsAncestor parent u v → Prop}
    (huv : IsAncestor parent u v) (refl : motive u .rfl)
    (tail : ∀ {b c} (hub : IsAncestor parent u b) (hc : parent c = some b),
      motive b hub → motive c (hub.tail hc)) :
    motive v huv :=
  Relation.ReflTransGen.rec refl (fun hub hc ih ↦ tail hub hc ih) huv

/-- If every parent edge is a quiver arrow, then a path runs from each ancestor to each of its
descendants. -/
theorem IsAncestor.nonempty_path [Quiver V]
    (hparent : ∀ a b, parent b = some a → Nonempty (a ⟶ b)) (huv : IsAncestor parent u v) :
    Nonempty (Quiver.Path u v) :=
  Relation.reflTransGen_le_of_le (r := Quiver.Reachable)
    (fun a b hab ↦ (hparent a b hab).elim Quiver.Hom.reachable) u v huv

end IsAncestor

/-- A depth-first forest of the relation `r` (`r u v`: an arc from `u` to `v`), with discovery
times `pre`, finishing times `post` and parent map `parent` (`parent v = none` for a root). -/
structure IsDFSForest (r : V → V → Prop) (pre post : V → ℕ) (parent : V → Option V) :
    Prop where
  /-- The discovery and finishing times are pairwise distinct: they are read on one clock. -/
  injective : Function.Injective (Sum.elim pre post)
  /-- Every vertex is discovered before it finishes. -/
  pre_lt_post : ∀ v, pre v < post v
  /-- An interval that starts inside another ends inside it. -/
  post_lt_post : ∀ u v, pre u < pre v → pre v < post u → post v < post u
  /-- The parent is the innermost interval strictly containing the vertex's interval. -/
  parent_eq_some_iff : ∀ u v, parent v = some u ↔
    (pre u < pre v ∧ post v < post u ∧
      ∀ w, pre w < pre v → post v < post w → pre w ≤ pre u)
  /-- Tree edges are arcs. -/
  rel_of_parent_eq_some : ∀ u v, parent v = some u → r u v
  /-- Every out-neighbour of `u` is discovered before `u` finishes. -/
  pre_lt_post_of_rel : ∀ u v, r u v → pre v < post u

namespace IsDFSForest

variable {r : V → V → Prop} {pre post : V → ℕ} {parent : V → Option V} {u v : V}

/-- Distinct vertices have distinct discovery times. -/
theorem pre_injective (h : IsDFSForest r pre post parent) : Function.Injective pre :=
  fun u v huv ↦ Sum.inl_injective (@h.injective (.inl u) (.inl v) huv)

/-- Distinct vertices have distinct finishing times. -/
theorem post_injective (h : IsDFSForest r pre post parent) : Function.Injective post :=
  fun u v huv ↦ Sum.inr_injective (@h.injective (.inr u) (.inr v) huv)

/-- No discovery time is a finishing time. -/
theorem pre_ne_post (h : IsDFSForest r pre post parent) (u v : V) : pre u ≠ post v :=
  fun huv ↦ Sum.inl_ne_inr (@h.injective (.inl u) (.inr v) huv)

/-- A parent is discovered before its child. -/
theorem pre_lt_pre_of_parent_eq_some (h : IsDFSForest r pre post parent)
    (hv : parent v = some u) : pre u < pre v :=
  ((h.parent_eq_some_iff u v).1 hv).1

/-- A child finishes before its parent. -/
theorem post_lt_post_of_parent_eq_some (h : IsDFSForest r pre post parent)
    (hv : parent v = some u) : post v < post u :=
  ((h.parent_eq_some_iff u v).1 hv).2.1

/-- Intervals are nested or disjoint: a vertex discovered while `u` is open finishes no later
than `u`. -/
theorem post_le_post_of_pre_mem_Ico (h : IsDFSForest r pre post parent)
    (hv : pre v ∈ Set.Ico (pre u) (post u)) : post v ≤ post u := by
  rcases eq_or_ne u v with rfl | huv
  · exact le_rfl
  · exact (h.post_lt_post u v (lt_of_le_of_ne hv.1 (h.pre_injective.ne huv)) hv.2).le

/-- A vertex whose interval lies strictly inside that of `u` has a parent, discovered no earlier
than `u`: the vertex with the innermost interval strictly containing its own. -/
theorem exists_parent_eq_some_of_lt (h : IsDFSForest r pre post parent)
    (hpre : pre u < pre v) (hpost : post v < post u) :
    ∃ p, parent v = some p ∧ pre u ≤ pre p := by
  -- The discovery times of the intervals strictly containing that of `v`; they lie below
  -- `pre v`, and the largest one belongs to the parent.
  set S : Set ℕ := {n | ∃ w, pre w = n ∧ pre w < pre v ∧ post v < post w}
  have hbdd : BddAbove S := ⟨pre v, fun n ⟨w, hw, hwv, _⟩ ↦ hw ▸ hwv.le⟩
  have hne : S.Nonempty := ⟨pre u, u, rfl, hpre, hpost⟩
  obtain ⟨p, hp, hpv, hvp⟩ := Nat.sSup_mem hne hbdd
  refine ⟨p, (h.parent_eq_some_iff p v).2 ⟨hpv, hvp, fun w hwv hvw ↦ ?_⟩, ?_⟩
  · exact hp ▸ le_csSup hbdd ⟨w, rfl, hwv, hvw⟩
  · exact hp ▸ le_csSup hbdd ⟨u, rfl, hpre, hpost⟩

/-- A vertex is a root exactly when every vertex discovered before it also finishes before it,
that is, when no interval strictly contains its own. -/
theorem parent_eq_none_iff (h : IsDFSForest r pre post parent) :
    parent v = none ↔ ∀ w, pre w < pre v → post w < post v := by
  refine ⟨fun hv w hwv ↦ ?_, fun hv ↦ Option.eq_none_iff_forall_ne_some.2 fun p hp ↦ ?_⟩
  · refine lt_of_le_of_ne (not_lt.1 fun hvw ↦ ?_) (h.post_injective.ne ?_)
    · obtain ⟨p, hp, -⟩ := h.exists_parent_eq_some_of_lt hwv hvw
      exact Option.some_ne_none p (hp.symm.trans hv)
    · rintro rfl
      exact hwv.false
  · exact (hv p (h.pre_lt_pre_of_parent_eq_some hp)).not_gt
      (h.post_lt_post_of_parent_eq_some hp)

/-- **Parenthesis theorem.** In a depth-first forest, `u` is an ancestor of `v` exactly when the
time interval of `v` lies inside that of `u`. -/
theorem isAncestor_iff (h : IsDFSForest r pre post parent) (u v : V) :
    IsAncestor parent u v ↔ pre u ≤ pre v ∧ post v ≤ post u := by
  refine ⟨fun huv ↦ ?_, ?_⟩
  · induction huv using IsAncestor.tail_induction_on with
    | refl => exact ⟨le_rfl, le_rfl⟩
    | tail _ hbc ih =>
      exact ⟨ih.1.trans (h.pre_lt_pre_of_parent_eq_some hbc).le,
        (h.post_lt_post_of_parent_eq_some hbc).le.trans ih.2⟩
  -- Strong induction on `pre v`: the parent of `v` is a descendant of `u` discovered earlier.
  rintro ⟨hpre, hpost⟩
  obtain ⟨n, hn⟩ : ∃ n, pre v = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    rcases eq_or_ne u v with rfl | huv
    · exact .rfl
    have hlt : pre u < pre v := lt_of_le_of_ne hpre (h.pre_injective.ne huv)
    have hlt' : post v < post u := lt_of_le_of_ne hpost (h.post_injective.ne huv.symm)
    obtain ⟨p, hp, hup⟩ := h.exists_parent_eq_some_of_lt hlt hlt'
    have hpv := h.pre_lt_pre_of_parent_eq_some hp
    have hpu : post p ≤ post u :=
      h.post_le_post_of_pre_mem_Ico ⟨hup, hpv.trans ((h.pre_lt_post v).trans hlt')⟩
    exact (ih _ (hn ▸ hpv) p hup hpu rfl).tail hp

/-- In a depth-first forest, `u` is an ancestor of `v` exactly when `v` is discovered while `u`
is open: after `u` is discovered and before it finishes. -/
theorem isAncestor_iff_pre_mem_Ico (h : IsDFSForest r pre post parent) (u v : V) :
    IsAncestor parent u v ↔ pre v ∈ Set.Ico (pre u) (post u) := by
  rw [h.isAncestor_iff]
  exact ⟨fun huv ↦ ⟨huv.1, (h.pre_lt_post v).trans_le huv.2⟩,
    fun hv ↦ ⟨hv.1, h.post_le_post_of_pre_mem_Ico hv⟩⟩

/-- Two vertices that are ancestors of each other are equal. -/
theorem isAncestor_antisymm (h : IsDFSForest r pre post parent)
    (huv : IsAncestor parent u v) (hvu : IsAncestor parent v u) : u = v :=
  h.pre_injective (le_antisymm ((h.isAncestor_iff u v).1 huv).1 ((h.isAncestor_iff v u).1 hvu).1)

/-- **White-path theorem.** In a depth-first forest, `u` is an ancestor of `v` exactly when a
path of arcs leads from `u` to `v` through vertices discovered no earlier than `u`, that is,
through vertices still undiscovered when `u` is discovered. -/
theorem isAncestor_iff_reflTransGen (h : IsDFSForest r pre post parent) (u v : V) :
    IsAncestor parent u v ↔ Relation.ReflTransGen (fun a b ↦ r a b ∧ pre u ≤ pre b) u v := by
  refine ⟨fun huv ↦ ?_, fun huv ↦ (h.isAncestor_iff u v).2 ?_⟩
  · induction huv using IsAncestor.tail_induction_on with
    | refl => rfl
    | @tail b c hb hbc ih =>
      exact ih.tail ⟨h.rel_of_parent_eq_some b c hbc, ((h.isAncestor_iff u c).1 (hb.tail hbc)).1⟩
  -- Along the path, every vertex is discovered while `u` is open, so it is nested in `u`.
  induction huv with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | @tail a b _ hab ih =>
    exact ⟨hab.2,
      h.post_le_post_of_pre_mem_Ico ⟨hab.2, (h.pre_lt_post_of_rel a b hab.1).trans_le ih.2⟩⟩

/-- **Classes of arcs.** In a depth-first forest, every arc `u → v` is a tree or forward arc
(`u` is an ancestor of `v`), a back arc (`v` is an ancestor of `u`; loops are back arcs) or a
cross arc (`v` finished before `u` was discovered). Cross arcs to vertices discovered later do
not occur. -/
theorem isAncestor_or_isAncestor_or_post_lt (h : IsDFSForest r pre post parent)
    (huv : r u v) : IsAncestor parent u v ∨ IsAncestor parent v u ∨ post v < pre u := by
  have hvu := h.pre_lt_post_of_rel u v huv
  rcases le_or_gt (pre u) (pre v) with hle | hlt
  · exact .inl ((h.isAncestor_iff_pre_mem_Ico u v).2 ⟨hle, hvu⟩)
  rcases lt_or_ge (pre u) (post v) with hlt' | hle'
  · exact .inr (.inl ((h.isAncestor_iff_pre_mem_Ico v u).2 ⟨hlt.le, hlt'⟩))
  · exact .inr (.inr (lt_of_le_of_ne hle' (h.pre_ne_post u v).symm))

end IsDFSForest

end TauCeti
