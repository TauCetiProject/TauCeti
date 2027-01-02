/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.SimpleCycle
public import TauCeti.Combinatorics.Graph.Orientation.Indegree
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Orientations of a planar map without counterclockwise cycles

Let `H` be a graph without loops formed by some of the edges of a combinatorial map `M`. An
orientation of `H` is determined by the darts of `M` that follow it: of the two darts of an edge of
`H`, exactly one does.

Choose an outer face, the face of a dart `r`. A directed simple cycle is *counterclockwise* when the
outer face is not on its left side: for some dart of the cycle, no path of the dual map leads from
the face on the left of this dart to the outer face without crossing the cycle. If the vertices of
the cycle have finite degree, as on a finite map, then the choice of the dart does not matter. On a
finite planar map drawn in the plane with this outer face unbounded, the left side of a
counterclockwise cycle is its bounded side.

Reversing a directed simple cycle does not change the outdegrees. The main result is Felsner's
theorem: among the orientations of `H` with given outdegrees on a finite planar map, there is
exactly one without a counterclockwise cycle, as soon as there is one orientation with these
outdegrees.

* *Existence* holds on every connected map, planar or not, if `H` has finitely many edges and its
  darts start at vertices of finite degree. Reversing a counterclockwise cycle changes the
  orientation by the difference of a function on the faces, with value `1` on the left side of the
  cycle and `0` on the other faces. So an orientation for which such a height function is minimal
  has no counterclockwise cycle.
* *Uniqueness* needs planarity. If two distinct orientations have the same outdegrees, then the
  darts that follow only the first one contain a simple cycle, and the reversed cycle follows the
  second one. The outer face is not on both sides of this cycle, so the cycle is counterclockwise in
  one of the two directions.

## Main definitions

* `TauCeti.CombinatorialMap.FollowsOrientation`: the darts that follow an orientation.
* `TauCeti.CombinatorialMap.HasCounterclockwiseCycle`: an orientation has a counterclockwise
  directed simple cycle.

## Main statements

* `TauCeti.CombinatorialMap.outdegree_eq_ncard`: the outdegree of a vertex is the number of its
  darts that follow the orientation.
* `TauCeti.CombinatorialMap.IsSimpleCycle.outdegree_reverseOn`: reversing a directed simple cycle
  preserves the outdegrees.
* `TauCeti.CombinatorialMap.IsSimpleCycle.hasCounterclockwiseCycle_or`: on a finite planar map, if a
  nonempty simple cycle follows `o` and the reversed cycle follows `o'`, then `o` or `o'` has a
  counterclockwise cycle.
* `TauCeti.CombinatorialMap.IsConnected.exists_outdegree_eq_and_not_hasCounterclockwiseCycle`:
  existence, on a connected map.
* `TauCeti.CombinatorialMap.IsPlanar.eq_of_outdegree_eq_of_not_hasCounterclockwiseCycle`:
  uniqueness, on a finite planar map.
* `TauCeti.CombinatorialMap.IsPlanar.existsUnique_outdegree_eq_and_not_hasCounterclockwiseCycle`:
  **Felsner's theorem.**

## References

* S. Felsner, *Lattice structures from planar graphs*, Electron. J. Combin. 11 (2004), R15,
  §§2.1–2.2, Lemmas 1 and 10 (the cycle flips of the orientations with prescribed outdegrees of a
  plane graph, and the orientation without counterclockwise cycles).
-/

open Function Set
open scoped Graph

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} {M : CombinatorialMap D} {H : Graph M.Vertex M.Edge}

/-! ### Darts that follow an orientation -/

variable (M) in
/-- The dart `d` *follows* the orientation `o` of a graph `H` on the vertices and edges of `M`: its
edge belongs to `H`, and is oriented from the vertex of `d` to that of `α d`. If `H` is a subgraph
of the multigraph of `M`, then both darts of a loop of `H` follow every orientation. -/
def FollowsOrientation (o : H.Orientation) (d : D) : Prop :=
  ∃ e : E(H), e.val = M.edgeOf d ∧ (o.tail e).val = M.vertexOf d ∧
    (o.head e).val = M.vertexOf (M.α d)

/-- A dart follows an orientation iff its edge is an oriented edge, whose tail and head are the
vertices of the dart and of the opposite dart. -/
theorem followsOrientation_iff_exists {o : H.Orientation} {d : D} :
    M.FollowsOrientation o d ↔ ∃ e : E(H), e.val = M.edgeOf d ∧
      (o.tail e).val = M.vertexOf d ∧ (o.head e).val = M.vertexOf (M.α d) := Iff.rfl

/-- A dart of an oriented edge follows the orientation iff the tail and the head of the edge are the
vertices of the dart and of the opposite dart. -/
theorem followsOrientation_iff_tail_eq_and_head_eq {o : H.Orientation} {d : D}
    (hd : M.edgeOf d ∈ E(H)) :
    M.FollowsOrientation o d ↔ (o.tail ⟨M.edgeOf d, hd⟩).val = M.vertexOf d ∧
      (o.head ⟨M.edgeOf d, hd⟩).val = M.vertexOf (M.α d) := by
  refine ⟨fun ⟨e, he, h⟩ ↦ ?_, fun h ↦ ⟨⟨_, hd⟩, rfl, h⟩⟩
  obtain rfl : e = ⟨_, hd⟩ := Subtype.ext he
  exact h

/-- The edge of a dart that follows an orientation is one of the oriented edges. -/
theorem FollowsOrientation.edgeOf_mem {o : H.Orientation} {d : D}
    (h : M.FollowsOrientation o d) : M.edgeOf d ∈ E(H) := by
  obtain ⟨e, he, -⟩ := h
  exact he ▸ e.property

/-- A dart of an oriented edge follows the orientation iff the tail of the edge is the vertex of the
dart. -/
theorem followsOrientation_iff_tail_eq (hH : H ≤ M.multigraph) {o : H.Orientation} {d : D}
    (hd : M.edgeOf d ∈ E(H)) :
    M.FollowsOrientation o d ↔ (o.tail ⟨M.edgeOf d, hd⟩).val = M.vertexOf d := by
  rw [followsOrientation_iff_tail_eq_and_head_eq hd, and_iff_left_iff_imp]
  intro h
  have hlink := (o.isLink ⟨_, hd⟩).mono hH
  rw [h] at hlink
  exact hlink.right_unique (M.isLink_edgeOf d)

/-- A dart follows the reversed orientation iff the opposite dart follows the orientation. -/
@[simp]
theorem followsOrientation_reverse_iff {o : H.Orientation} {d : D} :
    M.FollowsOrientation o.reverse d ↔ M.FollowsOrientation o (M.α d) := by
  simp only [followsOrientation_iff_exists, edgeOf_α, α_α, Graph.Orientation.reverse_tail,
    Graph.Orientation.reverse_head]
  exact exists_congr fun e ↦ and_congr_right' and_comm

/-- One of the two darts of an oriented edge follows the orientation. -/
theorem followsOrientation_or_followsOrientation_α (hH : H ≤ M.multigraph) (o : H.Orientation)
    {d : D} (hd : M.edgeOf d ∈ E(H)) :
    M.FollowsOrientation o d ∨ M.FollowsOrientation o (M.α d) := by
  have h := ((o.isLink ⟨_, hd⟩).mono hH).eq_and_eq_or_eq_and_eq (M.isLink_edgeOf d)
  refine h.imp (fun h ↦ ⟨⟨_, hd⟩, rfl, h⟩) fun h ↦ ⟨⟨_, hd⟩, (M.edgeOf_α d).symm, ?_⟩
  rwa [α_α]

/-- Both darts of a loop of a subgraph of the multigraph of `M` follow every orientation. -/
theorem followsOrientation_of_vertexOf_α_eq (hH : H ≤ M.multigraph) (o : H.Orientation) {d : D}
    (hd : M.edgeOf d ∈ E(H)) (h : M.vertexOf (M.α d) = M.vertexOf d) :
    M.FollowsOrientation o d := by
  rw [followsOrientation_iff_tail_eq hH hd]
  have hlink := ((o.isLink ⟨_, hd⟩).mono hH).eq_and_eq_or_eq_and_eq (M.isLink_edgeOf d)
  rcases hlink with h' | h'
  exacts [h'.1, h'.1.trans h]

/-- If there are no loops, a dart and its opposite do not both follow an orientation. -/
theorem FollowsOrientation.not_α [H.Loopless] {o : H.Orientation} {d : D}
    (h : M.FollowsOrientation o d) : ¬ M.FollowsOrientation o (M.α d) := by
  have hd : M.edgeOf d ∈ E(H) := h.edgeOf_mem
  rw [← followsOrientation_reverse_iff, followsOrientation_iff_tail_eq_and_head_eq hd]
  rw [followsOrientation_iff_tail_eq_and_head_eq hd] at h
  rw [Graph.Orientation.reverse_tail]
  exact fun h' ↦ (o.isLink _).ne (h.1.trans h'.1.symm)

/-- If there are no loops, exactly one of the two darts of an oriented edge follows the
orientation. -/
theorem followsOrientation_α_iff [H.Loopless] (hH : H ≤ M.multigraph) {o : H.Orientation} {d : D}
    (hd : M.edgeOf d ∈ E(H)) :
    M.FollowsOrientation o (M.α d) ↔ ¬ M.FollowsOrientation o d :=
  ⟨fun h h' ↦ h'.not_α h, (followsOrientation_or_followsOrientation_α hH o hd).resolve_left⟩

/-- An orientation is determined by the darts that follow it. It is enough that the darts that
follow `o` also follow `o'`. -/
theorem eq_of_forall_followsOrientation (hH : H ≤ M.multigraph) {o o' : H.Orientation}
    (h : ∀ d, M.FollowsOrientation o d → M.FollowsOrientation o' d) : o = o' := by
  refine Graph.Orientation.ext fun ⟨e, he⟩ ↦ ?_
  obtain ⟨d, rfl⟩ := M.edgeOf_surjective e
  wlog hd : M.FollowsOrientation o d generalizing d
  · simpa only [edgeOf_α] using this (M.α d) (by rwa [edgeOf_α])
      ((followsOrientation_or_followsOrientation_α hH o he).resolve_left hd)
  exact Subtype.ext (((followsOrientation_iff_tail_eq hH he).1 hd).trans
    ((followsOrientation_iff_tail_eq hH he).1 (h d hd)).symm)

/-- When some of the oriented edges are reversed, a dart of a reversed edge follows the new
orientation iff the opposite dart follows the old one, and nothing changes on the other edges. -/
theorem followsOrientation_reverseOn_iff {o : H.Orientation} (p : E(H) → Prop) [DecidablePred p]
    {d : D} (hd : M.edgeOf d ∈ E(H)) :
    M.FollowsOrientation (o.reverseOn p) d ↔
      if p ⟨M.edgeOf d, hd⟩ then M.FollowsOrientation o (M.α d) else M.FollowsOrientation o d := by
  rw [← followsOrientation_reverse_iff]
  simp only [followsOrientation_iff_tail_eq_and_head_eq hd, Graph.Orientation.reverseOn_tail,
    Graph.Orientation.reverseOn_head, Graph.Orientation.reverse_tail,
    Graph.Orientation.reverse_head]
  split_ifs <;> rfl

/-- If there are no loops, the outdegree of a vertex is the number of its darts that follow the
orientation. -/
theorem outdegree_eq_ncard [H.Loopless] [Fintype E(H)] (hH : H ≤ M.multigraph) (o : H.Orientation)
    (v : V(H)) :
    o.outdegree v = {d | M.vertexOf d = v ∧ M.FollowsOrientation o d}.ncard := by
  classical
  rw [Graph.Orientation.outdegree_def, ← ncard_coe_finset]
  symm
  refine ncard_congr (fun d hd ↦ ⟨M.edgeOf d, hd.2.edgeOf_mem⟩) (fun d hd ↦ ?_)
    (fun d d' hd hd' h ↦ ?_) fun e he ↦ ?_
  · simpa [Subtype.ext_iff, hd.1] using
      (followsOrientation_iff_tail_eq hH hd.2.edgeOf_mem).1 hd.2
  · rcases M.edgeOf_eq_edgeOf_iff.1 (Subtype.ext_iff.1 h) with rfl | rfl
    · rfl
    · exact absurd hd'.2 hd.2.not_α
  · obtain ⟨e, he'⟩ := e
    obtain ⟨d, rfl⟩ := M.edgeOf_surjective e
    have hv : (o.tail ⟨_, he'⟩).val = v := by simpa [Subtype.ext_iff] using he
    rcases followsOrientation_or_followsOrientation_α hH o he' with hd | hd
    · exact ⟨d, ⟨by rw [← hv, (followsOrientation_iff_tail_eq hH he').1 hd], hd⟩, rfl⟩
    · refine ⟨M.α d, ⟨?_, hd⟩, Subtype.ext (M.edgeOf_α d)⟩
      have := (followsOrientation_iff_tail_eq hH hd.edgeOf_mem).1 hd
      simp only [edgeOf_α] at this
      rw [← hv, this]

/-! ### Counterclockwise cycles -/

variable (M) in
/-- The orientation `o` has a *counterclockwise* cycle, with respect to the outer face, the face of
`r`. This is a simple cycle of darts that follow `o` such that, for some dart of the cycle, no path
of the dual map leads from the face of this dart, on the left of the cycle, to the outer face
without crossing the cycle. If the vertices of the cycle have finite degree, as on a finite map,
then it does not matter which dart of the cycle is used, by
`TauCeti.CombinatorialMap.IsSimpleCycle.dualReachableAvoiding_faceOf`. -/
def HasCounterclockwiseCycle (r : D) (o : H.Orientation) : Prop :=
  ∃ (n : ℕ) (c : Fin n → D), M.IsSimpleCycle c ∧ (∀ i, M.FollowsOrientation o (c i)) ∧
    ∃ i, ¬ M.DualReachableAvoiding (range (M.edgeOf ∘ c)) (M.faceOf (c i)) (M.faceOf r)

/-- The definition of a counterclockwise cycle. -/
theorem hasCounterclockwiseCycle_iff_exists {r : D} {o : H.Orientation} :
    M.HasCounterclockwiseCycle r o ↔ ∃ (n : ℕ) (c : Fin n → D), M.IsSimpleCycle c ∧
      (∀ i, M.FollowsOrientation o (c i)) ∧
      ∃ i, ¬ M.DualReachableAvoiding (range (M.edgeOf ∘ c)) (M.faceOf (c i)) (M.faceOf r) := Iff.rfl

/-- Whether there is a counterclockwise cycle depends only on the face of `r`. -/
theorem hasCounterclockwiseCycle_congr {r r' : D} (h : M.faceOf r = M.faceOf r')
    {o : H.Orientation} : M.HasCounterclockwiseCycle r o ↔ M.HasCounterclockwiseCycle r' o := by
  simp only [hasCounterclockwiseCycle_iff_exists, h]

/-- If there are no loops and no multiple edges, then a counterclockwise cycle has at least three
darts, and the condition that it does not use an edge in both directions holds automatically. -/
theorem hasCounterclockwiseCycle_iff_exists_fin_add_three [H.Simple] {r : D}
    {o : H.Orientation} :
    M.HasCounterclockwiseCycle r o ↔ ∃ (k : ℕ) (c : Fin (k + 3) → D),
      Injective (M.vertexOf ∘ c) ∧
      (∀ i, M.vertexOf (M.α (c i)) = M.vertexOf (c (finRotate (k + 3) i))) ∧
      (∀ i, M.FollowsOrientation o (c i)) ∧
      ¬ M.DualReachableAvoiding (range (M.edgeOf ∘ c)) (M.faceOf (c 0)) (M.faceOf r) := by
  constructor
  · rintro ⟨n, c, hc, ho, i, hi⟩
    have hlink (i : Fin n) : H.IsLink (M.edgeOf (c i)) (M.vertexOf (c i))
        (M.vertexOf (c (finRotate n i))) := by
      obtain ⟨e, he, ht, hh⟩ := followsOrientation_iff_exists.1 (ho i)
      rw [← hc.vertexOf_α, ← he, ← ht, ← hh]
      exact o.isLink e
    match n, c, i with
    | 1, c, i => exact absurd (congrArg (M.vertexOf ∘ c) (Subsingleton.elim _ _)) (hlink i).ne
    | 2, c, _ =>
      have h₀ := hlink 0
      have h₁ := hlink 1
      rw [show finRotate 2 0 = 1 by decide] at h₀
      rw [show finRotate 2 1 = 0 by decide] at h₁
      rcases M.edgeOf_eq_edgeOf_iff.1 (h₀.eq h₁.symm) with h | h
      · exact absurd (hc.injective h) (by decide)
      · exact absurd h (hc.ne_α 1 0)
    | k + 3, c, i =>
      -- Start the cycle at its dart `c i`.
      have hc' := hc.comp_finRotate_pow i
      refine ⟨k, _, hc'.injective_vertexOf, hc'.vertexOf_α, fun j ↦ ho _, ?_⟩
      rwa [← comp_assoc, (finRotate (k + 3) ^ (i : ℕ)).surjective.range_comp, comp_apply,
        Fin.finRotate_pow_apply_zero]
  · rintro ⟨k, c, hinj, hα, ho, h⟩
    exact ⟨k + 3, c, ⟨hinj, hα, fun i j hij ↦ (ho j).not_α (hij ▸ ho i)⟩, ho, 0, h⟩

/-! ### Reversing a directed cycle -/

/-- **Reversing a directed simple cycle preserves the outdegrees.** -/
theorem IsSimpleCycle.outdegree_reverseOn [Fintype E(H)] {o : H.Orientation} {n : ℕ}
    {c : Fin n → D} (hc : M.IsSimpleCycle c)
    (ho : ∀ i, M.FollowsOrientation o (c i))
    [DecidablePred fun e : E(H) ↦ e.val ∈ range (M.edgeOf ∘ c)] :
    (o.reverseOn fun e ↦ e.val ∈ range (M.edgeOf ∘ c)).outdegree = o.outdegree := by
  classical
  choose e he ht hh using fun i ↦ followsOrientation_iff_exists.1 (ho i)
  have hnext (i : Fin n) : o.head (e i) = o.tail (e (finRotate n i)) :=
    Subtype.ext ((hh i).trans ((hc.vertexOf_α i).trans (ht _).symm))
  have hinj : Injective e := fun i j h ↦ hc.injective_edgeOf <| by
    rw [comp_apply, comp_apply, ← he, ← he, h]
  convert o.outdegree_reverseOn_range hinj (finRotate n) hnext with x
  simp [Subtype.ext_iff, he]

/-! ### Existence and uniqueness -/

/-- On a finite planar map, if a nonempty simple cycle follows the orientation `o` and the reversed
cycle follows the orientation `o'`, then `o` or `o'` has a counterclockwise cycle. Indeed, the outer
face is not on both sides of the cycle. -/
theorem IsSimpleCycle.hasCounterclockwiseCycle_or [Finite D] (hM : M.IsPlanar) {n : ℕ}
    {c : Fin n → D} (hc : M.IsSimpleCycle c) (hn : 0 < n) {o o' : H.Orientation}
    (ho : ∀ i, M.FollowsOrientation o (c i)) (ho' : ∀ i, M.FollowsOrientation o' (M.α (c i)))
    (r : D) : M.HasCounterclockwiseCycle r o ∨ M.HasCounterclockwiseCycle r o' := by
  refine or_iff_not_imp_left.2 fun h ↦ ⟨n, _, hc.reverse, fun i ↦ ho' i.rev, ⟨0, hn⟩, ?_⟩
  rw [range_edgeOf_α_rev, hc.dualReachableAvoiding_faceOf_α_iff_not hM _ ⟨0, hn⟩]
  exact not_not.2 (not_not.1 fun h' ↦ h ⟨n, c, hc, ho, ⟨0, hn⟩, h'⟩)

/-- On a finite planar map, a graph with an orientation without counterclockwise cycle has no loops.
Indeed, both darts of a loop follow the orientation, and the outer face is not on the left of both
of them. -/
theorem IsPlanar.loopless_of_not_hasCounterclockwiseCycle [Finite D] (hM : M.IsPlanar)
    (hH : H ≤ M.multigraph) {r : D} {o : H.Orientation} (ho : ¬ M.HasCounterclockwiseCycle r o) :
    H.Loopless where
  not_isLoopAt e v h := by
    obtain ⟨d, rfl⟩ := M.edgeOf_surjective e
    have hd : M.edgeOf d ∈ E(H) := h.edge_mem
    have hdα : M.edgeOf (M.α d) ∈ E(H) := by rwa [edgeOf_α]
    have hα : M.vertexOf (M.α d) = M.vertexOf d := by
      rcases (h.mono hH).eq_and_eq_or_eq_and_eq (M.isLink_edgeOf d) with h | h
      exacts [h.2.symm.trans h.1, h.1.symm.trans h.2]
    have h₁ := followsOrientation_of_vertexOf_α_eq hH o hd hα
    have h₂ := followsOrientation_of_vertexOf_α_eq hH o hdα (by rw [α_α, hα])
    exact ((isSimpleCycle_singleton_iff.2 hα).hasCounterclockwiseCycle_or hM one_pos
      (by simpa using h₁) (by simpa using h₂) r).elim ho ho

/-- **Uniqueness of the orientation without counterclockwise cycle.** Let `H` be a graph formed by
some edges of a finite planar map. If two orientations of `H` have the same
outdegrees and no counterclockwise cycle, then they are equal. -/
theorem IsPlanar.eq_of_outdegree_eq_of_not_hasCounterclockwiseCycle [Finite D] [Fintype E(H)]
    (hM : M.IsPlanar) (hH : H ≤ M.multigraph) {r : D} {o o' : H.Orientation}
    (hdeg : o.outdegree = o'.outdegree) (ho : ¬ M.HasCounterclockwiseCycle r o)
    (ho' : ¬ M.HasCounterclockwiseCycle r o') : o = o' := by
  have := hM.loopless_of_not_hasCounterclockwiseCycle hH ho
  by_contra hne
  let S : Set D := {d | M.FollowsOrientation o d ∧ ¬ M.FollowsOrientation o' d}
  have hS : S.Nonempty := by
    by_contra h
    refine hne (eq_of_forall_followsOrientation hH fun d hd ↦ ?_)
    by_contra hd'
    exact h ⟨d, hd, hd'⟩
  -- At each vertex, as many darts follow only `o` as follow only `o'`.
  have hnext (d : D) (hd : d ∈ S) : ∃ d' ∈ S, M.vertexOf d' = M.vertexOf (M.α d) := by
    have hαo := hd.1.not_α
    have hαo' := (followsOrientation_α_iff hH hd.1.edgeOf_mem).2 hd.2
    have hv : M.vertexOf (M.α d) ∈ V(H) :=
      ((hH.isLink_iff hd.1.edgeOf_mem).2 (M.isLink_edgeOf d)).right_mem
    have hcard := congrFun hdeg ⟨_, hv⟩
    rw [outdegree_eq_ncard hH, outdegree_eq_ncard hH] at hcard
    by_contra! hsub
    have hsub' : {x | M.vertexOf x = M.vertexOf (M.α d) ∧ M.FollowsOrientation o x} ⊆
        {x | M.vertexOf x = M.vertexOf (M.α d) ∧ M.FollowsOrientation o' x} :=
      fun x hx ↦ ⟨hx.1, not_not.1 fun hx' ↦ hsub x ⟨hx.2, hx'⟩ hx.1⟩
    exact hαo ((Set.eq_of_subset_of_ncard_le hsub' hcard.ge).ge ⟨rfl, hαo'⟩).2
  obtain ⟨n, c, hn, hc, hcS⟩ := exists_isSimpleCycle_of_forall_exists_vertexOf_eq (toFinite _) hS
    (fun d hd h ↦ hd.1.not_α h.1) hnext
  exact (hc.hasCounterclockwiseCycle_or hM hn (fun i ↦ (hcS i).1)
    (fun i ↦ (followsOrientation_α_iff hH (hcS i).1.edgeOf_mem).2 (hcS i).2) r).elim ho ho'

variable (M) in
open Classical in
/-- The value `1` on the darts that follow the orientation `o`, and `0` on the other darts. -/
private noncomputable def followIndicator (o : H.Orientation) (d : D) : ℤ :=
  if M.FollowsOrientation o d then 1 else 0

open Classical in
/-- Reversing a counterclockwise cycle whose vertices have finite degree changes an orientation by
the difference of the indicator function of the left side of the cycle. -/
private theorem IsSimpleCycle.followIndicator_sub [H.Loopless] (hM : M.IsConnected)
    {o : H.Orientation} {n : ℕ} {c : Fin n → D} (hc : M.IsSimpleCycle c)
    (hσ : ∀ i, c i ∈ periodicPts M.σ) (ho : ∀ i, M.FollowsOrientation o (c i)) {i : Fin n}
    {f₀ : M.Face}
    (hi : ¬ M.DualReachableAvoiding (range (M.edgeOf ∘ c)) (M.faceOf (c i)) f₀) (d : D) :
    let g (f : M.Face) : ℤ :=
      if M.DualReachableAvoiding (range (M.edgeOf ∘ c)) (M.faceOf (c i)) f then 1 else 0
    M.followIndicator o d -
        M.followIndicator (o.reverseOn fun e ↦ e.val ∈ range (M.edgeOf ∘ c)) d =
      g (M.faceOf d) - g (M.faceOf (M.α d)) := by
  intro g
  have hleft (j : Fin n) : g (M.faceOf (c j)) = 1 :=
    ite_eq_left (hc.dualReachableAvoiding_faceOf hσ i j)
  -- The face `f₀` is joined to the right side, so the right side is not joined to the left side.
  have hright (j : Fin n) : g (M.faceOf (M.α (c j))) = 0 := ite_eq_right fun h ↦ hi <|
    h.trans ((hc.dualReachableAvoiding_faceOf_α hσ j i).trans
      ((hc.dualReachableAvoiding_faceOf_or_faceOf_α hM hσ i f₀).resolve_left hi))
  by_cases hdc : M.edgeOf d ∈ range (M.edgeOf ∘ c)
  · obtain ⟨j, hj⟩ := hdc
    have hα := (ho j).not_α
    have hd : M.edgeOf d ∈ E(H) := hj ▸ (ho j).edgeOf_mem
    have hflip := followsOrientation_reverseOn_iff (o := o)
      (fun e ↦ e.val ∈ range (M.edgeOf ∘ c)) hd
    rw [ite_eq_left ⟨j, hj⟩] at hflip
    simp only [followIndicator, hflip]
    rcases M.edgeOf_eq_edgeOf_iff.1 hj with rfl | rfl <;> simp [hleft, hright, hα, ho j]
  · have hreach := dualReachableAvoiding_of_edgeOf_notMem hdc
    have hg : g (M.faceOf d) = g (M.faceOf (M.α d)) :=
      if_congr hreach.congr_right rfl rfl
    have hfollow : M.FollowsOrientation (o.reverseOn fun e ↦ e.val ∈ range (M.edgeOf ∘ c)) d ↔
        M.FollowsOrientation o d := by
      by_cases hd : M.edgeOf d ∈ E(H)
      · rw [followsOrientation_reverseOn_iff _ hd, ite_eq_right hdc]
      · exact iff_of_false (fun h ↦ hd h.edgeOf_mem) fun h ↦ hd h.edgeOf_mem
    rw [hg, sub_self, sub_eq_zero]
    exact if_congr hfollow.symm rfl rfl

/-- **Existence of an orientation without counterclockwise cycle.** Let `H` be a graph without loops
on the vertices and edges of a connected map, which need not be planar. Suppose that `H` has
finitely many edges, whose darts start at vertices of finite degree in the map. This is always the
case on a finite map. Then for every orientation of `H`, there is an orientation with the same
outdegrees and no counterclockwise cycle. -/
theorem IsConnected.exists_outdegree_eq_and_not_hasCounterclockwiseCycle [H.Loopless]
    [Fintype E(H)] (hM : M.IsConnected) (hσ : ∀ d, M.edgeOf d ∈ E(H) → d ∈ periodicPts M.σ) (r : D)
    (o₀ : H.Orientation) :
    ∃ o : H.Orientation, o.outdegree = o₀.outdegree ∧ ¬ M.HasCounterclockwiseCycle r o := by
  classical
  -- Consider the orientations `o` with these outdegrees whose difference with `o₀` is described by
  -- a height function `h o` on the faces, which vanishes on the outer face.
  let S := {o : H.Orientation // o.outdegree = o₀.outdegree ∧ ∃ h : M.Face → ℤ,
    h (M.faceOf r) = 0 ∧ ∀ d, M.followIndicator o d - M.followIndicator o₀ d =
      h (M.faceOf d) - h (M.faceOf (M.α d))}
  choose h hr hh using fun o : S ↦ o.property.2
  have : Nonempty S := ⟨⟨o₀, rfl, 0, by simp⟩⟩
  -- Take one with a minimal height function. Reversing a counterclockwise cycle would decrease the
  -- height by `1` on the left side of the cycle and keep it on the other faces.
  obtain ⟨o, -, homin⟩ := (finite_univ (α := S)).exists_minimalFor h _ univ_nonempty
  refine ⟨o.val, o.property.1, fun ⟨n, c, hc, ho, i, hi⟩ ↦ ?_⟩
  have hflip := hc.followIndicator_sub hM (fun j ↦ hσ _ (ho j).edgeOf_mem) ho hi
  set g : M.Face → ℤ := fun f ↦
    if M.DualReachableAvoiding (range (M.edgeOf ∘ c)) (M.faceOf (c i)) f then 1 else 0
  have hgr : g (M.faceOf r) = 0 := ite_eq_right hi
  let o' : S := ⟨_, (hc.outdegree_reverseOn ho).trans o.property.1, h o - g,
    by simp [hr, hgr], fun d ↦ by simp only [Pi.sub_apply]; linarith [hh o d, hflip d]⟩
  have hg (f : M.Face) : h o f = h o' f + g f := by
    have := hM.apply_eq_apply_of_forall_apply_faceOf_α_eq (h := fun f ↦ h o f - h o' f - g f)
      (fun d ↦ by linarith [hh o d, hh o' d, hflip d]) f (M.faceOf r)
    simp only [hr, hgr] at this
    linarith
  have hle : h o' ≤ h o := fun f ↦ by
    have : 0 ≤ g f := by simp only [g]; split_ifs <;> norm_num
    linarith [hg f]
  have hgi : g (M.faceOf (c i)) = 1 := by simp [g]
  linarith [homin (mem_univ o') hle (M.faceOf (c i)), hg (M.faceOf (c i))]

/-- **Felsner's theorem.** Let `H` be a graph without loops formed by some edges of a finite planar
map with an outer face, the face of `r`. Among the orientations of `H` with the same outdegrees as a
given one, there is exactly one without a counterclockwise cycle. -/
theorem IsPlanar.existsUnique_outdegree_eq_and_not_hasCounterclockwiseCycle [Finite D]
    [H.Loopless] [Fintype E(H)] (hM : M.IsPlanar) (hH : H ≤ M.multigraph) (r : D)
    (o₀ : H.Orientation) :
    ∃! o : H.Orientation, o.outdegree = o₀.outdegree ∧ ¬ M.HasCounterclockwiseCycle r o := by
  obtain ⟨o, ho, hr⟩ := hM.isConnected.exists_outdegree_eq_and_not_hasCounterclockwiseCycle
    (fun _ _ ↦ M.σ.injective.mem_periodicPts _) r o₀
  exact ⟨o, ⟨ho, hr⟩, fun o' ⟨ho', hr'⟩ ↦
    hM.eq_of_outdegree_eq_of_not_hasCounterclockwiseCycle hH (ho'.trans ho.symm) hr' hr⟩

end CombinatorialMap

end TauCeti
