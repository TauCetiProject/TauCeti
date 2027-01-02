/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.InsertEdge
public import TauCeti.Combinatorics.CombinatorialMap.Sum
import TauCeti.Combinatorics.CombinatorialMap.DeleteEdge.Component
import TauCeti.GroupTheory.Perm.Cycle.Invariant

/-!
# Joining two combinatorial maps by a bridge

Let `M` and `N` be combinatorial maps with darts `D` and `E`. This file joins them by a new edge,
with the two darts `inr true` and `inr false` of `(D ⊕ E) ⊕ Bool`. The dart `inr true` is inserted
into the rotation of `M` before a dart `a`, and `inr false` into the rotation of `N` before a dart
`b`. The value `none` in place of `a` or `b` puts this end of the edge at a new vertex. This is
meant for a map without darts, which then plays the role of the map with one vertex and no edge.
So `a` and `b` are roots in the sense of `TauCeti.CombinatorialMap.IsConnectedAt`, which is the
hypothesis under which the join is connected.

If the face of `a` is finite, then both sides of the new edge lie in one face. Conversely, if the
two sides of an edge of a finite planar map lie in one face, then the map is the join by this edge
of two maps, each of which is connected or has no dart.

## Main definitions

* `TauCeti.CombinatorialMap.joinEdge`: the join of two maps by an edge.

## Main statements

* `TauCeti.CombinatorialMap.faceDegree_joinEdge_inr_true`: the degree of the face that contains both
  sides of the new edge.
* `TauCeti.CombinatorialMap.vertexCount_joinEdge`, `TauCeti.CombinatorialMap.edgeCount_joinEdge`:
  the numbers of vertices and edges of the join.
* `TauCeti.CombinatorialMap.eulerChar_joinEdge_add_two`,
  `TauCeti.CombinatorialMap.isPlanar_joinEdge_iff`: the Euler characteristic and the planarity of
  the join.
* `TauCeti.CombinatorialMap.exists_sumCongr_eq_of_joinEdge_transport_eq`: the join of two maps
  that are connected with their roots, together with its dart `inr true`, determines the first and
  the second map with their roots, up to isomorphisms that preserve the roots.
* `TauCeti.CombinatorialMap.IsPlanar.exists_joinEdge_transport_eq`: an edge of a finite planar map
  whose two sides lie in one face is the edge of a join.

## References

* W. T. Tutte, *Combinatorial oriented maps*, Canad. J. Math. 31 (1979), 986-1004, §4 (deletion of
  an edge).
* G. Miermont, *Aspects of random maps*, Saint-Flour lecture notes, draft of 9 October 2014, §2.1
  (the decomposition of rooted planar maps at the root edge).
-/

open Equiv Function Set Sum

public section

namespace TauCeti

namespace CombinatorialMap

variable {D D' E E' : Type*} [DecidableEq D] [DecidableEq D'] [DecidableEq E] [DecidableEq E']
  (M : CombinatorialMap D) (N : CombinatorialMap E) (a : Option D) (b : Option E)

/-- Join the maps `M` and `N` by the edge with the darts `inr true` and `inr false`. The dart
`inr true` is placed before `a` in the rotation of `M`, and `inr false` before `b` in the rotation
of `N`. For `a = none` or `b = none`, this dart is placed at a new vertex. -/
def joinEdge : CombinatorialMap ((D ⊕ E) ⊕ Bool) :=
  (M.sum N).insertEdge (a.elim (inr true) (inl ∘ inl)) (b.elim (inr false) (inl ∘ inr))

/-- The join inserts an edge into the disjoint union of the two maps. -/
theorem joinEdge_def : M.joinEdge N a b =
    (M.sum N).insertEdge (a.elim (inr true) (inl ∘ inl)) (b.elim (inr false) (inl ∘ inr)) := (rfl)

/-- The edges of the two maps are kept. -/
@[simp]
theorem joinEdge_α_inl (x : D ⊕ E) :
    (M.joinEdge N a b).α (inl x) = inl ((M.sum N).α x) := by
  rw [joinEdge_def, insertEdge_α_inl]

/-- The two new darts form an edge. -/
@[simp]
theorem joinEdge_α_inr (i : Bool) : (M.joinEdge N a b).α (inr i) = inr !i := by
  rw [joinEdge_def, insertEdge_α_inr]

/-- The dart `inr true` is followed by `a`, or by itself if `a = none`. -/
@[simp]
theorem joinEdge_σ_inr_true :
    (M.joinEdge N a b).σ (inr true) = a.elim (inr true) (inl ∘ inl) := by
  rw [joinEdge_def, insertEdge_σ_inr_true _ (by cases a <;> simp), ite_eq_right]
  cases a <;> cases b <;> simp

/-- The dart `inr false` is followed by `b`, or by itself if `b = none`. -/
@[simp]
theorem joinEdge_σ_inr_false :
    (M.joinEdge N a b).σ (inr false) = b.elim (inr false) (inl ∘ inr) := by
  rw [joinEdge_def, insertEdge_σ_inr_false _ (by cases a <;> simp)]

/-- In the rotation, a dart of `M` is followed by the same dart as in `M`, or by `inr true` if that
dart is the root `a`. -/
@[simp]
theorem joinEdge_σ_inl_inl (d : D) : (M.joinEdge N a b).σ (inl (inl d)) =
    if M.σ d ∈ a then inr true else inl (inl (M.σ d)) := by
  rw [joinEdge_def, insertEdge_σ_inl]
  cases a <;> cases b <;> simp [eq_comm]

/-- In the rotation, a dart of `N` is followed by the same dart as in `N`, or by `inr false` if that
dart is the root `b`. -/
@[simp]
theorem joinEdge_σ_inl_inr (d : E) : (M.joinEdge N a b).σ (inl (inr d)) =
    if N.σ d ∈ b then inr false else inl (inr (N.σ d)) := by
  rw [joinEdge_def, insertEdge_σ_inl]
  cases a <;> cases b <;> simp [eq_comm]

/-- Joining two maps is compatible with renaming their darts. -/
theorem joinEdge_transport (e : D ≃ D') (f : E ≃ E') :
    (M.transport e).joinEdge (N.transport f) (a.map e) (b.map f) =
      (M.joinEdge N a b).transport ((e.sumCongr f).sumCongr (Equiv.refl Bool)) := by
  rw [joinEdge_def, joinEdge_def, ← insertEdge_transport, sum_transport]
  cases a <;> cases b <;> rfl

/-- Away from the two new darts, the join is the disjoint union of the two maps. -/
theorem isSubmapOn_joinEdge :
    (M.joinEdge N a b).IsSubmapOn {inr true, inr false}ᶜ (M.sum N) inl := by
  rw [joinEdge_def]
  exact (M.sum N).isSubmapOn_insertEdge _ _

/-- If the face of the root `a` is finite, or if there is no root `a`, then both sides of the new
edge lie in the same face. -/
theorem faceOf_joinEdge_inr_false_eq_of_faceDegree_ne_zero (ha : ∀ r ∈ a, M.faceDegree r ≠ 0) :
    (M.joinEdge N a b).faceOf (inr false) = (M.joinEdge N a b).faceOf (inr true) := by
  rcases a with _ | r
  · simpa using (M.joinEdge N none b).faceOf_α_of_σ_eq (d := inr true) (by simp)
  let J := M.joinEdge N (some r) b
  -- The walk along the face of `r` starts after `inr false` and ends before `inr true`.
  have hr : J.faceOf (inl (inl r)) = J.faceOf (inr false) := by
    simpa [J] using J.faceOf_σ_α (inr false)
  have hσ (x : D) : J.σ (J.α (inl (inl x))) =
      if M.facePerm x = r then inr true else inl (inl (M.facePerm x)) := by
    simp [J, facePerm_apply, eq_comm]
  -- Only the last step, from `M.facePerm.symm r` to `r`, passes over `inr true`.
  have hlast := hσ (M.facePerm.symm r)
  rw [M.facePerm.apply_symm_apply, ite_eq_left rfl] at hlast
  rw [← hr, ← hlast, J.faceOf_σ_α]
  refine Perm.SameCycle.apply_eq_of_forall_ne_apply_eq (σ := M.facePerm)
    (f := fun x ↦ J.faceOf (inl (inl x))) ?_ (M.faceDegree_pos_iff.1 (ha r rfl).bot_lt)
    fun x hx ↦ ?_
  · exact ⟨-1, by simp⟩
  · rw [← J.faceOf_σ_α (inl (inl x)), hσ, ite_eq_right (by rwa [← M.facePerm.eq_symm_apply])]

/-- If `M` has finitely many darts, then both sides of the new edge lie in the same face. -/
@[simp]
theorem faceOf_joinEdge_inr_false_eq [Finite D] :
    (M.joinEdge N a b).faceOf (inr false) = (M.joinEdge N a b).faceOf (inr true) :=
  M.faceOf_joinEdge_inr_false_eq_of_faceDegree_ne_zero N a b fun r _ ↦
    (M.faceDegree_pos_iff.2 (M.facePerm.injective.mem_periodicPts r)).ne'

/-- If both maps have finitely many vertices, then the join has the vertices of both maps, and one
new vertex for each root that is `none`. -/
@[simp]
theorem vertexCount_joinEdge [Finite M.Vertex] [Finite N.Vertex] : (M.joinEdge N a b).vertexCount =
    (M.vertexCount + if a.isNone then 1 else 0) + (N.vertexCount + if b.isNone then 1 else 0) := by
  have : Finite (M.sum N).Vertex := by
    rw [Vertex, sum_σ]
    exact .of_equiv _ (Perm.sameCycleQuotientSumCongrEquiv M.σ N.σ).symm
  rw [joinEdge_def, vertexCount_insertEdge _ (by cases a <;> simp), vertexCount_sum]
  cases a <;> cases b <;> simp <;> ring

section Finite

variable [Finite D] [Finite E]

/-- For finitely many darts, the join has the edges of both maps and the new edge. -/
@[simp]
theorem edgeCount_joinEdge :
    (M.joinEdge N a b).edgeCount = M.edgeCount + N.edgeCount + 1 := by
  rw [joinEdge_def, edgeCount_insertEdge, edgeCount_sum]

/-- Deleting the new edge from the join gives back the disjoint union of the two maps. -/
theorem exists_transport_eq_deleteEdge_joinEdge :
    ∃ e : D ⊕ E ≃ ({inr true, (M.joinEdge N a b).α (inr true)}ᶜ : Set ((D ⊕ E) ⊕ Bool)),
      (∀ x, (e x : (D ⊕ E) ⊕ Bool) = inl x) ∧
        (M.sum N).transport e = (M.joinEdge N a b).deleteEdge (inr true) := by
  rw [joinEdge_def]
  exact (M.sum N).exists_transport_eq_deleteEdge_insertEdge _ _

/-- For finitely many darts, the face of the new edge goes around the faces of `a` and `b` and along
both sides of the new edge. A root `none` contributes `0`. -/
@[simp]
theorem faceDegree_joinEdge_inr_true : (M.joinEdge N a b).faceDegree (inr true) =
    a.elim 0 M.faceDegree + b.elim 0 N.faceDegree + 2 := by
  have hr : (M.joinEdge N a b).faceOf (inr true) =
      (M.joinEdge N a b).faceOf ((M.joinEdge N a b).α (inr true)) := by simp
  have h₁ := (M.joinEdge N a b).faceOf_σ (inr true)
  have h₂ := (M.joinEdge N a b).faceOf_σ (inr false)
  obtain ⟨e, he, h⟩ := M.exists_transport_eq_deleteEdge_joinEdge N a b
  have hdeg (x : D ⊕ E) : ((M.joinEdge N a b).deleteEdge (inr true)).faceDegree (e x) =
      (M.sum N).faceDegree x := by rw [← h, faceDegree_transport, e.symm_apply_apply]
  rcases a with _ | r <;> rcases b with _ | s
  · rw [faceDegree_def]
    exact (minimalPeriod_eq_prime_iff (p := 2)).2
      ⟨by simp [IsPeriodicPt, IsFixedPt], by simp [IsFixedPt]⟩
  · have := faceDegree_deleteEdge_add_two_of_σ_eq (.inl rfl) (by simp) (d := e (inr s))
      (by simpa [he] using h₂)
    simpa [hdeg] using this.symm
  · have := faceDegree_deleteEdge_add_two_of_σ_eq (.inr rfl) (by simp) (d := e (inl r))
      (by simpa [he] using h₁)
    simpa [hdeg] using this.symm
  · have := faceDegree_deleteEdge_add_faceDegree_deleteEdge_add_two hr
      (x := e (inl r)) (y := e (inr s)) (by simp [he]) (by simp [he])
    simpa [hdeg] using this.symm

/-- For finitely many darts, the Euler characteristic of the join is the sum of those of the two
maps minus `2`. For a root `none`, the new vertex at this end and a face around it contribute `2`.
-/
theorem eulerChar_joinEdge_add_two : (M.joinEdge N a b).eulerChar + 2 =
    (M.eulerChar + if a.isNone then 2 else 0) + (N.eulerChar + if b.isNone then 2 else 0) := by
  classical
  obtain ⟨e, he, h⟩ := M.exists_transport_eq_deleteEdge_joinEdge N a b
  rw [← eulerChar_deleteEdge_add (r := inr true) (by simp), ← h, eulerChar_transport, eulerChar_sum]
  cases a <;> cases b <;> simp <;> ring

end Finite

variable {M N a b}

/-- The join of two maps that are connected with the roots `a` and `b` is connected. -/
theorem IsConnectedAt.joinEdge (hM : M.IsConnectedAt a) (hN : N.IsConnectedAt b) :
    (M.joinEdge N a b).IsConnected := by
  have h₁ := (M.joinEdge N a b).componentOf_σ (inr true)
  have h₂ := (M.joinEdge N a b).componentOf_σ (inr false)
  have h₃ := (M.joinEdge N a b).componentOf_α (inr true)
  rw [joinEdge_α_inr, Bool.not_true] at h₃
  refine (isConnectedAt_some_iff (r := inr true)).1 (isConnectedAt_iff.2 fun x ↦ ⟨_, rfl, ?_⟩)
  rcases x with (d | d) | _ | _
  · obtain ⟨r, rfl, hr⟩ := isConnectedAt_iff.1 hM d
    exact ((M.isSubmapOn_joinEdge N _ b).componentOf_eq
      ((M.componentOf_sum_inl_eq_iff N).2 hr)).trans (by simpa using h₁)
  · obtain ⟨r, rfl, hr⟩ := isConnectedAt_iff.1 hN d
    exact ((M.isSubmapOn_joinEdge N a _).componentOf_eq
      ((M.componentOf_sum_inr_eq_iff N).2 hr)).trans (by simpa [h₃] using h₂)
  · exact h₃
  · rfl

/-- For finitely many darts, the join of two maps that are connected with their roots is planar iff
each of them is planar or has no darts. -/
theorem isPlanar_joinEdge_iff [Finite D] [Finite E] (hM : M.IsConnectedAt a)
    (hN : N.IsConnectedAt b) :
    (M.joinEdge N a b).IsPlanar ↔ (∀ r ∈ a, M.IsPlanar) ∧ ∀ s ∈ b, N.IsPlanar := by
  have h := M.eulerChar_joinEdge_add_two N a b
  rw [isPlanar_iff, and_iff_right (hM.joinEdge hN), ← hM.eulerChar_add_eq_two_iff,
    ← hN.eulerChar_add_eq_two_iff]
  have := hM.eulerChar_add_le_two
  have := hN.eulerChar_add_le_two
  omega

/-- An isomorphism between joins that preserves the new dart `inr true` comes from isomorphisms
between the first maps and between the second maps that preserve the roots, if the two maps of the
first join are connected with their roots. -/
theorem exists_sumCongr_eq_of_joinEdge_transport_eq {M' : CombinatorialMap D'}
    {N' : CombinatorialMap E'} {a' : Option D'} {b' : Option E'} (hM : M.IsConnectedAt a)
    (hN : N.IsConnectedAt b) {e : (D ⊕ E) ⊕ Bool ≃ (D' ⊕ E') ⊕ Bool} (he : e (inr true) = inr true)
    (h : (M.joinEdge N a b).transport e = M'.joinEdge N' a' b') :
    ∃ (f : D ≃ D') (g : E ≃ E'), (f.sumCongr g).sumCongr (Equiv.refl Bool) = e ∧
      a.map f = a' ∧ b.map g = b' ∧ M.transport f = M' ∧ N.transport g = N' := by
  rw [joinEdge_def, joinEdge_def] at h
  obtain ⟨e₀, rfl, h₀, ha, hb⟩ := exists_sumCongr_eq_of_insertEdge_transport_eq
    (by cases a <;> simp) (by cases a' <;> simp) he h
  have hside : ∀ x, (e₀ x).isLeft = x.isLeft := by
    have hconst {x y : D ⊕ E} (hxy : (M.sum N).componentOf x = (M.sum N).componentOf y) :
        (e₀ x).isLeft = (e₀ y).isLeft := by
      refine apply_eq_of_componentOf_eq (f := fun x ↦ (e₀ x).isLeft) (fun x ↦ ?_) (fun x ↦ ?_) hxy
      · rw [(transport_eq_iff.1 h₀ x).1]
        rcases e₀ x with d | d <;> simp
      · rw [(transport_eq_iff.1 h₀ x).2]
        rcases e₀ x with d | d <;> simp
    rintro (d | d)
    · obtain ⟨r, rfl, hr⟩ := isConnectedAt_iff.1 hM d
      rw [hconst ((M.componentOf_sum_inl_eq_iff N).2 hr)]
      rcases a' with _ | r' <;> simp_all
    · obtain ⟨s, rfl, hs⟩ := isConnectedAt_iff.1 hN d
      rw [hconst ((M.componentOf_sum_inr_eq_iff N).2 hs)]
      rcases b' with _ | r' <;> simp_all
  obtain ⟨f, g, rfl, hMf, hNg⟩ := exists_sumCongr_eq_of_sum_transport_eq h₀ hside
  refine ⟨f, g, rfl, ?_, ?_, hMf, hNg⟩
  · rcases a with _ | r <;> rcases a' with _ | r' <;> simp_all
  · rcases b with _ | r <;> rcases b' with _ | r' <;> simp_all

/-- Let an edge be inserted into a map `L`, with its ends before the darts `u` and `v`, or at new
vertices if these are `none`. Let `e` be an isomorphism from `L` to a map `K`. If every dart of `K`
lies in the component of `e u` or of `e v`, and these components are different, then the new edge
joins two maps that are connected with their roots. -/
private theorem exists_joinEdge_transport_eq_insertEdge {F : Type*} {L : CombinatorialMap D}
    {K : CombinatorialMap F} {e : D ≃ F} (hK : L.transport e = K) {u v : Option D}
    (hall : ∀ d, (∃ x ∈ u, K.componentOf (e d) = K.componentOf (e x)) ∨
      ∃ y ∈ v, K.componentOf (e d) = K.componentOf (e y))
    (hne : ∀ x ∈ u, ∀ y ∈ v, K.componentOf (e y) ≠ K.componentOf (e x)) :
    ∃ (p : D → Prop) (_ : DecidablePred p) (M : CombinatorialMap {d // p d})
      (N : CombinatorialMap {d // ¬ p d}) (a : Option {d // p d}) (b : Option {d // ¬ p d}),
      M.IsConnectedAt a ∧ N.IsConnectedAt b ∧
        (M.joinEdge N a b).transport ((sumCompl p).sumCongr (Equiv.refl Bool)) =
          L.insertEdge (u.elim (inr true) inl) (v.elim (inr false) inl) := by
  classical
  obtain ⟨p, hpu⟩ : ∃ p : D → Prop, ∀ d, p d ↔ ∃ x ∈ u, K.componentOf (e d) = K.componentOf (e x) :=
    ⟨_, fun _ ↦ Iff.rfl⟩
  have hp (d : D) (hd : ¬ p d) : ∃ y ∈ v, K.componentOf (e d) = K.componentOf (e y) :=
    (hall d).resolve_left ((hpu d).not.1 hd)
  have he := transport_eq_iff.1 hK
  obtain ⟨M, N, hL⟩ := L.exists_sum_transport_sumCompl_eq (p := p) (by simp [hpu, he])
    (by simp [hpu, he])
  let g := (sumCompl p).trans e
  have hg : (M.sum N).transport g = K := by rw [← transport_transport, hL, hK]
  have hcomp {z z' : {d // p d} ⊕ {d // ¬ p d}} (h : K.componentOf (g z) = K.componentOf (g z')) :
      (M.sum N).componentOf z = (M.sum N).componentOf z' := by
    simpa using ((M.sum N).isSubmapOn_univ.comp_equiv (N' := K) g.symm (by simp [← hg])
      (by simp [← hg])).componentOf_eq h
  obtain ⟨a, ha, rfl⟩ : ∃ a : Option {d // p d}, M.IsConnectedAt a ∧ a.map Subtype.val = u := by
    rcases u with _ | x
    · exact ⟨none, isConnectedAt_none_iff.2 ⟨fun d ↦ by simpa [hpu] using d.property⟩, rfl⟩
    · refine ⟨some ⟨x, (hpu x).2 ⟨x, rfl, rfl⟩⟩, isConnectedAt_iff.2 fun d ↦ ⟨_, rfl, ?_⟩, rfl⟩
      obtain ⟨_, ⟨⟩, hd⟩ := (hpu d).1 d.property
      exact (M.componentOf_sum_inl_eq_iff N).1 (hcomp hd)
  obtain ⟨b, hb, rfl⟩ : ∃ b : Option {d // ¬ p d}, N.IsConnectedAt b ∧ b.map Subtype.val = v := by
    rcases v with _ | y
    · exact ⟨none, isConnectedAt_none_iff.2 ⟨fun d ↦ by simpa using hp d d.property⟩, rfl⟩
    · have hy : ¬ p y := fun hy ↦ by
        obtain ⟨x, hx, h⟩ := (hpu y).1 hy
        exact hne x hx y rfl h
      refine ⟨some ⟨y, hy⟩, isConnectedAt_iff.2 fun d ↦ ⟨_, rfl, ?_⟩, rfl⟩
      obtain ⟨_, ⟨⟩, hd⟩ := hp d d.property
      exact (M.componentOf_sum_inr_eq_iff N).1 (hcomp hd)
  refine ⟨p, inferInstance, M, N, a, b, ha, hb, ?_⟩
  rw [joinEdge_def, ← insertEdge_transport, hL]
  cases a <;> cases b <;> rfl

/-- Let `X` be a planar map on `D ⊕ Bool`, with `D` finite. If `inr true` and `inr false` form an
edge whose two sides lie in the same face, then `X` is the join by this edge of a map on a subset
`p` of `D` and a map on its complement, and both are connected with their roots. -/
theorem IsPlanar.exists_joinEdge_transport_eq [Finite D] {X : CombinatorialMap (D ⊕ Bool)}
    (hX : X.IsPlanar) (hα : X.α (inr true) = inr false)
    (hf : X.faceOf (inr true) = X.faceOf (inr false)) :
    ∃ (p : D → Prop) (_ : DecidablePred p) (M : CombinatorialMap {d // p d})
      (N : CombinatorialMap {d // ¬ p d}) (a : Option {d // p d}) (b : Option {d // ¬ p d}),
      M.IsConnectedAt a ∧ N.IsConnectedAt b ∧
        (M.joinEdge N a b).transport ((sumCompl p).sumCongr (Equiv.refl Bool)) = X := by
  obtain ⟨L, u, v, hu, rfl⟩ := exists_insertEdge_eq hα
  have hr : (L.insertEdge u v).faceOf (inr true) =
      (L.insertEdge u v).faceOf ((L.insertEdge u v).α (inr true)) := by simpa using hf
  have hσf := L.insertEdge_σ_inr_false (b := v) hu
  have hv : v ≠ inr true := by
    rintro rfl
    have := ((faceOf_eq_faceOf_iff _).1 hf).eq_of_left (by simpa [IsFixedPt] using hσf)
    simp at this
  have hσt : (L.insertEdge u v).σ (inr true) = u := by
    have h := L.insertEdge_σ_inr_true (b := v) hu
    split_ifs at h with huv
    · simpa [h] using σ_mem_compl_pair_of_faceOf_eq hr (.inl rfl) (by simp [h])
    · exact h
  obtain ⟨e, he, h⟩ := L.exists_transport_eq_deleteEdge_insertEdge u v
  obtain ⟨u, rfl⟩ : ∃ u' : Option D, u = u'.elim (inr true) inl := by
    rcases u with x | _ | _
    exacts [⟨some x, rfl⟩, absurd rfl hu, ⟨none, rfl⟩]
  obtain ⟨v, rfl⟩ : ∃ v' : Option D, v = v'.elim (inr false) inl := by
    rcases v with y | _ | _
    exacts [⟨some y, rfl⟩, ⟨none, rfl⟩, absurd rfl hv]
  have hu' {x : D} : u.elim (inr true) inl = (inl x : D ⊕ Bool) ↔ x ∈ u := by cases u <;> simp
  have hv' {y : D} : v.elim (inr false) inl = (inl y : D ⊕ Bool) ↔ y ∈ v := by cases v <;> simp
  refine exists_joinEdge_transport_eq_insertEdge h (fun d ↦ ?_) fun x hx y hy hxy ↦ ?_
  · obtain ⟨_, rfl | rfl, z, hz, hd⟩ := exists_componentOf_deleteEdge_eq
      (hX.isConnected.componentOf_eq (e d : D ⊕ Bool) (inr true))
    all_goals obtain ⟨x, rfl⟩ := e.surjective z
    · exact .inl ⟨x, hu'.1 (by rw [← hσt, ← hz, he]), hd⟩
    · exact .inr ⟨x, hv'.1 (by rw [← hσf, ← he, hz]; simp), hd⟩
  · exact hX.componentOf_deleteEdge_ne hr (x := e x) (y := e y) (by rw [he, hσt, hu'.2 hx])
      (by rw [he, insertEdge_α_inr, Bool.not_true, hσf, hv'.2 hy]) hxy.symm

end CombinatorialMap

end TauCeti
