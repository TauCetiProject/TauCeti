/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.SimpleBoundary
public import TauCeti.Combinatorics.Graph.Orientation.Indegree
import TauCeti.Combinatorics.CombinatorialMap.EdgeBound
import TauCeti.Combinatorics.Graph.Orientation.Hakimi

/-!
# Simple triangulations and their 3-orientations

A *simple triangulation* is a planar map without loops and multiple edges, all of whose faces are
triangles. It is rooted at a dart `r`, and the face of `r` is the *outer face*. The three vertices
and the three edges on its boundary are the *outer* vertices and edges, and the others are the
*inner* ones. A *3-orientation* orients the inner edges so that three edges leave each inner vertex
and no edge leaves an outer vertex.

The main result is that every simple triangulation has a 3-orientation. By Euler's formula, there
are three times as many inner edges as inner vertices. By the bound on the number of edges of a
simple graph in a planar map, applied to a set of vertices together with the outer vertices, a set
of `i` inner vertices spans at most `3 i` inner edges. By Hakimi's theorem, these two conditions are
sufficient for an orientation with the prescribed outdegrees.

A simple triangulation can have several 3-orientations. If there is at most one inner vertex, as in
the triangle and the tetrahedron, then the 3-orientation is unique.

## Main definitions

* `TauCeti.CombinatorialMap.innerGraph`: the graph of the edges that are not on the boundary of the
  face of a dart.
* `TauCeti.CombinatorialMap.IsSimpleTriangulation`: the simple triangulations, rooted at a dart of
  the outer face.
* `TauCeti.CombinatorialMap.IsThreeOrientation`: the 3-orientations of the inner edges.

## Main statements

* `TauCeti.CombinatorialMap.isSimpleTriangulation_iff_forall_faceDegree_eq`: the simple
  triangulations are the planar maps without loops and multiple edges all of whose faces have degree
  `3`.
* `TauCeti.CombinatorialMap.IsSimpleBoundaryTriangulation.ncard_edgeSet_innerGraph_add_three`,
  `TauCeti.CombinatorialMap.IsSimpleTriangulation.ncard_edgeSet_innerGraph`: the number of inner
  edges.
* `TauCeti.CombinatorialMap.IsSimpleTriangulation.card_internalEdges_innerGraph_le`: a set of `i`
  inner vertices, together with any outer vertices, spans at most `3 i` inner edges.
* `TauCeti.CombinatorialMap.IsSimpleTriangulation.exists_isThreeOrientation`: every simple
  triangulation has a 3-orientation.
* `TauCeti.CombinatorialMap.IsThreeOrientation.eq_of_subsingleton`: the 3-orientation is unique if
  there is at most one inner vertex.

## References

* É. Fusy, *Planar maps: bijections and applications*, AEC summer school, 2018, lecture II,
  pp. 82–86 (existence of orientations with prescribed degrees), and lecture IV, pp. 21–22
  (3-orientations of the inner edges of a simple triangulation).
-/

open Function Set
open scoped Graph

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} (M : CombinatorialMap D)

/-! ### The inner edges -/

/-- The graph of the edges that are not on the boundary of the face of `r`, on all the vertices of
the map. -/
def innerGraph (r : D) : Graph M.Vertex M.Edge :=
  M.multigraph.restrict (M.edgeOf '' (M.faceOf ⁻¹' {M.faceOf r}))ᶜ

/-- The graph of the inner edges is the graph of the map without the edges on the boundary of the
face of `r`. -/
theorem innerGraph_def (r : D) :
    M.innerGraph r = M.multigraph.restrict (M.edgeOf '' (M.faceOf ⁻¹' {M.faceOf r}))ᶜ := (rfl)

/-- The graph of the inner edges is a subgraph of the graph of the map. -/
theorem innerGraph_le (r : D) : M.innerGraph r ≤ M.multigraph :=
  Graph.restrict_le

/-- The graph of the inner edges has every vertex of the map. -/
@[simp]
theorem vertexSet_innerGraph (r : D) : V(M.innerGraph r) = univ := by
  rw [innerGraph_def, Graph.vertexSet_restrict, vertexSet_multigraph]

/-- The inner edges are the edges that are not on the boundary of the face of `r`. -/
theorem edgeSet_innerGraph (r : D) :
    E(M.innerGraph r) = (M.edgeOf '' (M.faceOf ⁻¹' {M.faceOf r}))ᶜ := by
  rw [innerGraph_def, Graph.edgeSet_restrict, edgeSet_multigraph, univ_inter]

/-- An inner edge has the same ends in the graph of the inner edges and in the graph of the map. -/
theorem isLink_innerGraph_iff {r : D} {e : M.Edge} {x y : M.Vertex} :
    (M.innerGraph r).IsLink e x y ↔ e ∈ E(M.innerGraph r) ∧ M.multigraph.IsLink e x y := by
  rw [edgeSet_innerGraph, innerGraph_def, Graph.restrict_isLink]

/-- The edge of a dart is an inner edge iff neither this dart nor the opposite dart lies in the face
of `r`. -/
@[simp]
theorem edgeOf_mem_edgeSet_innerGraph_iff {r d : D} :
    M.edgeOf d ∈ E(M.innerGraph r) ↔
      M.faceOf d ≠ M.faceOf r ∧ M.faceOf (M.α d) ≠ M.faceOf r := by
  rw [edgeSet_innerGraph, mem_compl_iff, mem_image]
  simp only [mem_preimage, mem_singleton_iff, eq_comm (b := M.edgeOf d), edgeOf_eq_edgeOf_iff]
  grind

/-- The graph of the inner edges depends only on the face of `r`. -/
theorem innerGraph_congr {r r' : D} (h : M.faceOf r = M.faceOf r') :
    M.innerGraph r = M.innerGraph r' := by
  rw [innerGraph_def, innerGraph_def, h]

variable {M} {r : D} {m : ℕ}

/-- **The number of inner edges of a triangulation of a polygon.** A planar triangulation of the
`m`-gon with simple boundary and `p` inner vertices has `m + 3 p - 3` inner edges, if `m ≠ 2`. The
single edge is a triangulation of the `2`-gon and has no inner edge. -/
theorem IsSimpleBoundaryTriangulation.ncard_edgeSet_innerGraph_add_three [Finite D]
    (h : M.IsSimpleBoundaryTriangulation r m) (hM : M.IsPlanar) (hm : m ≠ 2) :
    E(M.innerGraph r).ncard + 3 = m + 3 * (M.boundaryVertices (M.faceOf r))ᶜ.ncard := by
  have hE := h.edgeCount_add_three hM
  have hB := h.hasSimpleBoundary.ncard_image_edgeOf (h.faceDegree_root ▸ hm)
  have hc := ncard_add_ncard_compl (M.edgeOf '' (M.faceOf ⁻¹' {M.faceOf r}))
  rw [← edgeSet_innerGraph, natCard_edge, hB, h.faceDegree_root] at hc
  omega

/-! ### Simple triangulations -/

variable (M r) in
/-- A *simple triangulation*, rooted at a dart `r` of its outer face: a planar map without loops and
multiple edges, all of whose faces are triangles, and whose outer face has three different vertices.
The outer face is the face of `r`. The condition on its vertices follows from the other ones, see
`isSimpleTriangulation_iff_forall_faceDegree_eq`. -/
@[mk_iff]
structure IsSimpleTriangulation [Finite D] : Prop where
  /-- The map is planar. -/
  isPlanar : M.IsPlanar
  /-- The map has no loops and no multiple edges. -/
  simple : M.multigraph.Simple
  /-- All the faces are triangles, and the outer face has three different vertices. -/
  isSimpleBoundaryTriangulation : M.IsSimpleBoundaryTriangulation r 3

/-- A planar map without loops and multiple edges is a simple triangulation iff all its faces have
degree `3`. The outer face then has three different vertices because there are no loops. -/
theorem isSimpleTriangulation_iff_forall_faceDegree_eq [Finite D] :
    M.IsSimpleTriangulation r ↔
      M.IsPlanar ∧ M.multigraph.Simple ∧ ∀ d, M.faceDegree d = 3 := by
  refine ⟨fun h ↦ ⟨h.isPlanar, h.simple, fun d ↦ ?_⟩, fun ⟨hM, hs, h⟩ ↦
    ⟨hM, hs, h r, fun d _ ↦ h d, hasSimpleBoundary_faceOf_of_faceDegree_eq_three (h r)⟩⟩
  have hT := h.isSimpleBoundaryTriangulation
  by_cases hd : M.faceOf d = M.faceOf r
  · exact (M.faceDegree_eq_of_faceOf_eq hd).trans hT.faceDegree_root
  · exact hT.faceDegree_eq_three d hd

variable (M) in
/-- A simple triangulation can be rooted at any dart. -/
theorem isSimpleTriangulation_congr [Finite D] (r r' : D) :
    M.IsSimpleTriangulation r ↔ M.IsSimpleTriangulation r' := by
  simp only [isSimpleTriangulation_iff_forall_faceDegree_eq]

variable (M r) in
/-- The mirror image rooted at `r` is a simple triangulation iff the map rooted at the opposite dart
`α r` is one. -/
@[simp]
theorem isSimpleTriangulation_mirror_iff [Finite D] :
    M.mirror.IsSimpleTriangulation r ↔ M.IsSimpleTriangulation (M.α r) := by
  simp only [isSimpleTriangulation_iff, isPlanar_mirror_iff, simple_multigraph_mirror_iff,
    isSimpleBoundaryTriangulation_mirror_iff]

variable (M) in
/-- The transported map rooted at `r` is a simple triangulation iff the map rooted at the preimage
of `r` is one. -/
@[simp]
theorem isSimpleTriangulation_transport_iff [Finite D] {D' : Type*} [Finite D'] (e : D ≃ D')
    {r : D'} : (M.transport e).IsSimpleTriangulation r ↔ M.IsSimpleTriangulation (e.symm r) := by
  simp only [isSimpleTriangulation_iff, isPlanar_transport_iff, simple_multigraph_transport_iff,
    isSimpleBoundaryTriangulation_transport_iff]

/-- A simple triangulation has three times as many inner edges as inner vertices. -/
theorem IsSimpleTriangulation.ncard_edgeSet_innerGraph [Finite D] (h : M.IsSimpleTriangulation r) :
    E(M.innerGraph r).ncard = 3 * (M.boundaryVertices (M.faceOf r))ᶜ.ncard := by
  have := h.isSimpleBoundaryTriangulation.ncard_edgeSet_innerGraph_add_three h.isPlanar (by decide)
  omega

/-! ### 3-orientations -/

variable (M r) in
/-- A *3-orientation* is an orientation of the inner edges in which three edges leave each inner
vertex and no edge leaves an outer vertex. The outer vertices are those on the boundary of the face
of `r`. -/
@[mk_iff]
structure IsThreeOrientation [Fintype E(M.innerGraph r)] (o : (M.innerGraph r).Orientation) :
    Prop where
  /-- No inner edge leaves an outer vertex. -/
  outdegree_eq_zero : ∀ v, v.val ∈ M.boundaryVertices (M.faceOf r) → o.outdegree v = 0
  /-- Three inner edges leave each inner vertex. -/
  outdegree_eq_three : ∀ v, v.val ∉ M.boundaryVertices (M.faceOf r) → o.outdegree v = 3

/-- The edges of a 3-orientation leave inner vertices. -/
theorem IsThreeOrientation.tail_notMem_boundaryVertices [Fintype E(M.innerGraph r)]
    {o : (M.innerGraph r).Orientation} (ho : M.IsThreeOrientation r o) (e : E(M.innerGraph r)) :
    (o.tail e).val ∉ M.boundaryVertices (M.faceOf r) :=
  fun h ↦ (o.outdegree_tail_pos e).ne' (ho.outdegree_eq_zero _ h)

/-- If there is at most one inner vertex, then there is at most one 3-orientation: all the inner
edges leave the inner vertex. -/
theorem IsThreeOrientation.eq_of_subsingleton [Fintype E(M.innerGraph r)]
    {o o' : (M.innerGraph r).Orientation} (ho : M.IsThreeOrientation r o)
    (ho' : M.IsThreeOrientation r o') (h : (M.boundaryVertices (M.faceOf r))ᶜ.Subsingleton) :
    o = o' :=
  Graph.Orientation.ext fun e ↦ Subtype.ext <|
    h (ho.tail_notMem_boundaryVertices e) (ho'.tail_notMem_boundaryVertices e)

/-- In a simple triangulation, a set `S` of vertices of which `i` are inner spans at most `3 i`
inner edges. -/
theorem IsSimpleTriangulation.card_internalEdges_innerGraph_le [Finite D]
    [Fintype E(M.innerGraph r)] (h : M.IsSimpleTriangulation r) (S : Finset V(M.innerGraph r)) :
    ((M.innerGraph r).internalEdges S).card ≤
      3 * (Subtype.val '' (S : Set V(M.innerGraph r)) \ M.boundaryVertices (M.faceOf r)).ncard := by
  have := h.simple
  set B := M.boundaryVertices (M.faceOf r)
  set T : Set M.Vertex := Subtype.val '' (S : Set V(M.innerGraph r))
  set F := M.edgeOf '' (M.faceOf ⁻¹' {M.faceOf r})
  -- Apply the edge bound to the graph spanned by `S` and the outer vertices.
  have hle : M.multigraph.induce (T ∪ B) ≤ M.multigraph := Graph.induce_le (by simp)
  have : (M.multigraph.induce (T ∪ B)).Simple := Graph.Simple.anti hle
  have hB : B.ncard = 3 := h.isSimpleBoundaryTriangulation.ncard_boundaryVertices
  have hF : F.ncard = 3 := by
    have hr := h.isSimpleBoundaryTriangulation.faceDegree_root
    rw [h.isSimpleBoundaryTriangulation.hasSimpleBoundary.ncard_image_edgeOf (by omega), hr]
  have hTB : (T \ B).ncard + 3 = (T ∪ B).ncard := by rw [← hB, ncard_sdiff_add_ncard]
  have hbound := h.isPlanar.ncard_edgeSet_add_six_le hle (by rw [Graph.vertexSet_induce]; omega)
  rw [Graph.vertexSet_induce] at hbound
  have hsub : Subtype.val '' ((M.innerGraph r).internalEdges S : Set E(M.innerGraph r)) ∪ F ⊆
      E(M.multigraph.induce (T ∪ B)) := by
    rw [Graph.edgeSet_induce]
    rintro _ (⟨e, he, rfl⟩ | ⟨d, hd, rfl⟩)
    · obtain ⟨x, hx, y, hy, hxy⟩ := (Graph.mem_internalEdges _).1 he
      exact ⟨x, y, hxy.mono (M.innerGraph_le r), Or.inl ⟨x, hx, rfl⟩, Or.inl ⟨y, hy, rfl⟩⟩
    · exact ⟨_, _, M.isLink_edgeOf_facePerm d, Or.inr (M.mem_boundaryVertices.2 ⟨d, hd, rfl⟩),
        Or.inr (M.mem_boundaryVertices.2 ⟨_, (M.faceOf_facePerm d).trans hd, rfl⟩)⟩
  have hdisj :
      Disjoint (Subtype.val '' ((M.innerGraph r).internalEdges S : Set E(M.innerGraph r))) F := by
    rw [disjoint_left]
    rintro _ ⟨e, -, rfl⟩
    exact (M.edgeSet_innerGraph r).subset e.property
  have hcard := ncard_le_ncard hsub
  rw [ncard_union_eq hdisj, ncard_image_of_injective _ Subtype.val_injective, ncard_coe_finset,
    hF] at hcard
  omega

/-- **Every simple triangulation has a 3-orientation.** -/
theorem IsSimpleTriangulation.exists_isThreeOrientation [Finite D] [Fintype E(M.innerGraph r)]
    (h : M.IsSimpleTriangulation r) :
    ∃ o : (M.innerGraph r).Orientation, M.IsThreeOrientation r o := by
  classical
  have := Fintype.ofFinite V(M.innerGraph r)
  set B := M.boundaryVertices (M.faceOf r)
  have hsum (S : Finset V(M.innerGraph r)) : ∑ v ∈ S, (if v.val ∈ B then 0 else 3) =
      3 * (Subtype.val '' (S : Set V(M.innerGraph r)) \ B).ncard := by
    have hS : Subtype.val '' (S : Set V(M.innerGraph r)) \ B =
        ((S.filter fun v ↦ v.val ∉ B).map (Embedding.subtype _) : Finset M.Vertex) := by
      ext v
      simp
    have hite : ∑ v ∈ S, (if v.val ∈ B then 0 else 3) = 3 * (S.filter fun v ↦ v.val ∉ B).card := by
      simp [Finset.sum_ite, mul_comm]
    rw [hite, hS, ncard_coe_finset, Finset.card_map]
  have hE : ∑ v : V(M.innerGraph r), (if v.val ∈ B then 0 else 3) =
      Fintype.card E(M.innerGraph r) := by
    have hinner : Subtype.val '' ((Finset.univ : Finset V(M.innerGraph r)) :
        Set V(M.innerGraph r)) \ B = Bᶜ := by
      simp [compl_eq_univ_sdiff]
    rw [hsum, hinner, ← h.ncard_edgeSet_innerGraph, fintypeCard_eq_ncard]
  obtain ⟨o, ho⟩ := (Graph.exists_orientation_outdegree_eq_iff _).2
    ⟨hE, fun S ↦ (h.card_internalEdges_innerGraph_le S).trans_eq (hsum S).symm⟩
  exact ⟨o, fun v hv ↦ by rw [ho, ite_eq_left hv], fun v hv ↦ by rw [ho, ite_eq_right hv]⟩

end CombinatorialMap

end TauCeti
