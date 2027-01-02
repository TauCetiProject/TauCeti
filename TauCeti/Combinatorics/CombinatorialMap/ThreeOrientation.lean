/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Orientation
public import TauCeti.Combinatorics.CombinatorialMap.SimpleBoundary
import TauCeti.Combinatorics.CombinatorialMap.EdgeBound
import TauCeti.Combinatorics.Graph.Orientation.Hakimi

/-!
# The 3-orientations of a simple triangulation

Let a simple triangulation be rooted at a dart of its outer face, see
`TauCeti.CombinatorialMap.IsSimpleTriangulation`. A *3-orientation* orients the inner edges so that
three edges leave each inner vertex and no edge leaves an outer vertex.

The first main result is that every simple triangulation has a 3-orientation. By Euler's formula,
there are three times as many inner edges as inner vertices. By the bound on the number of edges of
a simple graph in a planar map, applied to a set of vertices together with all the outer vertices, a
set that consists of `i` inner vertices and any number of outer vertices spans at most `3 i` inner
edges. By Hakimi's theorem, these two conditions are sufficient for an orientation with the
prescribed outdegrees.

A simple triangulation can have several 3-orientations. If there is at most one inner vertex, as in
the triangle and the tetrahedron, then the 3-orientation is unique. The second main result is that,
in general, exactly one 3-orientation has no counterclockwise directed cycle. This is a case of
Felsner's theorem for the orientations of a planar map with prescribed outdegrees, see
`TauCeti.CombinatorialMap.IsPlanar.existsUnique_outdegree_eq_and_not_hasCounterclockwiseCycle`.

## Main definitions

* `TauCeti.CombinatorialMap.IsThreeOrientation`: the 3-orientations of the inner edges.

## Main statements

* `TauCeti.CombinatorialMap.IsPlanar.card_internalEdges_innerGraph_le`: in a planar map without
  loops and multiple edges whose outer face is a triangle, a set of `i` inner vertices, together
  with any outer vertices, spans at most `3 i` inner edges.
* `TauCeti.CombinatorialMap.IsSimpleTriangulation.exists_isThreeOrientation`: every simple
  triangulation has a 3-orientation.
* `TauCeti.CombinatorialMap.IsThreeOrientation.eq_of_subsingleton`: the 3-orientation is unique if
  there is at most one inner vertex.
* `IsSimpleTriangulation.existsUnique_isThreeOrientation_and_not_hasCounterclockwiseCycle`:
  every simple triangulation has exactly one 3-orientation without a counterclockwise cycle.

## References

* É. Fusy, *Planar maps: bijections and applications*, AEC summer school, 2018, lecture II,
  pp. 82–86 (existence of orientations with prescribed degrees), and lecture IV, pp. 21–22
  (3-orientations of the inner edges of a simple triangulation).
* S. Felsner, *Lattice structures from planar graphs*, Electron. J. Combin. 11 (2004), R15,
  §2.2, Lemma 10 (the orientation with prescribed outdegrees and no counterclockwise cycle).
-/

open Function Set
open scoped Graph

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} {M : CombinatorialMap D} {r : D}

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

/-- A dart that follows a 3-orientation starts at an inner vertex. -/
theorem IsThreeOrientation.vertexOf_notMem_boundaryVertices [Fintype E(M.innerGraph r)]
    {o : (M.innerGraph r).Orientation} (ho : M.IsThreeOrientation r o) {d : D}
    (hd : M.FollowsOrientation o d) : M.vertexOf d ∉ M.boundaryVertices (M.faceOf r) := by
  obtain ⟨e, -, he, -⟩ := followsOrientation_iff_exists.1 hd
  exact he ▸ ho.tail_notMem_boundaryVertices e

/-- A dart of an inner edge that ends at an outer vertex follows every 3-orientation. -/
theorem IsThreeOrientation.followsOrientation_of_vertexOf_α_mem [Fintype E(M.innerGraph r)]
    {o : (M.innerGraph r).Orientation} (ho : M.IsThreeOrientation r o) {d : D}
    (hd : M.edgeOf d ∈ E(M.innerGraph r))
    (hα : M.vertexOf (M.α d) ∈ M.boundaryVertices (M.faceOf r)) : M.FollowsOrientation o d :=
  (followsOrientation_or_followsOrientation_α (M.innerGraph_le r) o hd).resolve_right fun h ↦
    ho.vertexOf_notMem_boundaryVertices h hα

/-- Given one 3-orientation, the 3-orientations are the orientations of the inner edges with the
same outdegrees. -/
theorem IsThreeOrientation.isThreeOrientation_iff_outdegree_eq [Fintype E(M.innerGraph r)]
    {o o' : (M.innerGraph r).Orientation} (ho : M.IsThreeOrientation r o) :
    M.IsThreeOrientation r o' ↔ o'.outdegree = o.outdegree := by
  refine ⟨fun ho' ↦ funext fun v ↦ ?_, fun h ↦ ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩⟩
  · by_cases hv : v.val ∈ M.boundaryVertices (M.faceOf r)
    · rw [ho.outdegree_eq_zero v hv, ho'.outdegree_eq_zero v hv]
    · rw [ho.outdegree_eq_three v hv, ho'.outdegree_eq_three v hv]
  · rw [h, ho.outdegree_eq_zero v hv]
  · rw [h, ho.outdegree_eq_three v hv]

/-- If there is at most one inner vertex, then there is at most one 3-orientation: all the inner
edges leave the inner vertex. -/
theorem IsThreeOrientation.eq_of_subsingleton [Fintype E(M.innerGraph r)]
    {o o' : (M.innerGraph r).Orientation} (ho : M.IsThreeOrientation r o)
    (ho' : M.IsThreeOrientation r o') (h : (M.boundaryVertices (M.faceOf r))ᶜ.Subsingleton) :
    o = o' :=
  Graph.Orientation.ext fun e ↦ Subtype.ext <|
    h (ho.tail_notMem_boundaryVertices e) (ho'.tail_notMem_boundaryVertices e)

/-- In a planar map without loops and multiple edges, let the face of `r` be a triangle. Then a set
`S` of vertices, of which `i` are not on the boundary of this face, spans at most `3 i` edges that
are not on this boundary. The other faces need not be triangles. -/
theorem IsPlanar.card_internalEdges_innerGraph_le [Finite D] [M.multigraph.Simple]
    [Fintype E(M.innerGraph r)] (hM : M.IsPlanar) (hr : M.faceDegree r = 3)
    (S : Finset V(M.innerGraph r)) :
    ((M.innerGraph r).internalEdges S).card ≤
      3 * (Subtype.val '' (S : Set V(M.innerGraph r)) \ M.boundaryVertices (M.faceOf r)).ncard := by
  have hsimple := hasSimpleBoundary_faceOf_of_faceDegree_eq_three hr
  set B := M.boundaryVertices (M.faceOf r)
  set T : Set M.Vertex := Subtype.val '' (S : Set V(M.innerGraph r))
  set F := M.edgeOf '' (M.faceOf ⁻¹' {M.faceOf r})
  -- Apply the edge bound to the graph spanned by `S` and the outer vertices.
  have hle : M.multigraph.induce (T ∪ B) ≤ M.multigraph := Graph.induce_le (by simp)
  have : (M.multigraph.induce (T ∪ B)).Simple := Graph.Simple.anti hle
  have hB : B.ncard = 3 := hsimple.ncard_boundaryVertices.trans hr
  have hF : F.ncard = 3 := (hsimple.ncard_image_edgeOf (by omega)).trans hr
  have hTB : (T \ B).ncard + 3 = (T ∪ B).ncard := by rw [← hB, ncard_sdiff_add_ncard]
  have hbound := hM.ncard_edgeSet_add_six_le hle (by rw [Graph.vertexSet_induce]; omega)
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
  have := h.simple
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
    ⟨hE, fun S ↦ (h.isPlanar.card_internalEdges_innerGraph_le
      h.isSimpleBoundaryTriangulation.faceDegree_root S).trans_eq (hsum S).symm⟩
  exact ⟨o, fun v hv ↦ by rw [ho, ite_eq_left hv], fun v hv ↦ by rw [ho, ite_eq_right hv]⟩

/-- **Every simple triangulation has exactly one 3-orientation without a counterclockwise
cycle.** The outer face, which defines the sides of a cycle, is the face of `r`. -/
theorem IsSimpleTriangulation.existsUnique_isThreeOrientation_and_not_hasCounterclockwiseCycle
    [Finite D] [Fintype E(M.innerGraph r)] (h : M.IsSimpleTriangulation r) :
    ∃! o : (M.innerGraph r).Orientation,
      M.IsThreeOrientation r o ∧ ¬ M.HasCounterclockwiseCycle r o := by
  have := h.simple
  have : (M.innerGraph r).Simple := Graph.Simple.anti (M.innerGraph_le r)
  obtain ⟨o₀, ho₀⟩ := h.exists_isThreeOrientation
  simp only [ho₀.isThreeOrientation_iff_outdegree_eq]
  exact h.isPlanar.existsUnique_outdegree_eq_and_not_hasCounterclockwiseCycle
    (M.innerGraph_le r) r o₀

end CombinatorialMap

end TauCeti
