/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Graph.Delete
public import TauCeti.Combinatorics.CombinatorialMap.LocallyFinite
public import TauCeti.Combinatorics.CombinatorialMap.Mirror
import TauCeti.Combinatorics.CombinatorialMap.Connectivity
import TauCeti.GroupTheory.Perm.Cycle.Invariant
import TauCeti.GroupTheory.Perm.Cycle.PeriodicOrbit
import TauCeti.GroupTheory.Perm.ComputedCycleType

/-!
# Triangulations of a polygon with simple boundary

A face of a combinatorial map has a *simple boundary* when its darts start at pairwise distinct
vertices, so that the boundary walk of the face visits no vertex twice. A *simple face of degree
`p`* is a face of positive finite degree `p` with a simple boundary. An infinite face, whose degree
is `0` by convention, is never simple in this sense, even when its darts start at distinct vertices.

A *triangulation of the `m`-gon with simple boundary* is a map with a distinguished face, the
*hole*, which has degree `m` and a simple boundary, all of whose other faces have degree `3`. It is
rooted at a dart `r` of the hole. Loops and multiple edges are allowed. The vertices and the edges
that are not on the hole are the *inner* vertices and edges.

On locally finite maps, `TauCeti.LocallyFiniteMap.IsTriangulationOfPolygon` asks for a simple
face of positive finite degree at the root and degree `3` at every other face.

By Euler's formula, the number `m` and the number `p` of inner vertices of a planar triangulation of
the `m`-gon with simple boundary determine its numbers of cells: it has `m + p` vertices,
`2 m + 3 p - 3` edges and `m + 2 p - 2` faces besides the hole. For `m ≥ 1`
and `(m, p) ≠ (1, 0)`, Krikun's formula counts the planar ones up to the relabellings of the darts
that fix the root; its closed form is `TauCeti.krikunNumber p m`.

The definition of these triangulations does not require the map to be planar, or even connected, and
the counts of edges and faces use only that the Euler characteristic is `2`, which holds for planar
maps. They are false without this assumption.

A *simple triangulation* is a planar map without loops and multiple edges, all of whose faces are
triangles. It is rooted at a dart `r`, and the face of `r` is the *outer face*. The three vertices
and the three edges on its boundary are the *outer* vertices and edges, and the others are the
*inner* ones.

## Main definitions

* `TauCeti.CombinatorialMap.boundaryVertices`: the set of vertices on the boundary of a face.
* `TauCeti.CombinatorialMap.HasSimpleBoundary`: the darts of a face start at distinct vertices.
* `TauCeti.CombinatorialMap.IsSimpleFace`: the face of a dart is finite, of a given degree, with a
  simple boundary.
* `TauCeti.CombinatorialMap.innerGraph`: the graph of the edges that are not on the boundary of the
  face of a dart.
* `TauCeti.CombinatorialMap.IsSimpleBoundaryTriangulation`: the triangulations of the `m`-gon with
  simple boundary, rooted at a dart of the hole.
* `TauCeti.CombinatorialMap.IsSimpleTriangulation`: the simple triangulations, rooted at a dart of
  the outer face.

## Main statements

* `TauCeti.CombinatorialMap.hasSimpleBoundary_faceOf_iff_injOn_iterate`: a finite face of degree `m`
  has a simple boundary if and only if its darts `d, φ d, …, φ^(m - 1) d` start at distinct
  vertices.
* `TauCeti.CombinatorialMap.hasSimpleBoundary_faceOf_iff_ncard`: a finite face has a simple boundary
  if and only if it has as many vertices as its degree.
* `TauCeti.CombinatorialMap.hasSimpleBoundary_faceOf_of_faceDegree_eq_three`: in a map without
  loops, every triangle has a simple boundary.
* `TauCeti.CombinatorialMap.HasSimpleBoundary.faceOf_α_ne`,
  `TauCeti.CombinatorialMap.HasSimpleBoundary.ncard_image_edgeOf`: if a face with a simple boundary
  does not have degree `2`, then it lies on one side only of each edge on its boundary, and it has
  as many edges as its degree.
* `TauCeti.CombinatorialMap.HasSimpleBoundary.faceOf_α_eq_iff_offFace_eq_empty`: in a connected map,
  a face with a simple boundary lies on both sides of an edge of its boundary if and only if it is
  the only face; `TauCeti.CombinatorialMap.HasSimpleBoundary.α_mem_offFace`: if it is not the only
  face, then the opposite darts of its darts are off it.
* `TauCeti.CombinatorialMap.IsConnected.forall_mem_offFace_of_invariant`: in a connected map,
  tracing along the other faces, and across the edges between them, reaches every dart off a face
  with a simple boundary, if the vertices of this face have finitely many darts.
* `TauCeti.CombinatorialMap.isSimpleFace_iff_injOn_iterate`: the face of `d` is simple of degree
  `p ≥ 1` if and only if it has degree `p` and `d, φ d, …, φ^(p - 1) d` start at distinct vertices.
* `TauCeti.CombinatorialMap.isSimpleBoundaryTriangulation_iff_isSimpleFace`: on finitely many darts,
  a map is a triangulation of the `m`-gon with simple boundary if and only if the root face is
  simple of degree `m` and all the other faces have degree `3`.
* `TauCeti.CombinatorialMap.IsSimpleBoundaryTriangulation.vertexCount_eq`,
  `TauCeti.CombinatorialMap.IsSimpleBoundaryTriangulation.edgeCount_add_three`,
  `TauCeti.CombinatorialMap.IsSimpleBoundaryTriangulation.faceCount_add_one`: the numbers of cells,
  with Euler characteristic `2` required for the edge and face counts.
* `TauCeti.LocallyFiniteMap.isTriangulationOfPolygon_iff_isSimpleBoundaryTriangulation`: a
  triangulation of the `p`-gon is a triangulation with simple boundary whose perimeter `p` is
  positive.
* `TauCeti.CombinatorialMap.hasSimpleBoundary_mirror_faceOf_iff`,
  `TauCeti.CombinatorialMap.isSimpleBoundaryTriangulation_mirror_iff`: the face of `r` in the mirror
  image has a simple boundary, or is the hole of such a triangulation, if and only if this holds for
  the face of the opposite dart `α r` in the map.
* `TauCeti.CombinatorialMap.isSimpleTriangulation_iff_forall_faceDegree_eq`: the simple
  triangulations are the planar maps without loops and multiple edges all of whose faces have degree
  `3`.
* `TauCeti.CombinatorialMap.IsSimpleBoundaryTriangulation.ncard_edgeSet_innerGraph_add_three`,
  `TauCeti.CombinatorialMap.IsSimpleTriangulation.ncard_edgeSet_innerGraph`: the number of inner
  edges.

## References

* É. Fusy, *Planar maps: bijections and applications*, AEC summer school, 2018, lecture IV,
  pp. 21–22 (the inner edges of a simple triangulation).
* M. Krikun, *Explicit enumeration of triangulations with multiple boundaries*, Electron. J.
  Combin. 14 (2007), R61, §1.
-/

open Function Set
open scoped Graph

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} (M : CombinatorialMap D)

/-! ### The vertices on the boundary of a face -/

/-- The set of vertices on the boundary of a face: the vertices at which its darts start. -/
def boundaryVertices (f : M.Face) : Set M.Vertex :=
  M.vertexOf '' (M.faceOf ⁻¹' {f})

/-- The set of vertices on the boundary of a face is the image under `vertexOf` of the set of its
darts. -/
theorem boundaryVertices_def (f : M.Face) :
    M.boundaryVertices f = M.vertexOf '' (M.faceOf ⁻¹' {f}) := (rfl)

/-- A vertex is on the boundary of a face iff a dart of the face starts at it. -/
@[simp]
theorem mem_boundaryVertices {f : M.Face} {v : M.Vertex} :
    v ∈ M.boundaryVertices f ↔ ∃ d, M.faceOf d = f ∧ M.vertexOf d = v := Iff.rfl

/-- The vertex of a dart is on the boundary of the face of this dart. -/
theorem vertexOf_mem_boundaryVertices (d : D) : M.vertexOf d ∈ M.boundaryVertices (M.faceOf d) :=
  M.mem_boundaryVertices.2 ⟨d, rfl, rfl⟩

/-- The vertices on the boundary of the face of `d` in the mirror image are those on the boundary of
the face of the opposite dart `α d` in the map. -/
theorem boundaryVertices_mirror_faceOf (d : D) :
    M.mirror.boundaryVertices (M.mirror.faceOf d) =
      M.mirrorVertexEquiv '' M.boundaryVertices (M.faceOf (M.α d)) := by
  ext v
  obtain ⟨x, rfl⟩ := M.mirror.vertexOf_surjective v
  rw [← mirrorVertexEquiv_vertexOf, M.mirrorVertexEquiv.injective.mem_set_image]
  simp only [mem_boundaryVertices, faceOf_mirror_eq_iff, mirrorVertexEquiv_vertexOf,
    vertexOf_mirror_eq_iff]
  -- The rotation carries the darts of the mirror face to those of the original face.
  refine M.σ.exists_congr fun y ↦ ?_
  rw [vertexOf_σ, faceOf_σ]

/-- The vertices on the boundary of a face of the transported map correspond to those on the
boundary of the original face. -/
theorem boundaryVertices_transport_faceOf {D' : Type*} (e : D ≃ D') (d : D') :
    (M.transport e).boundaryVertices ((M.transport e).faceOf d) =
      M.transportVertexEquiv e '' M.boundaryVertices (M.faceOf (e.symm d)) := by
  ext v
  obtain ⟨x, rfl⟩ := (M.transport e).vertexOf_surjective v
  obtain ⟨x, rfl⟩ := e.surjective x
  rw [← transportVertexEquiv_vertexOf, (M.transportVertexEquiv e).injective.mem_set_image]
  simp only [mem_boundaryVertices, faceOf_transport_eq_iff, transportVertexEquiv_vertexOf,
    vertexOf_transport_eq_iff, Equiv.symm_apply_apply]
  exact e.symm.exists_congr fun _ ↦ Iff.rfl

/-! ### Faces with a simple boundary -/

/-- A face has a *simple boundary* when its darts start at pairwise distinct vertices. For a finite
face this means that its boundary walk visits no vertex twice, see
`TauCeti.CombinatorialMap.hasSimpleBoundary_faceOf_iff_injOn_iterate`. The only face of the single
edge, of degree `2`, has a simple boundary. -/
def HasSimpleBoundary (f : M.Face) : Prop :=
  InjOn M.vertexOf (M.faceOf ⁻¹' {f})

/-- A face has a simple boundary iff `vertexOf` is injective on the set of its darts. -/
theorem hasSimpleBoundary_iff_injOn {f : M.Face} :
    M.HasSimpleBoundary f ↔ InjOn M.vertexOf (M.faceOf ⁻¹' {f}) := (Iff.rfl)

/-- A face has a simple boundary iff two darts of the face with the same vertex are equal. -/
theorem hasSimpleBoundary_iff {f : M.Face} :
    M.HasSimpleBoundary f ↔
      ∀ d d', M.faceOf d = f → M.faceOf d' = f → M.vertexOf d = M.vertexOf d' → d = d' :=
  ⟨fun h _ _ hd hd' ↦ h hd hd', fun h _ hd _ hd' ↦ h _ _ hd hd'⟩

variable {M} in
/-- Two darts of a face with a simple boundary are equal iff they start at the same vertex. -/
theorem HasSimpleBoundary.vertexOf_eq_vertexOf_iff {d d' : D}
    (h : M.HasSimpleBoundary (M.faceOf d)) (hd' : M.faceOf d' = M.faceOf d) :
    M.vertexOf d = M.vertexOf d' ↔ d = d' :=
  ⟨M.hasSimpleBoundary_iff.1 h d d' rfl hd', congrArg _⟩

variable {M} in
/-- **Simple boundaries along the boundary walk.** A finite face of degree `m` has a simple boundary
iff the darts `d, φ d, …, φ^(m - 1) d` of its boundary walk start at pairwise distinct vertices. -/
theorem hasSimpleBoundary_faceOf_iff_injOn_iterate {d : D} (hd : d ∈ periodicPts M.facePerm) :
    M.HasSimpleBoundary (M.faceOf d) ↔
      InjOn (fun i ↦ M.vertexOf (M.facePerm^[i] d)) (Iio (M.faceDegree d)) := by
  have hinj : InjOn (M.facePerm^[·] d) (Iio (minimalPeriod M.facePerm d)) :=
    iterate_injOn_Iio_minimalPeriod
  rw [hasSimpleBoundary_iff_injOn, preimage_faceOf_singleton,
    ← Equiv.Perm.image_iterate_Iio_minimalPeriod hd, faceDegree_def]
  exact hinj.comp_iff.symm

variable {M} in
/-- A finite face has a simple boundary iff the number of vertices on its boundary is its degree. -/
theorem hasSimpleBoundary_faceOf_iff_ncard {d : D} (hd : d ∈ periodicPts M.facePerm) :
    M.HasSimpleBoundary (M.faceOf d) ↔
      (M.boundaryVertices (M.faceOf d)).ncard = M.faceDegree d := by
  rw [hasSimpleBoundary_iff_injOn, boundaryVertices_def, ← ncard_preimage_faceOf,
    ncard_image_iff (M.finite_preimage_faceOf hd)]

variable {M} in
/-- In a map without loops, every face of degree `3` has a simple boundary, because the edges of the
face join any two of its three vertices. -/
theorem hasSimpleBoundary_faceOf_of_faceDegree_eq_three [M.multigraph.Loopless] {d : D}
    (h : M.faceDegree d = 3) : M.HasSimpleBoundary (M.faceOf d) := by
  have hne (x : D) : M.vertexOf x ≠ M.vertexOf (M.facePerm x) := (M.isLink_edgeOf_facePerm x).ne
  have hd : minimalPeriod M.facePerm d = 3 := by rw [← faceDegree_def, h]
  have h₀ := hne d
  have h₁ := hne (M.facePerm d)
  have h₂ := hne (M.facePerm (M.facePerm d))
  have hper : M.facePerm (M.facePerm (M.facePerm d)) = d := by
    simpa [hd] using iterate_minimalPeriod (f := M.facePerm) (x := d)
  rw [hper] at h₂
  rw [hasSimpleBoundary_faceOf_iff_injOn_iterate
    (M.faceDegree_pos_iff.1 (by omega)), h]
  intro i hi j hj hij
  rw [mem_Iio] at hi hj
  interval_cases i <;> interval_cases j <;>
    simp only [iterate_zero, id_eq, iterate_succ_apply] at hij <;> grind

variable {M} in
/-- The number of vertices on a simple boundary is the degree of the face. If the face is infinite,
then both sides are `0`. -/
theorem HasSimpleBoundary.ncard_boundaryVertices {d : D} (h : M.HasSimpleBoundary (M.faceOf d)) :
    (M.boundaryVertices (M.faceOf d)).ncard = M.faceDegree d := by
  rw [boundaryVertices_def, ← ncard_preimage_faceOf]
  exact (M.hasSimpleBoundary_iff_injOn.1 h).ncard_image

variable {M} in
/-- If the face of `d` has a simple boundary and also contains the opposite dart `α d`, then `d` is
the only dart at its vertex. -/
theorem HasSimpleBoundary.σ_eq_self_of_faceOf_α_eq {d : D} (h : M.HasSimpleBoundary (M.faceOf d))
    (hα : M.faceOf (M.α d) = M.faceOf d) : M.σ d = d :=
  M.hasSimpleBoundary_iff.1 h _ _ (by rw [faceOf_σ, hα]) rfl (M.vertexOf_σ d)

variable {M} in
/-- If a face with a simple boundary of a connected map contains both darts of an edge, then the map
is this single edge: it has no other dart. -/
theorem HasSimpleBoundary.eq_or_eq_α_of_faceOf_α_eq {d : D}
    (h : M.HasSimpleBoundary (M.faceOf d)) (hM : M.IsConnected)
    (hα : M.faceOf (M.α d) = M.faceOf d) (x : D) : x = d ∨ x = M.α d :=
  have h' : M.HasSimpleBoundary (M.faceOf (M.α d)) := by rwa [hα]
  hM.eq_or_eq_α_of_σ_eq_self (h.σ_eq_self_of_faceOf_α_eq hα)
    (h'.σ_eq_self_of_faceOf_α_eq (by rw [M.α_α, hα])) x

variable {M} in
/-- In a connected map, a face with a simple boundary lies on both sides of the edge of one of its
darts iff it is the only face. The map is then a single edge, by
`TauCeti.CombinatorialMap.HasSimpleBoundary.eq_or_eq_α_of_faceOf_α_eq`. -/
theorem HasSimpleBoundary.faceOf_α_eq_iff_offFace_eq_empty {d r : D}
    (h : M.HasSimpleBoundary (M.faceOf r)) (hM : M.IsConnected) (hd : M.faceOf d = M.faceOf r) :
    M.faceOf (M.α d) = M.faceOf r ↔ M.offFace r = ∅ := by
  simp only [eq_empty_iff_forall_notMem, mem_offFace_iff_faceOf_ne, not_not]
  rw [← hd] at h ⊢
  refine ⟨fun hα x ↦ ?_, fun h ↦ h _⟩
  obtain rfl | rfl := h.eq_or_eq_α_of_faceOf_α_eq hM hα x
  exacts [rfl, hα]

variable {M} in
/-- In a connected map with a dart off a face with a simple boundary, the opposite dart of each dart
of this face is off the face. -/
theorem HasSimpleBoundary.α_mem_offFace {d r : D} (h : M.HasSimpleBoundary (M.faceOf r))
    (hM : M.IsConnected) (hne : (M.offFace r).Nonempty) (hd : d ∉ M.offFace r) :
    M.α d ∈ M.offFace r := by
  rw [mem_offFace_iff_faceOf_ne, not_not] at hd
  rw [mem_offFace_iff_faceOf_ne, ne_eq, h.faceOf_α_eq_iff_offFace_eq_empty hM hd]
  exact hne.ne_empty

variable {M} in
/-- If a face has a simple boundary and its degree is not `2`, then every edge on its boundary has a
different face on the other side. The only face of the single edge has degree `2` and lies on both
sides of the edge. -/
theorem HasSimpleBoundary.faceOf_α_ne {d : D} (h : M.HasSimpleBoundary (M.faceOf d))
    (hd : M.faceDegree d ≠ 2) : M.faceOf (M.α d) ≠ M.faceOf d := by
  intro hα
  -- The opposite dart is the next dart of the face, and the rotation fixes both.
  have hσ : M.σ d = d := h.σ_eq_self_of_faceOf_α_eq hα
  have h' : M.HasSimpleBoundary (M.faceOf (M.α d)) := by rwa [hα]
  have hφ : M.facePerm d = M.α d := by
    rw [facePerm_apply, h'.σ_eq_self_of_faceOf_α_eq (by rw [M.α_α, hα])]
  refine hd ?_
  rw [faceDegree_def, minimalPeriod_eq_prime_iff, IsFixedPt, hφ]
  exact ⟨by simp [IsPeriodicPt, IsFixedPt, hφ, hσ], M.α_free d⟩

variable {M} in
/-- The number of edges on a simple boundary is the degree of the face, if this degree is not `2`.
If the face is infinite, then both sides are `0`. The only face of the single edge has degree `2`
and one edge. -/
theorem HasSimpleBoundary.ncard_image_edgeOf {d : D} (h : M.HasSimpleBoundary (M.faceOf d))
    (hd : M.faceDegree d ≠ 2) :
    (M.edgeOf '' (M.faceOf ⁻¹' {M.faceOf d})).ncard = M.faceDegree d := by
  rw [← ncard_preimage_faceOf]
  refine InjOn.ncard_image fun x (hx : M.faceOf x = _) y (hy : M.faceOf y = _) hxy ↦ ?_
  refine ((M.edgeOf_eq_edgeOf_iff.1 hxy).resolve_right ?_).symm
  rintro rfl
  exact HasSimpleBoundary.faceOf_α_ne (hx ▸ h) (M.faceDegree_eq_of_faceOf_eq hx ▸ hd)
    (hy.trans hx.symm)

/-- The face of `d` in the mirror image has a simple boundary iff the face of the opposite dart
`α d` in the map has one. -/
@[simp]
theorem hasSimpleBoundary_mirror_faceOf_iff {d : D} :
    M.mirror.HasSimpleBoundary (M.mirror.faceOf d) ↔ M.HasSimpleBoundary (M.faceOf (M.α d)) := by
  simp only [hasSimpleBoundary_iff, faceOf_mirror_eq_iff, vertexOf_mirror_eq_iff]
  -- The rotation carries the darts of the mirror face to those of the original face.
  refine M.σ.forall_congr fun x ↦ M.σ.forall_congr fun y ↦ ?_
  simp only [faceOf_σ, vertexOf_σ, EmbeddingLike.apply_eq_iff_eq]

/-- The face of `d` in the transported map has a simple boundary iff the face of the preimage of `d`
has one. -/
@[simp]
theorem hasSimpleBoundary_transport_faceOf_iff {D' : Type*} (e : D ≃ D') {d : D'} :
    (M.transport e).HasSimpleBoundary ((M.transport e).faceOf d) ↔
      M.HasSimpleBoundary (M.faceOf (e.symm d)) := by
  simp only [hasSimpleBoundary_iff, faceOf_transport_eq_iff, vertexOf_transport_eq_iff]
  refine e.symm.forall_congr fun x ↦ e.symm.forall_congr fun y ↦ ?_
  rw [EmbeddingLike.apply_eq_iff_eq]

/-! ### Simple faces of a given degree -/

/-- The face of the dart `d` is a *simple face of degree `p`*: `p` is positive, the face has degree
`p`, and its darts start at pairwise distinct vertices. An infinite face, which has degree `0`, is
not a simple face of any degree. -/
@[mk_iff]
structure IsSimpleFace (d : D) (p : ℕ) : Prop where
  /-- The degree is positive, so the face is finite. -/
  pos : 0 < p
  /-- The face of `d` has degree `p`. -/
  faceDegree_eq : M.faceDegree d = p
  /-- The boundary of the face of `d` is simple. -/
  hasSimpleBoundary : M.HasSimpleBoundary (M.faceOf d)

variable {M} in
/-- No face is simple of degree `0`. -/
@[simp]
theorem not_isSimpleFace_zero {d : D} : ¬ M.IsSimpleFace d 0 := fun h ↦ h.pos.false

variable {M} in
/-- A dart of a simple face is a periodic point of the face permutation. -/
theorem IsSimpleFace.mem_periodicPts {d : D} {p : ℕ} (h : M.IsSimpleFace d p) :
    d ∈ periodicPts M.facePerm :=
  M.faceDegree_pos_iff.1 (h.faceDegree_eq.symm ▸ h.pos)

variable {M} in
/-- A simple face of degree `p` has `p` vertices on its boundary. -/
theorem IsSimpleFace.ncard_boundaryVertices {d : D} {p : ℕ} (h : M.IsSimpleFace d p) :
    (M.boundaryVertices (M.faceOf d)).ncard = p :=
  h.hasSimpleBoundary.ncard_boundaryVertices.trans h.faceDegree_eq

variable {M} in
/-- Being a simple face of degree `p` depends only on the face, not on the dart chosen in it. -/
theorem isSimpleFace_congr {d d' : D} {p : ℕ} (h : M.faceOf d = M.faceOf d') :
    M.IsSimpleFace d p ↔ M.IsSimpleFace d' p := by
  simp only [isSimpleFace_iff, h, M.faceDegree_eq_of_faceOf_eq h]

variable {M} in
/-- **Simple faces along the boundary walk.** The face of `d` is simple of degree `p` iff `p` is
positive, the face has degree `p`, and the darts `d, φ d, …, φ^(p - 1) d` start at pairwise distinct
vertices. -/
theorem isSimpleFace_iff_injOn_iterate {d : D} {p : ℕ} :
    M.IsSimpleFace d p ↔ 0 < p ∧ M.faceDegree d = p ∧
      InjOn (fun i ↦ M.vertexOf (M.facePerm^[i] d)) (Iio p) := by
  rw [isSimpleFace_iff]
  refine and_congr_right fun hp ↦ and_congr_right fun hd ↦ ?_
  subst hd
  exact hasSimpleBoundary_faceOf_iff_injOn_iterate (M.faceDegree_pos_iff.1 hp)

variable {M} in
/-- A face of degree `1` is simple. -/
@[simp]
theorem isSimpleFace_one_iff {d : D} : M.IsSimpleFace d 1 ↔ M.faceDegree d = 1 := by
  simp [isSimpleFace_iff_injOn_iterate]

/-- The face of `d` in the mirror image is simple of degree `p` iff the face of the opposite dart
`α d` in the map is. -/
@[simp]
theorem isSimpleFace_mirror_iff {d : D} {p : ℕ} :
    M.mirror.IsSimpleFace d p ↔ M.IsSimpleFace (M.α d) p := by
  simp only [isSimpleFace_iff, faceDegree_mirror, hasSimpleBoundary_mirror_faceOf_iff]

/-- The face of `d` in the transported map is simple of degree `p` iff the face of the preimage of
`d` is. -/
@[simp]
theorem isSimpleFace_transport_iff {D' : Type*} (e : D ≃ D') {d : D'} {p : ℕ} :
    (M.transport e).IsSimpleFace d p ↔ M.IsSimpleFace (e.symm d) p := by
  simp only [isSimpleFace_iff, faceDegree_transport, hasSimpleBoundary_transport_faceOf_iff]

/-! ### Tracing a map off a simple face -/

variable {M} in
/-- Let the face of `η` have a simple boundary, and let `q` be a property of the darts that is
invariant under the steps of the rotation that arrive off this face. Around a vertex with finitely
many darts at most one step arrives on the face, so `q` is invariant under this step as well. -/
private theorem HasSimpleBoundary.apply_σ_iff_of_forall_mem_offFace {η : D}
    (hη : M.HasSimpleBoundary (M.faceOf η)) {q : D → Prop}
    (hq : ∀ d, M.σ d ∈ M.offFace η → (q (M.σ d) ↔ q d)) {d : D} (hd : M.σ d ∉ M.offFace η)
    (hfin : M.σ d ∈ periodicPts M.σ) : q (M.σ d) ↔ q d := by
  have : Finite {x | M.σ.SameCycle (M.σ d) x} :=
    Equiv.Perm.finite_setOf_sameCycle_of_mem_periodicPts hfin
  have hself : M.σ.SameCycle (M.σ d) d := Equiv.Perm.sameCycle_apply_left.2 (.refl _ _)
  let τ : Equiv.Perm {x | M.σ.SameCycle (M.σ d) x} :=
    M.σ.subtypePerm fun _ ↦ Equiv.Perm.sameCycle_apply_right
  have hτ : τ.SameCycle ⟨M.σ d, .refl _ _⟩ ⟨d, hself⟩ := Equiv.Perm.sameCycle_subtypePerm.2 hself
  refine iff_of_eq (Equiv.Perm.SameCycle.apply_eq_of_forall_ne_apply_eq (σ := τ)
    (f := fun x ↦ q x.val) hτ fun z hz ↦ propext (hq z ?_))
  by_contra hz'
  have hv : M.vertexOf (M.σ z) = M.vertexOf (M.σ d) := by
    rw [vertexOf_σ, M.vertexOf_eq_vertexOf_iff]
    exact z.property.symm
  rw [mem_offFace_iff_faceOf_ne, not_not] at hd hz'
  exact hz (Subtype.ext (M.σ.injective (M.hasSimpleBoundary_iff.1 hη _ _ hz' hd hv)))

variable {M} in
/-- **Tracing a connected map off a face with a simple boundary.** Suppose that each dart of the
face of `η` has finitely many darts at its vertex. If a property of the darts off this face is
invariant under the face permutation, and under the edge involution wherever the opposite dart is
also off the face, and if it holds for one of these darts, then it holds for all of them. -/
theorem IsConnected.forall_mem_offFace_of_invariant (hM : M.IsConnected) {η : D}
    (hη : M.HasSimpleBoundary (M.faceOf η))
    (hfin : ∀ d, M.facePerm.SameCycle η d → d ∈ periodicPts M.σ) {p : D → Prop}
    (hφ : ∀ d ∈ M.offFace η, p (M.facePerm d) ↔ p d)
    (hα : ∀ d ∈ M.offFace η, M.α d ∈ M.offFace η → (p (M.α d) ↔ p d))
    {ρ : D} (hρ : ρ ∈ M.offFace η) (hp : p ρ) : ∀ d ∈ M.offFace η, p d := by
  classical
  have hgenuine {d : D} (hd : d ∉ M.offFace η) : M.α d ∈ M.offFace η :=
    hη.α_mem_offFace hM ⟨ρ, hρ⟩ hd
  have hσmem {d : D} : M.σ d ∈ M.offFace η ↔ M.α d ∈ M.offFace η := by
    rw [mem_offFace_iff_faceOf_ne, faceOf_σ, mem_offFace_iff_faceOf_ne]
  have hσ {d : D} (hd : d ∈ M.offFace η) (hd' : M.α d ∈ M.offFace η) : p (M.σ d) ↔ p d := by
    rw [← hα d hd hd', ← hφ _ hd', facePerm_apply, α_α]
  -- Read the property at a dart of the face on the next dart around the vertex.
  let q (d : D) : Prop := if d ∈ M.offFace η then p d else p (M.σ d)
  have hq {d : D} (hd : d ∈ M.offFace η) : q d ↔ p d := by simp only [q, ite_eq_left hd]
  have hq' {d : D} (hd : d ∉ M.offFace η) : q d ↔ p (M.σ d) := by simp only [q, ite_eq_right hd]
  have hqσ (d : D) (h : M.σ d ∈ M.offFace η) : q (M.σ d) ↔ q d := by
    by_cases hd : d ∈ M.offFace η
    · rw [hq h, hq hd, hσ hd (hσmem.1 h)]
    · rw [hq h, hq' hd]
  have hqα (d : D) : q (M.α d) ↔ q d := by
    by_cases hd : d ∈ M.offFace η
    · by_cases hd' : M.α d ∈ M.offFace η
      · rw [hq hd', hq hd, hα d hd hd']
      · rw [hq' hd', hq hd, ← facePerm_apply, hφ d hd]
    · rw [hq (hgenuine hd), hq' hd, ← hφ _ (hgenuine hd), facePerm_apply, α_α]
  have hqσ' (d : D) : q (M.σ d) ↔ q d := by
    by_cases hd : M.σ d ∈ M.offFace η
    · exact hqσ d hd
    · exact hη.apply_σ_iff_of_forall_mem_offFace hqσ hd
        (hfin _ (by rwa [mem_offFace, not_not] at hd))
  exact fun d hd ↦ (hq hd).1 ((M.isConnected_iff_forall_invariant.1 hM).2 q hqσ' hqα ρ d
    ((hq hρ).2 hp))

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

/-! ### Triangulations of a polygon -/

/-- The *triangulations of the `m`-gon with simple boundary*, rooted at a dart `r` of the hole: the
face of `r`, called the *hole*, has degree `m` and a simple boundary, and every other face has
degree `3`. Loops and multiple edges are allowed. The map need not be planar or connected. For
`m = 0` the hole is an infinite face, which does not occur on finitely many darts. -/
@[mk_iff]
structure IsSimpleBoundaryTriangulation (r : D) (m : ℕ) : Prop where
  /-- The hole has degree `m`. -/
  faceDegree_root : M.faceDegree r = m
  /-- The faces other than the hole are triangles. -/
  faceDegree_eq_three : ∀ d, M.faceOf d ≠ M.faceOf r → M.faceDegree d = 3
  /-- The boundary of the hole is simple. -/
  hasSimpleBoundary : M.HasSimpleBoundary (M.faceOf r)

variable {M} {r : D} {m : ℕ}

/-- A map on finitely many darts is a triangulation of the `m`-gon with simple boundary, rooted at
`r`, iff the cycle of `r` under the face permutation has length `m`, all the other cycles of the
face permutation have length `3`, and no two darts of the cycle of `r` lie in one cycle of the
rotation. On explicit maps this condition can be decided by computation. -/
theorem isSimpleBoundaryTriangulation_iff_sameCycle [Fintype D] [DecidableEq D] :
    M.IsSimpleBoundaryTriangulation r m ↔ M.facePerm.cycleLenOf r = m ∧
      (∀ d, ¬ M.facePerm.SameCycle d r → M.facePerm.cycleLenOf d = 3) ∧
      ∀ d d', M.facePerm.SameCycle d r → M.facePerm.SameCycle d' r → M.σ.SameCycle d d' →
        d = d' := by
  simp only [isSimpleBoundaryTriangulation_iff, hasSimpleBoundary_iff, faceDegree_def, ne_eq,
    faceOf_eq_faceOf_iff, vertexOf_eq_vertexOf_iff, Equiv.Perm.cycleLenOf_eq_minimalPeriod]

/-- For `m ≥ 1`, a map is a triangulation of the `m`-gon with simple boundary, rooted at `r`, iff
the face of `r` is simple of degree `m` and every other face has degree `3`. For `m = 0` the hole of
such a triangulation is an infinite face, which is not a simple face. -/
theorem isSimpleBoundaryTriangulation_iff_isSimpleFace_of_pos (hm : 0 < m) :
    M.IsSimpleBoundaryTriangulation r m ↔
      M.IsSimpleFace r m ∧ ∀ d, M.faceOf d ≠ M.faceOf r → M.faceDegree d = 3 := by
  rw [isSimpleBoundaryTriangulation_iff, isSimpleFace_iff]
  tauto

/-- **Triangulations of a polygon and simple faces.** A map on finitely many darts is a
triangulation of the `m`-gon with simple boundary, rooted at `r`, iff the face of `r` is simple of
degree `m` and every other face has degree `3`. -/
theorem isSimpleBoundaryTriangulation_iff_isSimpleFace [Finite D] :
    M.IsSimpleBoundaryTriangulation r m ↔
      M.IsSimpleFace r m ∧ ∀ d, M.faceOf d ≠ M.faceOf r → M.faceDegree d = 3 := by
  rcases m.eq_zero_or_pos with rfl | hm
  · have hr := (M.faceDegree_pos_iff.2 (M.facePerm.injective.mem_periodicPts r)).ne'
    exact iff_of_false (fun h ↦ hr h.faceDegree_root) fun h ↦ hr h.1.faceDegree_eq
  · exact isSimpleBoundaryTriangulation_iff_isSimpleFace_of_pos hm

/-- On finitely many darts every face is finite, so there is no triangulation of the `0`-gon. -/
@[simp]
theorem not_isSimpleBoundaryTriangulation_zero [Finite D] :
    ¬ M.IsSimpleBoundaryTriangulation r 0 := fun h ↦
  not_isSimpleFace_zero (isSimpleBoundaryTriangulation_iff_isSimpleFace.1 h).1

/-- A triangulation of the `m`-gon with simple boundary can be rooted at any dart of the hole. -/
theorem isSimpleBoundaryTriangulation_congr {r' : D} (h : M.faceOf r = M.faceOf r') :
    M.IsSimpleBoundaryTriangulation r m ↔ M.IsSimpleBoundaryTriangulation r' m := by
  simp only [isSimpleBoundaryTriangulation_iff, h, M.faceDegree_eq_of_faceOf_eq h]

variable (M) in
/-- The mirror image rooted at `r` is a triangulation of the `m`-gon with simple boundary iff the
map rooted at the opposite dart `α r` is one. -/
@[simp]
theorem isSimpleBoundaryTriangulation_mirror_iff :
    M.mirror.IsSimpleBoundaryTriangulation r m ↔ M.IsSimpleBoundaryTriangulation (M.α r) m := by
  simp only [isSimpleBoundaryTriangulation_iff, faceDegree_mirror, ne_eq, faceOf_mirror_eq_iff,
    hasSimpleBoundary_mirror_faceOf_iff]
  exact and_congr_right' (and_congr_left' (M.α.forall_congr fun d ↦ Iff.rfl))

variable (M) in
/-- The transported map rooted at `r` is a triangulation of the `m`-gon with simple boundary iff the
map rooted at the preimage of `r` is one. -/
@[simp]
theorem isSimpleBoundaryTriangulation_transport_iff {D' : Type*} (e : D ≃ D') {r : D'} :
    (M.transport e).IsSimpleBoundaryTriangulation r m ↔
      M.IsSimpleBoundaryTriangulation (e.symm r) m := by
  simp only [isSimpleBoundaryTriangulation_iff, faceDegree_transport, ne_eq,
    faceOf_transport_eq_iff, hasSimpleBoundary_transport_faceOf_iff]
  exact and_congr_right' (and_congr_left' (e.symm.forall_congr fun d ↦ Iff.rfl))

namespace IsSimpleBoundaryTriangulation

/-- The hole of a triangulation of the `m`-gon with simple boundary has `m` vertices. For
`m = 0` the hole is infinite, and the natural cardinality of its set of vertices is `0`. -/
theorem ncard_boundaryVertices (h : M.IsSimpleBoundaryTriangulation r m) :
    (M.boundaryVertices (M.faceOf r)).ncard = m :=
  h.hasSimpleBoundary.ncard_boundaryVertices.trans h.faceDegree_root

/-- Every face of a triangulation of the `3`-gon with simple boundary has degree three,
including the root face. -/
theorem forall_faceDegree_eq_three (h : M.IsSimpleBoundaryTriangulation r 3) (d : D) :
    M.faceDegree d = 3 := by
  by_cases hd : M.faceOf d = M.faceOf r
  · exact (M.faceDegree_eq_of_faceOf_eq hd).trans h.faceDegree_root
  · exact h.faceDegree_eq_three d hd

/-- A triangulation of the `m`-gon with simple boundary that has finitely many vertices, `p` of them
inner, has `m + p` vertices. The map need not be planar. -/
theorem vertexCount_eq [Finite M.Vertex] (h : M.IsSimpleBoundaryTriangulation r m) :
    M.vertexCount = m + (M.boundaryVertices (M.faceOf r))ᶜ.ncard := by
  rw [← natCard_vertex, ← ncard_add_ncard_compl (M.boundaryVertices (M.faceOf r)),
    h.ncard_boundaryVertices]

variable [Finite D]

/-- **The number of edges of a triangulation of a polygon.** A triangulation of the `m`-gon with
simple boundary, `p` inner vertices and Euler characteristic `2`, for instance a planar one, has
`2 m + 3 p - 3` edges. -/
theorem edgeCount_add_three (h : M.IsSimpleBoundaryTriangulation r m) (hχ : M.eulerChar = 2) :
    M.edgeCount + 3 = 2 * m + 3 * (M.boundaryVertices (M.faceOf r))ᶜ.ncard := by
  have hE := M.edgeCount_add_faceDegree_add_three hχ h.faceDegree_eq_three
  rw [h.faceDegree_root, h.vertexCount_eq] at hE
  omega

/-- **The number of triangles of a triangulation of a polygon.** A triangulation of the
`m`-gon with simple boundary, `p` inner vertices and Euler characteristic `2`, for instance a planar
one, has `m + 2 p - 1` faces: the hole and `m + 2 p - 2` triangles. -/
theorem faceCount_add_one (h : M.IsSimpleBoundaryTriangulation r m) (hχ : M.eulerChar = 2) :
    M.faceCount + 1 = m + 2 * (M.boundaryVertices (M.faceOf r))ᶜ.ncard := by
  have hE := h.edgeCount_add_three hχ
  have hV := h.vertexCount_eq
  rw [M.eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount] at hχ
  omega

/-- A triangulation of the `1`-gon with simple boundary and Euler characteristic `2`, for instance a
planar one, has an inner vertex. -/
theorem nonempty_compl_boundaryVertices (h : M.IsSimpleBoundaryTriangulation r 1)
    (hχ : M.eulerChar = 2) : (M.boundaryVertices (M.faceOf r))ᶜ.Nonempty := by
  have hE := h.edgeCount_add_three hχ
  exact nonempty_of_ncard_ne_zero (by omega)

end IsSimpleBoundaryTriangulation

/-- **The number of inner edges of a triangulation of a polygon.** A triangulation of the
`m`-gon with simple boundary, `p` inner vertices and Euler characteristic `2`, for instance a planar
one, has `m + 3 p - 3` inner edges, if `m ≠ 2`. The single edge is a triangulation of the `2`-gon
and has no inner edge. -/
theorem IsSimpleBoundaryTriangulation.ncard_edgeSet_innerGraph_add_three [Finite D]
    (h : M.IsSimpleBoundaryTriangulation r m) (hχ : M.eulerChar = 2) (hm : m ≠ 2) :
    E(M.innerGraph r).ncard + 3 = m + 3 * (M.boundaryVertices (M.faceOf r))ᶜ.ncard := by
  have hE := h.edgeCount_add_three hχ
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
  exact ⟨fun h ↦ ⟨h.isPlanar, h.simple, h.isSimpleBoundaryTriangulation.forall_faceDegree_eq_three⟩,
    fun ⟨hM, hs, h⟩ ↦
    ⟨hM, hs, h r, fun d _ ↦ h d, hasSimpleBoundary_faceOf_of_faceDegree_eq_three (h r)⟩⟩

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
  have := h.isSimpleBoundaryTriangulation.ncard_edgeSet_innerGraph_add_three
    h.isPlanar.eulerChar_eq_two (by decide)
  omega

end CombinatorialMap

namespace LocallyFiniteMap

variable {D : Type*} {M : LocallyFiniteMap D} {ρ : D} {p : ℕ}

/-- In a triangulation of the `p`-gon, the face of the root dart `ρ` is simple of degree `p`
and every other face has degree `3`. Loops and multiple edges are allowed. The boundary has
positive finite degree even when the map has infinitely many darts. Planarity and connectedness
are separate conditions. -/
def IsTriangulationOfPolygon (M : LocallyFiniteMap D) (ρ : D) (p : ℕ) : Prop :=
  M.IsSimpleFace ρ p ∧ ∀ d, M.faceOf d ≠ M.faceOf ρ → M.faceDegree d = 3

/-- A polygon triangulation has a simple root face of the specified degree and triangular
nonroot faces. -/
theorem isTriangulationOfPolygon_iff :
    M.IsTriangulationOfPolygon ρ p ↔
      M.IsSimpleFace ρ p ∧ ∀ d, M.faceOf d ≠ M.faceOf ρ → M.faceDegree d = 3 :=
  Iff.rfl

/-- A triangulation of the `p`-gon is a triangulation with simple boundary whose perimeter `p` is
positive. Without `0 < p`, the hole of a triangulation with simple boundary can be infinite. -/
theorem isTriangulationOfPolygon_iff_isSimpleBoundaryTriangulation :
    M.IsTriangulationOfPolygon ρ p ↔ 0 < p ∧ M.IsSimpleBoundaryTriangulation ρ p := by
  rw [isTriangulationOfPolygon_iff]
  exact ⟨fun h ↦ ⟨h.1.pos,
      (CombinatorialMap.isSimpleBoundaryTriangulation_iff_isSimpleFace_of_pos h.1.pos).2 h⟩,
    fun h ↦ (CombinatorialMap.isSimpleBoundaryTriangulation_iff_isSimpleFace_of_pos h.1).1 h.2⟩

namespace IsTriangulationOfPolygon

/-- The root face of a triangulation of the `p`-gon is simple of degree `p`. -/
theorem isSimpleFace (h : M.IsTriangulationOfPolygon ρ p) : M.IsSimpleFace ρ p :=
  (isTriangulationOfPolygon_iff.1 h).1

/-- A triangulation of the `p`-gon is a triangulation with simple boundary. -/
theorem isSimpleBoundaryTriangulation (h : M.IsTriangulationOfPolygon ρ p) :
    M.IsSimpleBoundaryTriangulation ρ p :=
  (isTriangulationOfPolygon_iff_isSimpleBoundaryTriangulation.1 h).2

end IsTriangulationOfPolygon

/-- A triangulation of the `p`-gon can be rooted at any dart of its root face. -/
theorem isTriangulationOfPolygon_congr {ρ' : D} (h : M.faceOf ρ = M.faceOf ρ') :
    M.IsTriangulationOfPolygon ρ p ↔ M.IsTriangulationOfPolygon ρ' p := by
  simp only [isTriangulationOfPolygon_iff_isSimpleBoundaryTriangulation,
    CombinatorialMap.isSimpleBoundaryTriangulation_congr h]

/-- A locally finite triangulation of a polygon has positive perimeter. -/
@[simp]
theorem not_isTriangulationOfPolygon_zero : ¬ M.IsTriangulationOfPolygon ρ 0 :=
  fun h ↦ h.isSimpleFace.pos.false

end LocallyFiniteMap

/-- On a finite dart type the locally finite and simple-boundary definitions of a polygon
triangulation agree. -/
@[simp]
theorem CombinatorialMap.isTriangulationOfPolygon_toLocallyFiniteMap_iff {D : Type*} [Finite D]
    (M : CombinatorialMap D) (ρ : D) (p : ℕ) :
    M.toLocallyFiniteMap.IsTriangulationOfPolygon ρ p ↔ M.IsSimpleBoundaryTriangulation ρ p := by
  rw [LocallyFiniteMap.isTriangulationOfPolygon_iff, toCombinatorialMap_toLocallyFiniteMap]
  exact isSimpleBoundaryTriangulation_iff_isSimpleFace.symm

end TauCeti
