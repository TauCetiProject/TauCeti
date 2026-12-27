/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Mirror
public import TauCeti.Combinatorics.CombinatorialMap.Relabelling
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
rooted at a dart `r` of the hole. Loops and multiple edges are allowed. The vertices that are not on
the hole are the *inner* vertices.

By Euler's formula, the number `m` and the number `p` of inner vertices of a planar triangulation of
the `m`-gon with simple boundary determine its numbers of cells: it has `m + p` vertices,
`2 m + 3 p - 3` edges and `m + 2 p - 2` faces besides the hole. For `m ≥ 1`
and `(m, p) ≠ (1, 0)`, Krikun's formula counts the planar ones up to the relabellings of the darts
that fix the root; its closed form is `TauCeti.krikunNumber p m`.

The definitions do not require the map to be planar, or even connected, and the counts of edges and
faces are false without this assumption.

## Main definitions

* `TauCeti.CombinatorialMap.boundaryVertices`: the set of vertices on the boundary of a face.
* `TauCeti.CombinatorialMap.HasSimpleBoundary`: the darts of a face start at distinct vertices.
* `TauCeti.CombinatorialMap.IsSimpleFace`: the face of a dart is finite, of a given degree, with a
  simple boundary.
* `TauCeti.CombinatorialMap.IsSimpleBoundaryTriangulation`: the triangulations of the `m`-gon with
  simple boundary, rooted at a dart of the hole.

## Main statements

* `TauCeti.CombinatorialMap.hasSimpleBoundary_faceOf_iff_injOn_iterate`: a finite face of degree `m`
  has a simple boundary if and only if its darts `d, φ d, …, φ^(m - 1) d` start at distinct
  vertices.
* `TauCeti.CombinatorialMap.hasSimpleBoundary_faceOf_iff_ncard`: a finite face has a simple boundary
  if and only if it has as many vertices as its degree.
* `TauCeti.CombinatorialMap.isSimpleFace_iff_injOn_iterate`: the face of `d` is simple of degree
  `p ≥ 1` if and only if it has degree `p` and `d, φ d, …, φ^(p - 1) d` start at distinct vertices.
* `TauCeti.CombinatorialMap.isSimpleBoundaryTriangulation_iff_isSimpleFace`: on finitely many darts,
  a map is a triangulation of the `m`-gon with simple boundary if and only if the root face is
  simple of degree `m` and all the other faces have degree `3`.
* `TauCeti.CombinatorialMap.IsSimpleBoundaryTriangulation.vertexCount_eq`,
  `TauCeti.CombinatorialMap.IsSimpleBoundaryTriangulation.edgeCount_add_three`,
  `TauCeti.CombinatorialMap.IsSimpleBoundaryTriangulation.faceCount_add_one`: the numbers of cells.
* `TauCeti.CombinatorialMap.hasSimpleBoundary_mirror_faceOf_iff`,
  `TauCeti.CombinatorialMap.isSimpleBoundaryTriangulation_mirror_iff`: the face of `r` in the mirror
  image has a simple boundary, or is the hole of such a triangulation, if and only if this holds for
  the face of the opposite dart `α r` in the map.

## References

* M. Krikun, *Explicit enumeration of triangulations with multiple boundaries*, Electron. J.
  Combin. 14 (2007), R61, §1.
-/

open Function Set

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
/-- The number of vertices on a simple boundary is the degree of the face. If the face is infinite,
then both sides are `0`. -/
theorem HasSimpleBoundary.ncard_boundaryVertices {d : D} (h : M.HasSimpleBoundary (M.faceOf d)) :
    (M.boundaryVertices (M.faceOf d)).ncard = M.faceDegree d := by
  rw [boundaryVertices_def, ← ncard_preimage_faceOf]
  exact (M.hasSimpleBoundary_iff_injOn.1 h).ncard_image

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

/-- A triangulation of the `m`-gon with simple boundary that has finitely many vertices, `p` of them
inner, has `m + p` vertices. The map need not be planar. -/
theorem vertexCount_eq [Finite M.Vertex] (h : M.IsSimpleBoundaryTriangulation r m) :
    M.vertexCount = m + (M.boundaryVertices (M.faceOf r))ᶜ.ncard := by
  rw [← natCard_vertex, ← ncard_add_ncard_compl (M.boundaryVertices (M.faceOf r)),
    h.ncard_boundaryVertices]

variable [Finite D]

/-- **The number of edges of a triangulation of a polygon.** A planar triangulation of the `m`-gon
with simple boundary and `p` inner vertices has `2 m + 3 p - 3` edges. -/
theorem edgeCount_add_three (h : M.IsSimpleBoundaryTriangulation r m) (hM : M.IsPlanar) :
    M.edgeCount + 3 = 2 * m + 3 * (M.boundaryVertices (M.faceOf r))ᶜ.ncard := by
  have hF := faceDegree_add_mul_faceCount h.faceDegree_eq_three
  have hV := h.vertexCount_eq
  have hχ := hM.vertexCount_sub_edgeCount_add_faceCount
  rw [h.faceDegree_root] at hF
  omega

/-- **The number of triangles of a triangulation of a polygon.** A planar triangulation of the
`m`-gon with simple boundary and `p` inner vertices has `m + 2 p - 1` faces: the hole and
`m + 2 p - 2` triangles. -/
theorem faceCount_add_one (h : M.IsSimpleBoundaryTriangulation r m) (hM : M.IsPlanar) :
    M.faceCount + 1 = m + 2 * (M.boundaryVertices (M.faceOf r))ᶜ.ncard := by
  have hE := h.edgeCount_add_three hM
  have hV := h.vertexCount_eq
  have hχ := hM.vertexCount_sub_edgeCount_add_faceCount
  omega

/-- A planar triangulation of the `1`-gon with simple boundary has an inner vertex. -/
theorem nonempty_compl_boundaryVertices (h : M.IsSimpleBoundaryTriangulation r 1)
    (hM : M.IsPlanar) : (M.boundaryVertices (M.faceOf r))ᶜ.Nonempty := by
  have hE := h.edgeCount_add_three hM
  exact nonempty_of_ncard_ne_zero (by omega)

end IsSimpleBoundaryTriangulation

end CombinatorialMap

end TauCeti
