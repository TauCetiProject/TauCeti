/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.SimpleBoundary
public import TauCeti.Dynamics.Ergodic.InducedMap
public import TauCeti.Examples.Combinatorics.CombinatorialMap.ContourMap
public import TauCeti.Examples.Combinatorics.CombinatorialMap.SmallMaps
import TauCeti.Combinatorics.PermutationTriple.Decidable

/-!
# Examples of triangulations of a polygon with simple boundary

* The single edge is the triangulation of the `2`-gon without triangles.
* The path of two edges has one face, of degree `4`, which visits the middle vertex twice: its
  boundary is not simple.
* A loop around an edge with a free end is a triangulation of the `1`-gon with one inner vertex.
* The triangle has no inner vertex, three edges and one face besides the hole. The submap on the two
  edges at a vertex is the path of two edges: the first return of the rotation to their darts
  exchanges the two darts at this vertex and fixes the other two darts.
* Two disjoint triangles, one of whose four faces is the hole, satisfy the definition with `m = 3`
  and three inner vertices, but have `6` edges and not `2 m + 3 p - 3 = 12`: the count of edges
  needs Euler characteristic `2`, and here it is `4`.
* A square split along a diagonal is a triangulation of the `4`-gon. Its mirror image with the same
  root has a triangle as root face; with the opposite root it is again a triangulation of the
  `4`-gon.
-/

public section

namespace TauCeti.Examples.SimpleBoundaryMap

open Equiv TauCeti.CombinatorialMap TauCeti.Examples.ContourMap TauCeti.Examples.SmallMaps

/-! ### The single edge and the path of two edges -/

/-- The single edge is a triangulation of the `2`-gon with simple boundary. -/
theorem isSimpleBoundaryTriangulation_singleEdge :
    singleEdge.IsSimpleBoundaryTriangulation 0 2 := by
  rw [isSimpleBoundaryTriangulation_iff_sameCycle, facePerm_def]
  decide +kernel

-- The only face of the path of two edges visits the middle vertex twice.
example : ¬ cherry.HasSimpleBoundary (cherry.faceOf 0) := by
  intro h
  have hface : cherry.faceOf 2 = cherry.faceOf 0 := by
    rw [faceOf_eq_faceOf_iff, isContourMap_cherry.facePerm_eq]
    decide
  have hvertex : cherry.vertexOf 0 = cherry.vertexOf 2 :=
    isContourMap_cherry.vertexOf_eq_vertexOf_iff.2 (by simp [PlaneTree.contourAddr_def])
  simpa using (h.vertexOf_eq_vertexOf_iff hface).1 hvertex

/-! ### A triangulation of the `1`-gon -/

/-- A loop, with darts `0` and `1`, around the edge with darts `2` and `3`, which joins the vertex
of the loop to an inner vertex. -/
def monogon : CombinatorialMap (Fin 4) :=
  ofFacePerm (swap 1 2 * swap 2 3) (swap 0 1 * swap 2 3)
    (isPerfectMatching_iff.2 ⟨by decide, by decide⟩)

/-- The map `monogon` is planar. -/
theorem isPlanar_monogon : monogon.IsPlanar := by
  rw [isPlanar_iff_ofTwo, monogon, ofFacePerm_σ, ofFacePerm_α]
  decide +kernel

/-- The map `monogon` is a triangulation of the `1`-gon with simple boundary. -/
theorem isSimpleBoundaryTriangulation_monogon : monogon.IsSimpleBoundaryTriangulation 0 1 := by
  rw [isSimpleBoundaryTriangulation_iff_sameCycle, monogon, ofFacePerm_σ, facePerm_ofFacePerm]
  decide +kernel

-- It has one inner vertex and one triangle.
example : (monogon.boundaryVertices (monogon.faceOf 0))ᶜ.ncard = 1 ∧ monogon.faceCount = 2 := by
  have hE := monogon.two_mul_edgeCount
  have hp := isSimpleBoundaryTriangulation_monogon.edgeCount_add_three
    isPlanar_monogon.eulerChar_eq_two
  have hF := isSimpleBoundaryTriangulation_monogon.faceCount_add_one
    isPlanar_monogon.eulerChar_eq_two
  rw [Nat.card_fin] at hE
  omega

/-! ### The triangle -/

/-- The triangle: the darts `0`, `2`, `4` go around the hole, and `1`, `3`, `5` are the opposite
darts. -/
def triangle : CombinatorialMap (Fin 6) :=
  ofFacePerm (swap 0 2 * swap 2 4 * (swap 1 5 * swap 5 3)) (swap 0 1 * swap 2 3 * swap 4 5)
    (isPerfectMatching_iff.2 ⟨by decide, by decide⟩)

/-- The edges of the triangle are `{0, 1}`, `{2, 3}` and `{4, 5}`. -/
@[simp]
theorem triangle_α : triangle.α = swap 0 1 * swap 2 3 * swap 4 5 := by rw [triangle, ofFacePerm_α]

/-- The vertices of the triangle have the darts `0` and `5`, `1` and `2`, `3` and `4`. -/
@[simp]
theorem triangle_σ : triangle.σ = swap 0 5 * swap 1 2 * swap 3 4 := by
  rw [triangle, ofFacePerm_σ]
  decide

/-- The triangle is planar. -/
theorem isPlanar_triangle : triangle.IsPlanar := by
  rw [isPlanar_iff_ofTwo, triangle, ofFacePerm_σ, ofFacePerm_α]
  decide +kernel

/-- The triangle has three vertices, three edges and two faces. -/
theorem cellCounts_triangle :
    (triangle.vertexCount, triangle.edgeCount, triangle.faceCount) = (3, 3, 2) := by
  rw [← cycleCounts_toPermutationTriple triangle (Equiv.refl _), toPermutationTriple_refl,
    ← PermutationTriple.computedCycleCounts_eq, triangle_σ, triangle_α]
  decide +kernel

/-- The triangle has no loops and no multiple edges. -/
theorem simple_multigraph_triangle : triangle.multigraph.Simple := by
  simp only [simple_multigraph_iff, vertexOf_eq_vertexOf_iff]
  rw [triangle, ofFacePerm_σ, ofFacePerm_α]
  decide +kernel

/-- The triangle is a triangulation of the `3`-gon with simple boundary. -/
theorem isSimpleBoundaryTriangulation_triangle : triangle.IsSimpleBoundaryTriangulation 0 3 := by
  rw [isSimpleBoundaryTriangulation_iff_sameCycle, triangle, ofFacePerm_σ, facePerm_ofFacePerm]
  decide +kernel

-- It has no inner vertex, and one face besides the hole.
example : (triangle.boundaryVertices (triangle.faceOf 0))ᶜ.ncard = 0 ∧ triangle.faceCount = 2 := by
  have h := cellCounts_triangle
  simp only [Prod.mk.injEq] at h
  have hV := isSimpleBoundaryTriangulation_triangle.vertexCount_eq
  omega

/-- The vertex of the dart `0` has the darts `0` and `5`, and its two neighbours have the darts `1`,
`2` and `3`, `4`. The first return of the rotation to the darts of the edges `{0, 1}` and `{4, 5}`
exchanges `0` and `5` and fixes `1` and `4`. -/
theorem inducedMap_triangle_σ {d : Fin 6} (hd : d ∈ ({2, 3}ᶜ : Set (Fin 6))) :
    inducedMap triangle.σ {2, 3}ᶜ d = swap 0 5 d := by
  rw [triangle_σ]
  have hinj := (swap 0 5 * swap 1 2 * swap 3 4 : Perm (Fin 6)).injective
  have hd' : d = 0 ∨ d = 5 ∨ d = 1 ∨ d = 4 := by
    revert d
    decide
  rcases hd' with rfl | rfl | rfl | rfl
  · exact (inducedMap_of_apply_mem (by decide)).trans (by decide)
  · exact (inducedMap_of_apply_mem (by decide)).trans (by decide)
  -- The rotation sends `1` to `2` and `4` to `3`, which are dropped, and then comes back.
  · exact (hinj.inducedMap_compl_pair_of_apply_eq (by decide) (by decide)).trans (by decide)
  · rw [Set.pair_comm]
    exact (hinj.inducedMap_compl_pair_of_apply_eq (by decide) (by decide)).trans (by decide)

-- This is the rotation of the submap on the darts of these two edges.
example (h : Set.MapsTo triangle.toLocallyFiniteMap.α {2, 3}ᶜ {2, 3}ᶜ)
    (d : ({2, 3}ᶜ : Set (Fin 6))) :
    ((triangle.toLocallyFiniteMap.submap {2, 3}ᶜ h).σ d : Fin 6) = swap 0 5 (d : Fin 6) := by
  rw [LocallyFiniteMap.coe_submap_σ_apply, toCombinatorialMap_toLocallyFiniteMap,
    inducedMap_triangle_σ d.property]

-- The darts of these two edges are closed under the edge involution, as the submap requires.
example : Set.MapsTo triangle.toLocallyFiniteMap.α {2, 3}ᶜ {2, 3}ᶜ := by
  rw [toCombinatorialMap_toLocallyFiniteMap, triangle_α]
  unfold Set.MapsTo
  decide

/-! ### Two disjoint triangles -/

/-- Two disjoint triangles, on the darts `0, …, 5` and `6, …, 11`. -/
def twoTriangles : CombinatorialMap (Fin 12) :=
  ofFacePerm
    (swap 0 2 * swap 2 4 * (swap 1 5 * swap 5 3) * (swap 6 8 * swap 8 10 * (swap 7 11 * swap 11 9)))
    (swap 0 1 * swap 2 3 * swap 4 5 * (swap 6 7 * swap 8 9 * swap 10 11))
    (isPerfectMatching_iff.2 ⟨by decide, by decide⟩)

/-- Two disjoint triangles satisfy the definition of a triangulation of the `3`-gon with simple
boundary, which does not ask for connectedness. -/
theorem isSimpleBoundaryTriangulation_twoTriangles :
    twoTriangles.IsSimpleBoundaryTriangulation 0 3 := by
  rw [isSimpleBoundaryTriangulation_iff_sameCycle, twoTriangles, ofFacePerm_σ, facePerm_ofFacePerm]
  decide +kernel

/-- Two disjoint triangles have six vertices, six edges and four faces. -/
theorem cellCounts_twoTriangles :
    (twoTriangles.vertexCount, twoTriangles.edgeCount, twoTriangles.faceCount) = (6, 6, 4) := by
  rw [← cycleCounts_toPermutationTriple twoTriangles (Equiv.refl _), toPermutationTriple_refl,
    ← PermutationTriple.computedCycleCounts_eq, twoTriangles, ofFacePerm_σ, ofFacePerm_α]
  decide +kernel

-- They have three inner vertices and `6 ≠ 2 * 3 + 3 * 3 - 3` edges, so they are not planar.
example : (twoTriangles.boundaryVertices (twoTriangles.faceOf 0))ᶜ.ncard = 3 ∧
    ¬ twoTriangles.IsPlanar := by
  have h := cellCounts_twoTriangles
  simp only [Prod.mk.injEq] at h
  have hV := isSimpleBoundaryTriangulation_twoTriangles.vertexCount_eq
  refine ⟨by omega, fun hM ↦ ?_⟩
  have := isSimpleBoundaryTriangulation_twoTriangles.edgeCount_add_three hM.eulerChar_eq_two
  omega

/-! ### A square split along a diagonal -/

/-- The square `A B C D` split along the diagonal `A C`. The darts `0`, `2`, `4`, `6` go from `A` to
`B`, `C`, `D` and back to `A` around the hole, the dart `8` goes from `A` to `C`, and the opposite
of an even dart `d` is `d + 1`. -/
def splitSquare : CombinatorialMap (Fin 10) :=
  ofFacePerm (swap 0 2 * swap 2 4 * swap 4 6 * (swap 1 8 * swap 8 3) * (swap 9 7 * swap 7 5))
    (swap 0 1 * swap 2 3 * swap 4 5 * swap 6 7 * swap 8 9)
    (isPerfectMatching_iff.2 ⟨by decide, by decide⟩)

/-- The dart opposite to `0` in the split square is `1`. -/
theorem splitSquare_α_zero : splitSquare.α 0 = 1 := by
  rw [splitSquare, ofFacePerm_α]
  decide

/-- The split square is a triangulation of the `4`-gon with simple boundary. -/
theorem isSimpleBoundaryTriangulation_splitSquare :
    splitSquare.IsSimpleBoundaryTriangulation 0 4 := by
  rw [isSimpleBoundaryTriangulation_iff_sameCycle, splitSquare, ofFacePerm_σ, facePerm_ofFacePerm]
  decide +kernel

-- With the same root, the root face of the mirror image is a triangle.
example : splitSquare.mirror.faceDegree 0 = 3 := by
  rw [faceDegree_mirror, splitSquare_α_zero, faceDegree_def, ← Perm.cycleLenOf_eq_minimalPeriod,
    splitSquare, facePerm_ofFacePerm]
  decide +kernel

-- With the opposite root, the mirror image is a triangulation of the `4`-gon.
example : splitSquare.mirror.IsSimpleBoundaryTriangulation 1 4 := by
  rw [isSimpleBoundaryTriangulation_mirror_iff, ← splitSquare_α_zero, α_α]
  exact isSimpleBoundaryTriangulation_splitSquare

end TauCeti.Examples.SimpleBoundaryMap
