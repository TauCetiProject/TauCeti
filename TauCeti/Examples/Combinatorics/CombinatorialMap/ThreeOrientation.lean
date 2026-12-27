/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.ThreeOrientation
public import TauCeti.Examples.Combinatorics.CombinatorialMap.SimpleBoundary
import TauCeti.Combinatorics.PermutationTriple.Decidable

/-!
# Examples of 3-orientations

* The triangle is a simple triangulation without inner vertices. It has no inner edge, so it has
  exactly one 3-orientation, the empty one.
* The tetrahedron has one inner vertex and three inner edges. It has exactly one 3-orientation, in
  which the three edges leave the inner vertex.
-/

public section

namespace TauCeti.Examples.ThreeOrientation

open Equiv TauCeti.CombinatorialMap TauCeti.Examples.SimpleBoundaryMap TauCeti.Examples.SmallMaps
open scoped Graph

/-! ### The triangle -/

/-- The triangle is a simple triangulation. -/
theorem isSimpleTriangulation_triangle : triangle.IsSimpleTriangulation 0 :=
  ⟨isPlanar_triangle, simple_multigraph_triangle, isSimpleBoundaryTriangulation_triangle⟩

/-- The triangle has no inner edge. -/
theorem edgeSet_innerGraph_triangle : E(triangle.innerGraph 0) = ∅ := by
  have hE := triangle.two_mul_edgeCount
  have hp := isSimpleBoundaryTriangulation_triangle.edgeCount_add_three isPlanar_triangle
  have h := isSimpleTriangulation_triangle.ncard_edgeSet_innerGraph
  rw [Nat.card_fin] at hE
  exact (Set.ncard_eq_zero).1 (by omega)

-- The empty orientation is the only 3-orientation of the triangle.
example [Fintype E(triangle.innerGraph 0)] : ∃! o, triangle.IsThreeOrientation 0 o := by
  obtain ⟨o, ho⟩ := isSimpleTriangulation_triangle.exists_isThreeOrientation
  exact ⟨o, ho, fun o' _ ↦ Graph.Orientation.ext fun e ↦
    absurd e.property (by simp [edgeSet_innerGraph_triangle])⟩

/-! ### The tetrahedron -/

/-- The tetrahedron `A B C D`, drawn with `D` inside the triangle `A B C`. The darts `0`, `2`, `4`
go from `A` to `B`, `C` and back to `A` around the outer face, the darts `6`, `8`, `10` go from `A`,
`B`, `C` to `D`, and the opposite of an even dart `d` is `d + 1`. -/
def tetrahedron : CombinatorialMap (Fin 12) :=
  ofFacePerm
    (swap 0 2 * swap 2 4 * (swap 1 6 * swap 6 9) * (swap 3 8 * swap 8 11) *
      (swap 5 10 * swap 10 7))
    (swap 0 1 * swap 2 3 * swap 4 5 * (swap 6 7 * swap 8 9 * swap 10 11))
    (isPerfectMatching_iff.2 ⟨by decide, by decide⟩)

/-- The tetrahedron is planar. -/
theorem isPlanar_tetrahedron : tetrahedron.IsPlanar := by
  rw [isPlanar_iff_ofTwo, tetrahedron, ofFacePerm_σ, ofFacePerm_α]
  decide +kernel

/-- The tetrahedron is a simple triangulation. -/
theorem isSimpleTriangulation_tetrahedron : tetrahedron.IsSimpleTriangulation 0 := by
  refine ⟨isPlanar_tetrahedron, ?_, ?_⟩
  · simp only [simple_multigraph_iff, vertexOf_eq_vertexOf_iff, ne_eq]
    rw [tetrahedron, ofFacePerm_σ, ofFacePerm_α]
    decide +kernel
  · rw [isSimpleBoundaryTriangulation_iff_sameCycle, tetrahedron, ofFacePerm_σ, facePerm_ofFacePerm]
    decide +kernel

/-- The only inner vertex of the tetrahedron is the vertex `D` of the dart `7`. -/
theorem compl_boundaryVertices_tetrahedron :
    (tetrahedron.boundaryVertices (tetrahedron.faceOf 0))ᶜ = {tetrahedron.vertexOf 7} := by
  have hE := tetrahedron.two_mul_edgeCount
  have hp := isSimpleTriangulation_tetrahedron.isSimpleBoundaryTriangulation.edgeCount_add_three
    isPlanar_tetrahedron
  rw [Nat.card_fin] at hE
  obtain ⟨v, hv⟩ := Set.ncard_eq_one.1 (by omega :
    (tetrahedron.boundaryVertices (tetrahedron.faceOf 0))ᶜ.ncard = 1)
  have h7 : tetrahedron.vertexOf 7 ∈ (tetrahedron.boundaryVertices (tetrahedron.faceOf 0))ᶜ := by
    simp only [Set.mem_compl_iff, mem_boundaryVertices, faceOf_eq_faceOf_iff,
      vertexOf_eq_vertexOf_iff]
    rw [tetrahedron, facePerm_ofFacePerm, ofFacePerm_σ]
    decide +kernel
  rw [hv] at h7 ⊢
  rw [Set.mem_singleton_iff.1 h7]

-- The tetrahedron has three inner edges.
example : E(tetrahedron.innerGraph 0).ncard = 3 := by
  rw [isSimpleTriangulation_tetrahedron.ncard_edgeSet_innerGraph,
    compl_boundaryVertices_tetrahedron, Set.ncard_singleton]

-- In every 3-orientation of the tetrahedron, all the inner edges leave the inner vertex.
example [Fintype E(tetrahedron.innerGraph 0)] {o : (tetrahedron.innerGraph 0).Orientation}
    (ho : tetrahedron.IsThreeOrientation 0 o) (e : E(tetrahedron.innerGraph 0)) :
    (o.tail e).val = tetrahedron.vertexOf 7 :=
  compl_boundaryVertices_tetrahedron.subset (ho.tail_notMem_boundaryVertices e)

-- The tetrahedron has exactly one 3-orientation.
example [Fintype E(tetrahedron.innerGraph 0)] : ∃! o, tetrahedron.IsThreeOrientation 0 o := by
  obtain ⟨o, ho⟩ := isSimpleTriangulation_tetrahedron.exists_isThreeOrientation
  refine ⟨o, ho, fun o' ho' ↦ ho'.eq_of_subsingleton ho ?_⟩
  rw [compl_boundaryVertices_tetrahedron]
  exact Set.subsingleton_singleton

end TauCeti.Examples.ThreeOrientation
