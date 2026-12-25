/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Boundary
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Link

/-!
# The boundary of the octahedron is a combinatorial `2`-sphere

The boundary of the octahedron on `Fin 6`, with the antipodal pairs `{0, 1}`, `{2, 3}` and
`{4, 5}`, has the `8` triangles meeting each pair once. It is reached from the boundary of the
tetrahedron on `{0, 1, 2, 3}` by two stellar moves: starring the edge `{0, 1}` at the new vertex
`4`, and then the edge `{2, 3}` at the new vertex `5` (`stellarSubdivision_eq_octahedron`). Hence
it is a combinatorial `2`-sphere (`isCombinatorialSphere_octahedron`), a combinatorial
`2`-manifold without boundary, and every vertex link is a combinatorial `1`-sphere; the link of
the vertex `0` is the square `2 4 3 5`.
-/

public section

open PreAbstractSimplicialComplex

namespace TauCeti.Octahedron

/-- The `8` triangles of the boundary of the octahedron. -/
def triangles : Finset (Finset (Fin 6)) :=
  {{0, 2, 4}, {0, 2, 5}, {0, 3, 4}, {0, 3, 5}, {1, 2, 4}, {1, 2, 5}, {1, 3, 4}, {1, 3, 5}}

/-- The explicit eight-triangle presentation of the octahedron boundary. -/
theorem triangles_def : triangles =
    {{0, 2, 4}, {0, 2, 5}, {0, 3, 4}, {0, 3, 5},
      {1, 2, 4}, {1, 2, 5}, {1, 3, 4}, {1, 3, 5}} := by
  simp [triangles]

/-- The boundary of the octahedron. -/
def octahedron : _root_.PreAbstractSimplicialComplex (Fin 6) :=
  TauCeti.PreAbstractSimplicialComplex.ofGenerators (triangles : Set (Finset (Fin 6)))

@[simp]
theorem mem_octahedron {τ : Finset (Fin 6)} :
    τ ∈ octahedron ↔ τ.Nonempty ∧ ∃ t ∈ triangles, τ ⊆ t := by
  unfold octahedron
  rw [TauCeti.PreAbstractSimplicialComplex.mem_ofGenerators]
  simp only [Finset.mem_coe]

/-- **Two stellar moves turn the boundary of the tetrahedron into that of the octahedron.** -/
theorem stellarSubdivision_eq_octahedron :
    stellarSubdivision
      (stellarSubdivision (simplexBoundary ({0, 1, 2, 3} : Finset (Fin 6))) {0, 1} 4)
      {2, 3} 5 = octahedron := by
  refine SetLike.ext fun τ => ?_
  simp only [mem_stellarSubdivision_iff, mem_simplexBoundary,
    mem_octahedron, triangles_def]
  revert τ
  decide

/-- **The boundary of the octahedron is a combinatorial `2`-sphere.** -/
theorem isCombinatorialSphere_octahedron : IsCombinatorialSphere octahedron 2 := by
  rw [← stellarSubdivision_eq_octahedron]
  refine IsCombinatorialSphere.stellarSubdivision (IsCombinatorialSphere.stellarSubdivision
    (isCombinatorialSphere_simplexBoundary (by decide)) ?_ ?_) ?_ ?_ <;>
  simp only [mem_stellarSubdivision_iff, mem_simplexBoundary] <;>
  decide

/-- The boundary of the octahedron is a combinatorial `2`-manifold. -/
theorem isCombinatorialManifold_octahedron : IsCombinatorialManifold octahedron 2 :=
  isCombinatorialSphere_octahedron.isCombinatorialManifold

/-- The boundary of the octahedron has empty manifold boundary. -/
theorem manifoldBoundary_octahedron : manifoldBoundary octahedron = ⊥ :=
  isCombinatorialSphere_octahedron.manifoldBoundary_eq_bot

/-- **Every vertex link of the boundary of the octahedron is a combinatorial `1`-sphere.** -/
theorem isCombinatorialSphere_link_singleton (v : Fin 6) :
    IsCombinatorialSphere (link octahedron {v}) 1 :=
  isCombinatorialSphere_octahedron.isCombinatorialSphere_link_singleton
    (mem_octahedron.mpr (by revert v; decide))

/-- The link of the vertex `0` is the square `2 4 3 5`. -/
theorem link_singleton_zero :
    link octahedron {0} = TauCeti.PreAbstractSimplicialComplex.ofGenerators
      (({{2, 4}, {4, 3}, {3, 5}, {5, 2}} : Finset (Finset (Fin 6))) : Set (Finset (Fin 6))) := by
  refine SetLike.ext fun τ => ?_
  simp only [mem_link, mem_octahedron, triangles_def,
    TauCeti.PreAbstractSimplicialComplex.mem_ofGenerators, Finset.mem_coe]
  revert τ
  decide

end TauCeti.Octahedron
