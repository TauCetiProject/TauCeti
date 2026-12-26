/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.EulerChar
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.EulerChar

/-!
# Starring an edge of the tetrahedron boundary

The boundary of the tetrahedron on the vertices `{0, 1, 2, 3}` of `Fin 5` has Euler characteristic
`4 − 6 + 4 = 2`. Starring its edge `{0, 1}` at the unused vertex `4` replaces that edge and the
two triangles containing it by the cone from `4` over their boundary; the Euler characteristic is
still `2`.
-/

public section

open PreAbstractSimplicialComplex

namespace TauCeti.StarredTetrahedronBoundary

/-- The boundary of the tetrahedron on `{0, 1, 2, 3} ⊆ Fin 5`. -/
abbrev tetrahedronBoundary : _root_.PreAbstractSimplicialComplex (Fin 5) :=
  simplexBoundary {0, 1, 2, 3}

/-- The tetrahedron boundary has Euler characteristic `2`. -/
theorem eulerChar_tetrahedronBoundary : tetrahedronBoundary.eulerChar = 2 := by
  rw [eulerChar_simplexBoundary (by simp)]
  decide

/-- Starring the edge `{0, 1}` of the tetrahedron boundary at the vertex `4` keeps the Euler
characteristic `2`. -/
theorem eulerChar_stellarSubdivision_edge :
    (stellarSubdivision tetrahedronBoundary {0, 1} 4).eulerChar = 2 := by
  rw [eulerChar_stellarSubdivision (by simp)
    (by rw [mem_simplexBoundary]; decide), eulerChar_tetrahedronBoundary]

end TauCeti.StarredTetrahedronBoundary
