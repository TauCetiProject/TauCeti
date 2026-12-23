/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Dual
public import TauCeti.Examples.Combinatorics.CombinatorialMap.SmallMaps

/-!
# Examples of dual maps

* The dual of the single edge is the loop, with one vertex and two faces.
* The figure eight, with one vertex and three faces, is dual to the path of two edges, with three
  vertices and one face. The middle vertex of the path has degree `2`: it is the outer face of the
  figure eight, the face that runs along both loops.
* The planar maps with one face, that is, the trees, are the duals of the planar maps with one
  vertex.
-/

public section

namespace TauCeti.Examples.DualMap

open Equiv TauCeti.CombinatorialMap TauCeti.Examples.SmallMaps

/-- The path of two edges whose middle vertex has the darts `0` and `2`. -/
def path : CombinatorialMap (Fin 4) := ofFinFour (swap 0 2)

/-! ### The single edge and the loop -/

/-- The dual of the single edge is the loop. -/
theorem dual_singleEdge : singleEdge.dual = loop := by
  ext1
  · rw [dual_σ, facePerm_def]
    decide
  · rw [dual_α]
    decide

-- The dual of the single edge has one vertex, one edge and two faces.
example : (singleEdge.dual.vertexCount, singleEdge.dual.edgeCount, singleEdge.dual.faceCount) =
    (1, 1, 2) := by
  rw [dual_singleEdge, ← cycleCounts_toPermutationTriple loop (Equiv.refl _),
    toPermutationTriple_refl, ← PermutationTriple.computedCycleCounts_eq]
  decide +kernel

/-! ### The figure eight and the path of two edges -/

/-- The dual of the figure eight is the path of two edges. -/
theorem dual_figureEight : figureEight.dual = path := by
  ext1
  · rw [dual_σ, facePerm_def]
    decide
  · rw [dual_α]
    decide

/-- The figure eight has one vertex, two edges and three faces. -/
theorem cellCounts_figureEight :
    (figureEight.vertexCount, figureEight.edgeCount, figureEight.faceCount) = (1, 2, 3) := by
  rw [← cycleCounts_toPermutationTriple figureEight (Equiv.refl _), toPermutationTriple_refl,
    ← PermutationTriple.computedCycleCounts_eq]
  decide +kernel

-- The path is planar with three vertices, two edges and one face, by duality.
example : path.IsPlanar ∧ path.vertexCount = 3 ∧ path.edgeCount = 2 ∧ path.faceCount = 1 := by
  have h := cellCounts_figureEight
  simp only [Prod.mk.injEq] at h
  simpa [← dual_figureEight, isPlanar_figureEight] using ⟨h.2.2, h.2.1, h.1⟩

/-- The darts `0` and `2` of the figure eight lie in a face of degree `2`, the outer face, and the
darts `1` and `3` in faces of degree `1`. -/
theorem faceDegree_figureEight (d : Fin 4) :
    figureEight.faceDegree d = if d = 0 ∨ d = 2 then 2 else 1 := by
  rw [faceDegree_def, facePerm_def, ← Perm.cycleLenOf_eq_minimalPeriod]
  revert d
  decide +kernel

-- The middle vertex of the path, of degree `2`, is the outer face of the figure eight.
example (d : Fin 4) : path.vertexDegree d = if d = 0 ∨ d = 2 then 2 else 1 := by
  rw [← dual_figureEight, vertexDegree_dual, faceDegree_figureEight]

/-! ### Trees -/

-- The planar maps with one face, the trees, are exactly the duals of the planar maps with one
-- vertex.
example {D : Type*} [Finite D] (M : CombinatorialMap D) :
    M.IsPlanar ∧ M.faceCount = 1 ↔
      ∃ N : CombinatorialMap D, (N.IsPlanar ∧ N.vertexCount = 1) ∧ N.dual = M :=
  ⟨fun h ↦ ⟨M.dual, by simpa using h, M.dual_dual⟩, by rintro ⟨N, h, rfl⟩; simpa using h⟩

end TauCeti.Examples.DualMap
