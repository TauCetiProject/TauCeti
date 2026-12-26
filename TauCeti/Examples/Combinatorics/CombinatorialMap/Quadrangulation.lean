/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Quadrangulation
public import TauCeti.Examples.Combinatorics.CombinatorialMap.Dual

/-!
# The quadrangulations of the maps with one edge

The quadrangulation of the single edge and that of the loop are both the path of two edges. The
middle vertex of the path is the new vertex in the face of the single edge, but it is the old vertex
of the loop. So the two quadrangulations rooted at `(0, true)` are different rooted maps: the root
starts at an end of the path for the single edge, and at its middle vertex for the loop.
-/

public section

namespace TauCeti.Examples.QuadrangulationMap

open Equiv TauCeti.CombinatorialMap TauCeti.Examples.SmallMaps TauCeti.Examples.DualMap

/-- The numbering of the darts `(d, b)` that sends `(d, b)` to `2 d + 1` if `b` is true, and to
`2 d` otherwise. -/
def dartEquiv : Fin 2 × Bool ≃ Fin 4 :=
  ((Equiv.refl (Fin 2)).prodCongr finTwoEquiv.symm).trans finProdFinEquiv

/-- The quadrangulation of the single edge is the path of two edges, whose middle vertex is the new
vertex. -/
theorem quadrangulation_singleEdge : singleEdge.quadrangulation.transport dartEquiv = path := by
  rw [← dual_figureEight]
  ext1
  · rw [transport_σ, quadrangulation_σ, dual_σ, facePerm_def, facePerm_def, figureEight_σ,
      figureEight_α]
    decide
  · rw [transport_α, quadrangulation_α, dual_α, figureEight_α]
    decide

/-- The quadrangulation of the loop is the path of two edges, whose middle vertex is the vertex of
the loop. -/
theorem quadrangulation_loop : loop.quadrangulation.transport
    (((Equiv.refl (Fin 2)).prodCongr boolNot).trans dartEquiv) = path := by
  rw [← dual_figureEight]
  ext1
  · rw [transport_σ, quadrangulation_σ, dual_σ, facePerm_def, facePerm_def, figureEight_σ,
      figureEight_α]
    decide
  · rw [transport_α, quadrangulation_α, dual_α, figureEight_α]
    decide

-- The quadrangulation of a planar map on two darts has three vertices, two edges and one face.
example (M : CombinatorialMap (Fin 2)) (hM : M.IsPlanar) : M.quadrangulation.vertexCount = 3 ∧
    M.quadrangulation.edgeCount = 2 ∧ M.quadrangulation.faceCount = 1 := by
  have hE : M.edgeCount = 1 := edgeCount_fin (n := 1) M
  have hχ := hM.vertexCount_sub_edgeCount_add_faceCount
  rw [hE] at hχ
  simp only [vertexCount_quadrangulation, edgeCount_quadrangulation, faceCount_quadrangulation, hE,
    and_true]
  omega

/-- For the single edge, the middle vertex of the path, of degree `2`, is the new vertex. -/
theorem vertexDegree_quadrangulation_singleEdge (d : Fin 2) (b : Bool) :
    singleEdge.quadrangulation.vertexDegree (d, b) = if b then 1 else 2 := by
  cases b
  · rw [vertexDegree_quadrangulation_false, faceDegree_def, facePerm_def,
      ← Perm.cycleLenOf_eq_minimalPeriod]
    revert d
    decide +kernel
  · rw [vertexDegree_quadrangulation_true, vertexDegree_def, ← Perm.cycleLenOf_eq_minimalPeriod]
    revert d
    decide +kernel

/-- For the loop, the middle vertex of the path, of degree `2`, is the vertex of the loop. -/
theorem vertexDegree_quadrangulation_loop (d : Fin 2) (b : Bool) :
    loop.quadrangulation.vertexDegree (d, b) = if b then 2 else 1 := by
  rw [← dual_singleEdge, quadrangulation_dual, vertexDegree_transport, vertexDegree_mirror]
  cases b <;> exact vertexDegree_quadrangulation_singleEdge _ _

-- No relabelling that fixes the root `(0, true)` carries one quadrangulation to the other.
example (τ : Perm (Fin 2 × Bool)) (hτ : τ (0, true) = (0, true)) :
    τ • singleEdge.quadrangulation ≠ loop.quadrangulation := by
  intro h
  have h' := vertexDegree_quadrangulation_loop 0 true
  rw [← h, smul_eq_transport, vertexDegree_transport, (symm_apply_eq τ).2 hτ.symm,
    vertexDegree_quadrangulation_singleEdge] at h'
  simp at h'

end TauCeti.Examples.QuadrangulationMap
