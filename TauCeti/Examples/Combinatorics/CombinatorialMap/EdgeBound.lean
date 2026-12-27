/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.EdgeBound
public import TauCeti.Examples.Combinatorics.CombinatorialMap.SmallMaps

/-!
# Examples for the number of edges of a simple graph in a planar map

* The complete graph with five vertices has ten edges, more than `3 * 5 - 6`, so no map with this
  graph is planar.
* The single edge is a simple planar map with two vertices. Its number of edges, `1`, is greater
  than `3 * 2 - 6 = 0`, so the bound needs at least three vertices.
-/

public section

namespace TauCeti.Examples.EdgeBound

open TauCeti.CombinatorialMap TauCeti.Examples.SmallMaps

-- No planar map has five vertices, ten edges, no loop and no multiple edges.
example {D : Type*} [Finite D] (M : CombinatorialMap D) [M.multigraph.Simple]
    (hV : M.vertexCount = 5) (hE : M.edgeCount = 10) : ¬ M.IsPlanar := fun hM ↦ by
  have := hM.edgeCount_add_six_le (by omega)
  omega

-- The single edge is planar and simple, but has more than `3 V - 6` edges.
example : singleEdge.IsPlanar ∧ singleEdge.multigraph.Simple ∧
    3 * singleEdge.vertexCount < singleEdge.edgeCount + 6 := by
  refine ⟨isPlanar_singleEdge, ?_, ?_⟩
  · simp only [simple_multigraph_iff, vertexOf_eq_vertexOf_iff, ne_eq]
    decide +kernel
  · have hE := singleEdge.two_mul_edgeCount
    have hV := isPlanar_singleEdge.isConnected.vertexCount_le_edgeCount_add_one
    rw [Nat.card_fin] at hE
    omega

end TauCeti.Examples.EdgeBound
