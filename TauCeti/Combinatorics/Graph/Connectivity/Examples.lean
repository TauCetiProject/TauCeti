/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Whitney

/-!
# Small examples of multigraph connectivity

This file computes the component count, vertex connectivity and edge connectivity of the three
smallest multigraphs relevant to the size conventions: the empty graph, one isolated vertex, and
two vertices joined by one edge. The first two have vertex connectivity zero and edge connectivity
infinity. The single edge has both connectivities equal to one.

These examples distinguish the two numerical conventions on a subsingleton actual vertex set and
check that the size condition in vertex connectivity gives the expected value on a single edge.
-/

public section

open Set
open scoped Graph

namespace TauCeti.Examples.ConnectivitySize

/-! ### The empty graph -/

/-- The empty multigraph has no connected components. -/
@[simp]
theorem componentCount_empty :
    (Graph.noEdge Set.univ Unit : Graph Empty Unit).componentCount = 0 := by
  rw [Graph.componentCount_eq_zero_iff]
  ext x
  exact x.elim

/-- The empty multigraph has vertex connectivity zero. -/
theorem vertexConnectivity_empty :
    (Graph.noEdge Set.univ Unit : Graph Empty Unit).vertexConnectivity = 0 :=
  Graph.vertexConnectivity_of_subsingleton

/-- The empty multigraph has infinite edge connectivity. -/
@[simp]
theorem edgeConnectivity_empty :
    (Graph.noEdge Set.univ Unit : Graph Empty Unit).edgeConnectivity = ⊤ := by
  apply Graph.edgeConnectivity_eq_top_of_subsingleton
  intro x _
  exact x.elim

/-! ### One isolated vertex -/

/-- The isolated vertex is one connected component. -/
@[simp]
theorem componentCount_isolated :
    (Graph.noEdge Set.univ Unit : Graph Unit Unit).componentCount = 1 := by
  have h : (Set.univ : Set Unit) = {()} := by ext x; simp
  rw [h]
  exact Graph.componentCount_noEdge_singleton ()

/-- A single isolated vertex has vertex connectivity zero. -/
theorem vertexConnectivity_isolated :
    (Graph.noEdge Set.univ Unit : Graph Unit Unit).vertexConnectivity = 0 :=
  Graph.vertexConnectivity_of_subsingleton

/-- A single isolated vertex has infinite edge connectivity. -/
@[simp]
theorem edgeConnectivity_isolated :
    (Graph.noEdge Set.univ Unit : Graph Unit Unit).edgeConnectivity = ⊤ := by
  apply Graph.edgeConnectivity_eq_top_of_subsingleton
  intro x _ y _
  exact Subsingleton.elim x y

/-! ### One edge -/

/-- The single-edge multigraph is connected. -/
theorem componentCount_singleEdge :
    (Graph.banana false true Set.univ : Graph Bool Unit).componentCount = 1 := by
  exact Graph.componentCount_banana Set.univ_nonempty

/-- The edge connectivity of the single-edge multigraph is one. -/
@[simp]
theorem edgeConnectivity_singleEdge :
    (Graph.banana false true Set.univ : Graph Bool Unit).edgeConnectivity = 1 := by
  simpa using (Graph.edgeConnectivity_banana (F := (Set.univ : Set Unit)) Bool.false_ne_true)

/-- The vertex connectivity of the single-edge multigraph is one. -/
@[simp]
theorem vertexConnectivity_singleEdge :
    (Graph.banana false true Set.univ : Graph Bool Unit).vertexConnectivity = 1 := by
  let G : Graph Bool Unit := Graph.banana false true Set.univ
  apply le_antisymm
  · simpa only [G, edgeConnectivity_singleEdge] using
      (Graph.vertexConnectivity_le_edgeConnectivity (G := G))
  · let _ : Nonempty V(G) := ⟨⟨false, by simp [G]⟩⟩
    apply (Graph.isVertexConnected_iff_le_vertexConnectivity (G := G) 1).mp
    rw [Graph.isVertexConnected_one]
    refine ⟨Graph.componentCount_eq_one_iff.mp componentCount_singleEdge, ?_⟩
    exact ⟨false, by simp [G], true, by simp [G], Bool.false_ne_true⟩

end TauCeti.Examples.ConnectivitySize
