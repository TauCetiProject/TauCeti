/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.EdgeConnectivity
import Mathlib.Tactic.NormNum

/-!
# A finite multigraph on infinite ambient types

This file checks the actual-carrier finiteness convention for multigraph connectivity. The ambient
vertex and edge types are both `ℕ`, but the example has only two actual vertices and two actual
parallel edges. The finite-vertex component bound and the finite-edge characterization of infinite
edge connectivity both apply to these actual carriers.

The graph has one connected component but is not three-edge-connected. The connectivity
calculation counts the two actual edge identities rather than the infinitely many possible ambient
edge labels.
-/

public section

namespace TauCeti.Examples.FiniteAmbientGraph

open Graph Set

/-- Two vertices joined by two parallel edges, with infinite ambient vertex and edge types. -/
def graph : Graph ℕ ℕ := Graph.banana 0 1 {37, 42}

/-- The graph has exactly two actual vertices. -/
@[simp]
theorem vertexSet_graph : V(graph) = {0, 1} := by
  simp [graph]

/-- The graph retains the two parallel edge identities. -/
@[simp]
theorem edgeSet_graph : E(graph) = {37, 42} := by
  simp [graph]

/-- The actual vertex subtype is finite although its ambient type is infinite. -/
instance : Finite V(graph) := Set.finite_coe_iff.mpr (by simp)

/-- The actual edge subtype is finite although its ambient type is infinite. -/
instance : Finite E(graph) := Set.finite_coe_iff.mpr (by simp)

-- The finite-vertex component bound uses the actual vertex subtype, not its ambient type.
example : graph.componentCount ≤ V(graph).ncard :=
  graph.componentCount_le_ncard_vertexSet

-- The finite-edge characterization uses the actual edge subtype, not its ambient type.
example : graph.edgeConnectivity ≠ ⊤ := by
  intro h
  have hV : V(graph).Subsingleton := Graph.edgeConnectivity_eq_top_iff.mp h
  simpa using hV (by simp : (0 : ℕ) ∈ V(graph)) (by simp : (1 : ℕ) ∈ V(graph))

/-- The two vertices joined by parallel edges form one connected component. -/
@[simp]
theorem componentCount_graph : graph.componentCount = 1 := by
  simp [graph]

/-- The graph is not three-edge-connected: deleting both actual edges separates its vertices. -/
theorem not_isEdgeConnected_three : ¬graph.IsEdgeConnected 3 := by
  rw [Graph.isEdgeConnected_iff_le_edgeConnectivity, graph,
    Graph.edgeConnectivity_banana (by decide : (0 : ℕ) ≠ 1),
    Set.encard_pair (by decide : (37 : ℕ) ≠ 42)]
  norm_num

end TauCeti.Examples.FiniteAmbientGraph
