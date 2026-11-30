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
parallel edges. It is connected, has one connected component, and has edge connectivity two.

Deleting either actual edge leaves the vertices connected, whereas deleting both separates them.
Thus the connectivity calculation counts edge identities and uses the finite actual edge subtype,
not the infinite ambient edge type.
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

/-- The two vertices joined by parallel edges form one connected component. -/
@[simp]
theorem componentCount_graph : graph.componentCount = 1 := by
  simp [graph]

/-- The two parallel edge identities give edge connectivity two. -/
@[simp]
theorem edgeConnectivity_graph : graph.edgeConnectivity = 2 := by
  rw [graph, Graph.edgeConnectivity_banana (by decide : (0 : ℕ) ≠ 1)]
  exact Set.encard_pair (by decide : (37 : ℕ) ≠ 42)

/-- The graph stays connected after deleting either one of its actual edges. -/
theorem isEdgeConnected_two : graph.IsEdgeConnected 2 := by
  rw [Graph.isEdgeConnected_iff_le_edgeConnectivity, edgeConnectivity_graph]
  norm_num [ENat.natCast_le_natCast]

/-- The graph is not three-edge-connected: deleting both actual edges separates its vertices. -/
theorem not_isEdgeConnected_three : ¬graph.IsEdgeConnected 3 := by
  rw [Graph.isEdgeConnected_iff_le_edgeConnectivity, edgeConnectivity_graph]
  norm_num

end TauCeti.Examples.FiniteAmbientGraph
