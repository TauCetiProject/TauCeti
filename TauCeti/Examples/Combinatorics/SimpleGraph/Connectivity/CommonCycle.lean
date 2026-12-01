/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CommonCycle
public import TauCeti.Examples.Combinatorics.Graph.BlockCut

/-!
# Common cycles in two triangles sharing a vertex

The two triangles `0 — 1 — 2 — 0` and `0 — 3 — 4 — 0` form a connected graph whose
shared vertex `0` is a cut vertex. This example checks the vertex–edge common-cycle
characterization of two-vertex-connectivity at that obstruction.

Every two vertices of the first triangle lie on its three-edge cycle. In contrast, vertex `1`
and edge `s(3, 4)` lie on no common cycle. Indeed, the two arcs of such a cycle from `1` to `3`
would both have to pass through the shared vertex `0`, because the endpoints lie in different
blocks, contradicting the internal disjointness of the two arcs of a cycle.
-/

public section

namespace TauCeti.Examples.TrianglesSharingVertexCommonCycle

open Set SimpleGraph
open scoped Graph
open TauCeti.Examples.TrianglesSharingVertexBlockCut

private abbrev G := graph.toSimpleGraph

private abbrev v (i : Fin 5) : V(graph) := vertex i

private theorem adj_zero_one : G.Adj (v 0) (v 1) :=
  toSimpleGraph_adj.mpr (by decide)

private theorem adj_one_two : G.Adj (v 1) (v 2) :=
  toSimpleGraph_adj.mpr (by decide)

private theorem adj_two_zero : G.Adj (v 2) (v 0) :=
  toSimpleGraph_adj.mpr (by decide)

/-- The cycle around the first triangle. -/
private def firstCycle : G.Walk (v 0) (v 0) :=
  .cons adj_zero_one (.cons adj_one_two (.cons adj_two_zero .nil))

private theorem firstCycle_isCycle : firstCycle.IsCycle := by
  simp [firstCycle, Walk.cons_isCycle_iff, Walk.cons_isPath_iff]

private theorem mem_firstCycle_support_iff (x : V(graph)) :
    x ∈ firstCycle.support ↔ x ∈ firstTriangle := by
  rcases x with ⟨i, hi⟩
  fin_cases i <;> simp [firstCycle, mem_firstTriangle, v, vertex]

private def graphIso : G ≃g trianglesSharingVertex where
  toEquiv :=
    { toFun := Subtype.val
      invFun := v
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := toSimpleGraph_adj.symm

/-- Every two vertices of the first triangle lie on a common cycle. -/
theorem exists_isCycle_of_mem_firstTriangle {x y : V(graph)}
    (hx : x ∈ firstTriangle) (hy : y ∈ firstTriangle) :
    ∃ c : graph.toSimpleGraph.Walk x x, c.IsCycle ∧ y ∈ c.support := by
  have hxc : x ∈ firstCycle.support := (mem_firstCycle_support_iff x).2 hx
  refine ⟨firstCycle.rotate x hxc, firstCycle_isCycle.rotate hxc, ?_⟩
  rw [firstCycle.mem_support_rotate_iff x hxc]
  exact (mem_firstCycle_support_iff y).2 hy

/-- Vertex `1` of the first triangle and edge `s(3, 4)` of the second triangle do not lie on a
common cycle. -/
private theorem not_exists_isCycle_vertex_one_edge_three_four :
    ¬∃ c : graph.toSimpleGraph.Walk (vertex 1) (vertex 1),
      c.IsCycle ∧ s(vertex 3, vertex 4) ∈ c.edges := by
  rintro ⟨c, hc, hedge⟩
  have hthree : v 3 ∈ c.support := c.fst_mem_support_of_mem_edges hedge
  have hfirst_ne_second : firstTriangle ≠ secondTriangle := firstTriangle_ne_secondTriangle
  have hzero_first : v 0 ∈ firstTriangle := by simp [v]
  have hzero_second : v 0 ∈ secondTriangle := by simp [v]
  have hone_first : v 1 ∈ firstTriangle := by simp [v]
  have hthree_second : v 3 ∈ secondTriangle := by simp [v]
  have hzero_take : v 0 ∈ (c.takeUntil (v 3) hthree).support :=
    isBlock_firstTriangle.mem_support_of_ne isBlock_secondTriangle hfirst_ne_second
      hzero_first hzero_second hone_first hthree_second _
  have hzero_drop : v 0 ∈ (c.dropUntil (v 3) hthree).reverse.support :=
    isBlock_firstTriangle.mem_support_of_ne isBlock_secondTriangle hfirst_ne_second
      hzero_first hzero_second hone_first hthree_second _
  have hdisjoint := hc.takeUntil_internallyDisjoint_dropUntil_reverse hthree
  rcases Walk.internallyDisjoint_def.mp hdisjoint (v 0) hzero_take hzero_drop with
    hzero_one | hzero_three
  · exact (by decide : (v 0 : V(graph)) ≠ v 1) hzero_one
  · exact (by decide : (v 0 : V(graph)) ≠ v 3) hzero_three

/-- The two-triangle graph is connected but not two-vertex-connected, and the explicit
vertex–edge obstruction above witnesses the failed common-cycle condition. -/
theorem connected_not_isVertexConnected_two_and_not_exists_common_cycle :
    graph.toSimpleGraph.Connected ∧ ¬graph.toSimpleGraph.IsVertexConnected 2 ∧
      ¬∃ c : graph.toSimpleGraph.Walk (vertex 1) (vertex 1),
        c.IsCycle ∧ s(vertex 3, vertex 4) ∈ c.edges := by
  have hconnected : trianglesSharingVertex.Connected :=
    (Graph.connected_ofSimpleGraph_iff trianglesSharingVertex).mp
      (Graph.componentCount_eq_one_iff.mp trianglesSharingVertex_componentCount)
  refine ⟨graphIso.connected_iff.mpr hconnected, ?_,
    not_exists_isCycle_vertex_one_edge_three_four⟩
  intro htwo
  exact (isVertexConnected_two_iff.mp htwo).2.2 (v 0)
    ((graph.isCutVertex_iff_toSimpleGraph_isCutVertex (mem_vertexSet 0)).mp
      (isCutVertex_iff.mpr rfl))

end TauCeti.Examples.TrianglesSharingVertexCommonCycle
