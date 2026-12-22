/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest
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

private def firstTriangleHom : cycleGraph 3 →g G where
  toFun i := v (Fin.castLE (by decide) i)
  map_rel' {i j} hij := toSimpleGraph_adj.mpr (by
    fin_cases i <;> fin_cases j <;> simp_all [cycleGraph_adj'])

private theorem firstTriangleHom_apply (i : Fin 3) :
    firstTriangleHom i = v (Fin.castLE (by decide) i) := rfl

private theorem firstTriangleHom_injective : Function.Injective firstTriangleHom := by
  intro i j hij
  apply Fin.castLE_injective (m := 3) (n := 5) (by decide)
  simpa [firstTriangleHom_apply, Subtype.ext_iff] using hij

/-- The cycle around the first triangle. -/
private def firstCycle : G.Walk (firstTriangleHom 0) (firstTriangleHom 0) :=
  (cycleGraph.cycle 0).map firstTriangleHom

private theorem firstCycle_isCycle : firstCycle.IsCycle :=
  cycleGraph.isCycle_cycle.map firstTriangleHom_injective

private theorem mem_firstCycle_support_iff (x : V(graph)) :
    x ∈ firstCycle.support ↔ x ∈ firstTriangle := by
  rw [firstCycle, Walk.support_map, List.mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩
    fin_cases i <;> simp [firstTriangleHom, v, vertex]
  · intro hx
    rcases x with ⟨i, hi⟩
    fin_cases i
    · exact ⟨0, cycleGraph.mem_support_cycle 0, rfl⟩
    · exact ⟨1, cycleGraph.mem_support_cycle 1, rfl⟩
    · exact ⟨2, cycleGraph.mem_support_cycle 2, rfl⟩
    · simp at hx
    · simp at hx

/-- Every two vertices of the first triangle lie on a common cycle. -/
theorem exists_isCycle_mem_support_of_mem_firstTriangle {x y : V(graph)}
    (hx : x ∈ firstTriangle) (hy : y ∈ firstTriangle) :
    ∃ c : graph.toSimpleGraph.Walk x x, c.IsCycle ∧ y ∈ c.support := by
  have hxc : x ∈ firstCycle.support := (mem_firstCycle_support_iff x).2 hx
  refine ⟨firstCycle.rotate x hxc, firstCycle_isCycle.rotate hxc, ?_⟩
  rw [firstCycle.mem_support_rotate_iff x hxc]
  exact (mem_firstCycle_support_iff y).2 hy

/-- Vertex `1` of the first triangle and edge `s(3, 4)` of the second triangle do not lie on a
common cycle. -/
private theorem not_exists_isCycle_vertex_one_mem_edges_three_four :
    ¬∃ c : graph.toSimpleGraph.Walk (vertex 1) (vertex 1),
      c.IsCycle ∧ s(vertex 3, vertex 4) ∈ c.edges := by
  rintro ⟨c, hc, hedge⟩
  have hthree : v 3 ∈ c.support := c.fst_mem_support_of_mem_edges hedge
  have hzero_first : v 0 ∈ firstTriangle := by simp [v]
  have hzero_second : v 0 ∈ secondTriangle := by simp [v]
  have hone_first : v 1 ∈ firstTriangle := by simp [v]
  have hthree_second : v 3 ∈ secondTriangle := by simp [v]
  have key := isBlock_firstTriangle.mem_support_of_ne isBlock_secondTriangle
    firstTriangle_ne_secondTriangle hzero_first hzero_second hone_first hthree_second
  have hzero_take : v 0 ∈ (c.takeUntil (v 3) hthree).support := key _
  have hzero_drop : v 0 ∈ (c.dropUntil (v 3) hthree).reverse.support := key _
  have hdisjoint := hc.takeUntil_internallyDisjoint_dropUntil_reverse hthree
  rcases Walk.internallyDisjoint_def.mp hdisjoint (v 0) hzero_take hzero_drop with
    hzero_one | hzero_three
  · exact (by decide : (v 0 : V(graph)) ≠ v 1) hzero_one
  · exact (by decide : (v 0 : V(graph)) ≠ v 3) hzero_three

/-- The two-triangle graph is connected but not two-vertex-connected, and the explicit
vertex–edge obstruction above witnesses the failed common-cycle condition. -/
theorem
  connected_and_not_isVertexConnected_two_and_not_exists_isCycle_vertex_one_mem_edges_three_four :
    graph.toSimpleGraph.Connected ∧ ¬graph.toSimpleGraph.IsVertexConnected 2 ∧
      ¬∃ c : graph.toSimpleGraph.Walk (vertex 1) (vertex 1),
        c.IsCycle ∧ s(vertex 3, vertex 4) ∈ c.edges := by
  refine ⟨SimpleGraph.blockCutGraph_isTree_iff.mp blockCutGraph_isTree, ?_,
    not_exists_isCycle_vertex_one_mem_edges_three_four⟩
  intro htwo
  exact (isVertexConnected_two_iff.mp htwo).2.2 (vertex 0)
    (coe_sharedCutVertex ▸ sharedCutVertex.property)

end TauCeti.Examples.TrianglesSharingVertexCommonCycle
