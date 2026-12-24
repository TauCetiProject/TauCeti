/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Connectivity
public import TauCeti.Examples.Combinatorics.CombinatorialMap.SmallMaps
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic
import TauCeti.GroupTheory.GroupAction.Closure

/-!
# Distances and bridges in small combinatorial maps

* The two vertices of the single edge are at distance `1`. Its edge is a bridge, the cut of either
  endpoint. The dual map is the loop, so the corresponding edge of the dual is a loop.
* A loop joins no two vertices: in the figure eight, which has one vertex, all distances are `0`.
* The digon, two parallel edges between two vertices, has its two vertices at distance `1`, but
  neither edge is a bridge: the cut of a vertex contains both edges. The edges of the dual are not
  loops.
* The map on the torus with one vertex and one face shows that planarity is needed for the
  characterization of bridges: the two darts of each edge lie in the same face, but no edge is a
  bridge, since every set of vertices has an empty cut.
* In the map made of two disjoint edges, no path joins the vertex of the dart `0` to the second
  edge. Its two ends are adjacent, but by convention both are at distance `0` from this vertex.
-/

public section

namespace TauCeti.Examples.MapConnectivity

open Equiv TauCeti.CombinatorialMap TauCeti.Examples.SmallMaps

/-! ### The single edge -/

private theorem vertexOf_singleEdge_ne : singleEdge.vertexOf 0 ≠ singleEdge.vertexOf 1 := by
  rw [Ne, vertexOf_eq_vertexOf_iff]
  decide

example : singleEdge.graph.dist (singleEdge.vertexOf 0) (singleEdge.vertexOf 1) = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.2 <|
    singleEdge.graph_adj_iff_exists_dart.2 ⟨vertexOf_singleEdge_ne, 0, rfl, rfl⟩

/-- The edge is the cut of either endpoint. -/
theorem edgeCut_singleEdge (d : Fin 2) :
    singleEdge.multigraph.edgeCut {singleEdge.vertexOf d} = {singleEdge.edgeOf d} := by
  ext e
  obtain ⟨x, rfl⟩ := singleEdge.edgeOf_surjective e
  simp only [(singleEdge.isLink_edgeOf x).mem_edgeCut_iff, Set.mem_singleton_iff,
    vertexOf_eq_vertexOf_iff, edgeOf_eq_edgeOf_iff]
  revert d x
  decide

/-- The edge of the single edge is a bridge. -/
theorem isBridge_singleEdge (d : Fin 2) : singleEdge.multigraph.IsBridge (singleEdge.edgeOf d) :=
  Graph.isEdgeCut_iff.2 ⟨_, edgeCut_singleEdge d⟩

-- The corresponding edge of the dual is a loop.
example (d : Fin 2) :
    singleEdge.dual.multigraph.IsLoopAt (singleEdge.dual.edgeOf d)
      (singleEdge.dual.vertexOf d) :=
  isPlanar_singleEdge.isEdgeCut_singleton_iff_dual_isLoopAt.1
    (isBridge_singleEdge d).isEdgeCut_singleton

/-! ### The figure eight -/

example (v w : figureEight.Vertex) : figureEight.graph.dist v w = 0 := by
  obtain ⟨d, rfl⟩ := figureEight.vertexOf_surjective v
  obtain ⟨d', rfl⟩ := figureEight.vertexOf_surjective w
  have h : figureEight.vertexOf d = figureEight.vertexOf d' := by
    rw [vertexOf_eq_vertexOf_iff, figureEight_σ]
    revert d d'
    decide
  rw [h, SimpleGraph.dist_self]

/-! ### The digon -/

private theorem vertexOf_digon_ne (d : Fin 4) :
    digon.vertexOf d ≠ digon.vertexOf (digon.α d) := by
  rw [Ne, vertexOf_eq_vertexOf_iff]
  revert d
  decide

example (d : Fin 4) : digon.graph.dist (digon.vertexOf d) (digon.vertexOf (digon.α d)) = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.2 <|
    digon.graph_adj_iff_exists_dart.2 ⟨vertexOf_digon_ne d, d, rfl, rfl⟩

-- Separating the two vertices cuts both edges.
example (d : Fin 4) : digon.multigraph.edgeCut {digon.vertexOf d} = Set.univ := by
  ext e
  obtain ⟨x, rfl⟩ := digon.edgeOf_surjective e
  simp only [(digon.isLink_edgeOf x).mem_edgeCut_iff, Set.mem_singleton_iff, Set.mem_univ,
    vertexOf_eq_vertexOf_iff]
  revert d x
  decide

/-- No edge of the digon is a bridge: its two darts lie in different faces. -/
theorem not_isBridge_digon (d : Fin 4) : ¬ digon.multigraph.IsBridge (digon.edgeOf d) := by
  rw [isPlanar_digon.isBridge_edgeOf_iff, faceOf_eq_faceOf_iff, facePerm_def]
  revert d
  decide

-- The two ends of each edge of the dual are different.
example (d : Fin 4) :
    ¬ digon.dual.multigraph.IsLoopAt (digon.dual.edgeOf d) (digon.dual.vertexOf d) := fun h ↦
  not_isBridge_digon d (isPlanar_digon.isEdgeCut_singleton_iff_dual_isLoopAt.2 h)

/-! ### The torus -/

-- In the map with rotation `(0 2 1 3)`, all darts lie in one face and start at one vertex. Every
-- cut is empty, so no edge is a bridge.
example : let M := ofFinFour (swap 0 2 * swap 2 1 * swap 1 3)
    (∀ d d', M.faceOf d = M.faceOf d') ∧ (∀ S, M.multigraph.edgeCut S = ∅) ∧
      ∀ e, ¬ M.multigraph.IsBridge e := by
  intro M
  have hloop (d : Fin 4) : M.multigraph.IsLoopAt (M.edgeOf d) (M.vertexOf d) := by
    rw [isLoopAt_edgeOf_iff, vertexOf_eq_vertexOf_iff]
    revert d
    decide
  refine ⟨fun d d' ↦ ?_, fun S ↦ Set.eq_empty_iff_forall_notMem.2 fun e ↦ ?_, fun e ↦ ?_⟩
  · rw [faceOf_eq_faceOf_iff, facePerm_def]
    revert d d'
    decide
  · obtain ⟨d, rfl⟩ := M.edgeOf_surjective e
    exact (hloop d).notMem_edgeCut
  · obtain ⟨d, rfl⟩ := M.edgeOf_surjective e
    exact (hloop d).not_isBridge

/-! ### Two disjoint edges -/

private theorem not_reachable_twoEdges {d : Fin 4} (hd : 2 ≤ d) :
    ¬ twoEdges.graph.Reachable (twoEdges.vertexOf 0) (twoEdges.vertexOf d) := by
  rw [reachable_vertexOf_iff, MulAction.mem_orbit_iff]
  rintro ⟨⟨g, hg⟩, h⟩
  rw [Subgroup.mk_smul] at h
  rw [← closure_pair_eq_cartographicGroup] at hg
  -- No word in `σ` and `α` leaves the set `{2, 3}`.
  have hinv := apply_eq_of_mem_closure (f := fun x : Fin 4 ↦ decide (2 ≤ x))
    (by rintro g (rfl | rfl) x <;> revert x <;> decide) hg d
  simp [h, hd] at hinv

example : ¬ twoEdges.IsConnected := by
  rw [isConnected_iff_graph_connected]
  exact fun h ↦ not_reachable_twoEdges (d := 2) (by decide) (h.preconnected _ _)

-- The two ends of the second edge are adjacent, and both at distance `0` from the vertex of the
-- dart `0`.
example : twoEdges.graph.Adj (twoEdges.vertexOf 2) (twoEdges.vertexOf 3) ∧
    twoEdges.graph.dist (twoEdges.vertexOf 0) (twoEdges.vertexOf 2) = 0 ∧
    twoEdges.graph.dist (twoEdges.vertexOf 0) (twoEdges.vertexOf 3) = 0 := by
  refine ⟨twoEdges.graph_adj_iff_exists_dart.2 ⟨?_, 2, rfl, rfl⟩,
    SimpleGraph.dist_eq_zero_of_not_reachable (not_reachable_twoEdges (by decide)),
    SimpleGraph.dist_eq_zero_of_not_reachable (not_reachable_twoEdges (by decide))⟩
  rw [Ne, vertexOf_eq_vertexOf_iff]
  decide

end TauCeti.Examples.MapConnectivity
