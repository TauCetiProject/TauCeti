/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Bipartite
import TauCeti.Combinatorics.CombinatorialMap.Connectivity
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic

/-!
# Distances in the graph of a bipartite combinatorial map

Graph distances are those of `TauCeti.CombinatorialMap.graph`. In a bipartite map the two ends of
an edge lie at distances differing by exactly `1` from any vertex of their connected component.
This is how the distance to a marked vertex orients the edges of a pointed bipartite map, for
instance the edges of a pointed quadrangulation.

## Main statements

* `TauCeti.CombinatorialMap.IsBipartite.dist_graph_vertexOf_α_eq_add_one_or`,
  `TauCeti.CombinatorialMap.IsConnected.dist_graph_vertexOf_α_eq_add_one_or`: in a bipartite map,
  the distances of the two ends of an edge to a vertex of their component differ by exactly `1`.

## References

* J.-F. Marckert, G. Miermont, *Invariance principles for random bipartite planar maps*, Ann.
  Probab. 35 (2007), 1642-1705, arXiv:math/0504110v3, p. 4 (distances to the marked vertex across
  an edge of a bipartite map).
-/

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} {M : CombinatorialMap D}

/-- **Distances across an edge of a bipartite map.** In a bipartite map, if the vertex of `d` is
joined by a path to `v`, then the distances to `v` of the two ends of the edge of `d` differ by
exactly `1`. -/
theorem IsBipartite.dist_graph_vertexOf_α_eq_add_one_or (hM : M.IsBipartite) {v : M.Vertex}
    {d : D} (hr : M.graph.Reachable (M.vertexOf d) v) :
    M.graph.dist (M.vertexOf (M.α d)) v = M.graph.dist (M.vertexOf d) v + 1 ∨
      M.graph.dist (M.vertexOf d) v = M.graph.dist (M.vertexOf (M.α d)) v + 1 := by
  rw [SimpleGraph.dist_comm (u := M.vertexOf d), SimpleGraph.dist_comm (u := M.vertexOf (M.α d))]
  exact (hM.isBipartite_graph.dist_eq_dist_add_one_of_adj_of_reachable v
    (M.graph_adj_iff_exists_dart.2 ⟨(hM.vertexOf_α_ne d).symm, d, rfl, rfl⟩) hr.symm).symm

/-- **Distances across an edge of a connected bipartite map.** In a connected bipartite map, the
distances to any vertex `v` of the two ends of an edge differ by exactly `1`. -/
theorem IsConnected.dist_graph_vertexOf_α_eq_add_one_or (hM : M.IsConnected)
    (hB : M.IsBipartite) (v : M.Vertex) (d : D) :
    M.graph.dist (M.vertexOf (M.α d)) v = M.graph.dist (M.vertexOf d) v + 1 ∨
      M.graph.dist (M.vertexOf d) v = M.graph.dist (M.vertexOf (M.α d)) v + 1 :=
  hB.dist_graph_vertexOf_α_eq_add_one_or (hM.graph_connected.preconnected _ _)

end CombinatorialMap

end TauCeti
