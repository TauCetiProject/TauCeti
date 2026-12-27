/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Bipartite
import TauCeti.Combinatorics.CombinatorialMap.Connectivity
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import TauCeti.Combinatorics.SimpleGraph.Metric

/-!
# Distances in the graph of a combinatorial map

Graph distances are those of `TauCeti.CombinatorialMap.graph`. In a bipartite map the two ends of
an edge lie at distances differing by exactly `1` from any vertex of their connected component.
This is how the distance to a marked vertex orients the edges of a pointed bipartite map, for
instance the edges of a pointed quadrangulation.

The distances to a vertex `v` are also integer labels on the darts, where the label of a dart is the
distance from its vertex to `v` (`TauCeti.CombinatorialMap.distLabel`). These labels are constant
around each vertex. In a connected map every vertex other than `v` has a neighbour with a smaller
label, and in a connected bipartite map the labels change by exactly `1` along each edge.

## Main definitions

* `TauCeti.CombinatorialMap.distLabel`: the distance to a given vertex, as an integer label on the
  darts.

## Main statements

* `TauCeti.CombinatorialMap.IsBipartite.dist_graph_vertexOf_α_eq_add_one_or`,
  `TauCeti.CombinatorialMap.IsConnected.dist_graph_vertexOf_α_eq_add_one_or`: in a bipartite map,
  the distances of the two ends of an edge to a vertex of their component differ by exactly `1`.
* `TauCeti.CombinatorialMap.IsConnected.abs_distLabel_α_sub`,
  `TauCeti.CombinatorialMap.IsConnected.exists_distLabel_α_lt`: the distance labels change by
  exactly `1` along the edges of a connected bipartite map, and decrease along some edge at each
  vertex of a connected map other than `v`.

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

/-! ### Distances as labels -/

variable (M) in
/-- The distance to the vertex `v`, as an integer label on the darts: the label of the dart `d` is
the distance in the graph of `M` from the vertex of `d` to `v`. It is `0` if they lie in different
components. -/
noncomputable def distLabel (v : M.Vertex) (d : D) : ℤ := M.graph.dist (M.vertexOf d) v

variable (M) in
/-- The label of `d` is the distance from the vertex of `d` to `v`. -/
theorem distLabel_apply (v : M.Vertex) (d : D) :
    M.distLabel v d = M.graph.dist (M.vertexOf d) v := (rfl)

variable (M) in
/-- The distance labels are constant around each vertex. -/
@[simp]
theorem distLabel_σ (v : M.Vertex) (d : D) : M.distLabel v (M.σ d) = M.distLabel v d := by
  rw [distLabel_apply, distLabel_apply, vertexOf_σ]

/-- In a bipartite map, if the vertex of `d` is joined by a path to `v`, then the distance labels
change by exactly `1` along the edge of `d`. -/
theorem IsBipartite.abs_distLabel_α_sub (hM : M.IsBipartite) {v : M.Vertex} {d : D}
    (hr : M.graph.Reachable (M.vertexOf d) v) :
    |M.distLabel v (M.α d) - M.distLabel v d| = 1 := by
  rw [abs_eq zero_le_one, distLabel_apply, distLabel_apply]
  have := hM.dist_graph_vertexOf_α_eq_add_one_or hr
  omega

/-- In a connected bipartite map, the distance labels change by exactly `1` along each edge. -/
theorem IsConnected.abs_distLabel_α_sub (hM : M.IsConnected) (hB : M.IsBipartite) (v : M.Vertex)
    (d : D) : |M.distLabel v (M.α d) - M.distLabel v d| = 1 :=
  hB.abs_distLabel_α_sub (hM.graph_connected.preconnected _ _)

/-- A vertex other than `v` that is joined by a path to `v` has a neighbour closer to `v`. -/
theorem exists_distLabel_α_lt {v : M.Vertex} {d : D} (hr : M.graph.Reachable (M.vertexOf d) v)
    (hd : M.vertexOf d ≠ v) :
    ∃ e, M.vertexOf e = M.vertexOf d ∧ M.distLabel v (M.α e) < M.distLabel v e := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (hr.dist_eq_zero_iff.not.2 hd)
  obtain ⟨u, hu, hun⟩ := SimpleGraph.exists_adj_dist_eq hn
  obtain ⟨-, e, he, rfl⟩ := M.graph_adj_iff_exists_dart.1 hu
  refine ⟨e, he, ?_⟩
  rw [distLabel_apply, distLabel_apply, he]
  omega

/-- In a connected map, every vertex other than `v` has a neighbour closer to `v`. -/
theorem IsConnected.exists_distLabel_α_lt (hM : M.IsConnected) {v : M.Vertex} {d : D}
    (hd : M.vertexOf d ≠ v) :
    ∃ e, M.vertexOf e = M.vertexOf d ∧ M.distLabel v (M.α e) < M.distLabel v e :=
  CombinatorialMap.exists_distLabel_α_lt (hM.graph_connected.preconnected _ _) hd

end CombinatorialMap

end TauCeti
