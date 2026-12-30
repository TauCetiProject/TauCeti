/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.Combinatorics.ElectricalNetwork.EffectiveResistance
public import TauCeti.Combinatorics.SimpleGraph.RootedForest
public import TauCeti.Combinatorics.Tiling.Rectangle.Grid.Basic
public import TauCeti.Combinatorics.Tiling.Rectangle.Multigraph
public import TauCeti.Combinatorics.Tiling.Rectangle.SmithNetwork
import TauCeti.Combinatorics.Tiling.Rectangle.Poles
import TauCeti.Combinatorics.Tiling.Rectangle.Resistance

/-!
# The Smith network of a grid

The Smith network of a grid with `k` columns and `m` rows of tiles of width `u` and height `v` is a
path on the `m + 1` segments of the grid. The `k` tiles of a row are parallel wires of conductance
`u / v`, so consecutive segments are joined by the conductance `k u / v`
(`TauCeti.RectTiling.smithCond_gridSegment`), and the rows are in series.

* `TauCeti.RectTiling.pathGraphIsoSmithNetworkGrid`: the graph of the network is a path.
* `TauCeti.RectTiling.effResistance_grid`: the resistance between the top and the bottom edge is
  `m v / (k u)`, that of `m` resistors in series, each made of `k` parallel ones.
* `TauCeti.RectTiling.voltage_grid`: the voltage of the unit current from the top to the bottom
  edge grows linearly with the level.
* `TauCeti.RectTiling.sum_forestWeight_edgeCond_grid`: the total weight of the spanning trees is
  `(k u / v) ^ m`.
* `TauCeti.RectTiling.card_spanningTree_smithMultigraph_grid`: the multigraph with one wire per tile
  has `k ^ m` spanning trees, since each of them chooses one tile from each row.

## References

* R. L. Brooks, C. A. B. Smith, A. H. Stone and W. T. Tutte, *The dissection of rectangles
  into squares*, Duke Math. J. 7 (1940), 312–340, §1.1 and §3.1, for the network of a tiling and
  its spanning trees.
-/

public section

noncomputable section

open SimpleGraph

namespace TauCeti

namespace RectTiling

variable (k m : ℕ) [NeZero k] [NeZero m] {u v : ℝ} (hu : 0 < u) (hv : 0 < v)

/-- The `k` tiles of a row of a grid join the segment on top of the row to the segment below it,
and no other tile goes down from the one to the other. -/
@[simp] theorem downwardCond_gridSegment (p q : Fin (m + 1)) :
    (grid k m hu hv).downwardCond (gridSegment k m hu hv p) (gridSegment k m hu hv q) =
      if (q : ℕ) + 1 = p then k * (u / v) else 0 := by
  simp only [downwardCond_def, topOf_grid, bottomOf_grid, EmbeddingLike.apply_eq_iff_eq,
    aspectRatio_apply, grid_a, grid_b, Finset.sum_const, nsmul_eq_mul]
  split_ifs with h
  · have hrow : ({i | i.2.succ = p ∧ i.2.castSucc = q} : Finset (Fin k × Fin m)) =
        Finset.univ ×ˢ {⟨q, by omega⟩} := by
      ext ⟨r, s⟩
      simp only [Finset.mem_filter_univ, Finset.mem_product, Finset.mem_univ, Finset.mem_singleton,
        Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, true_and]
      omega
    simp [hrow]
  · rw [Finset.filter_false_of_mem, Finset.card_empty, Nat.cast_zero, zero_mul]
    rintro i - ⟨rfl, rfl⟩
    exact h rfl

/-- Consecutive segments of a grid are joined by the conductance `k u / v` of the `k` parallel tiles
between them, and no other segments are joined. -/
@[simp] theorem smithCond_gridSegment (p q : Fin (m + 1)) :
    (grid k m hu hv).smithCond (gridSegment k m hu hv p) (gridSegment k m hu hv q) =
      if (pathGraph (m + 1)).Adj p q then k * (u / v) else 0 := by
  simp only [smithCond_def, downwardCond_gridSegment, pathGraph_adj]
  split_ifs <;> first | omega | simp

/-- **The Smith network of a grid is a path**: its graph is the path graph on the segments, numbered
from the bottom. -/
def pathGraphIsoSmithNetworkGrid : pathGraph (m + 1) ≃g (grid k m hu hv).smithNetwork.graph where
  toEquiv := gridSegment k m hu hv
  map_rel_iff' {p q} := by
    have hc : 0 < k * (u / v) := mul_pos (Nat.cast_pos.2 (NeZero.pos k)) (div_pos hu hv)
    rw [ElectricalNetwork.graph_adj, smithNetwork_cond, smithCond_gridSegment,
      (gridSegment k m hu hv).injective.ne_iff]
    split_ifs with h
    · simp [h, hc, h.ne]
    · simp [h]

/-- The isomorphism from the path graph sends `s` to segment `s`. -/
@[simp] theorem pathGraphIsoSmithNetworkGrid_apply (s : Fin (m + 1)) :
    pathGraphIsoSmithNetworkGrid k m hu hv s = gridSegment k m hu hv s := (rfl)

/-- The graph of the Smith network of a grid is a tree. -/
theorem isTree_smithNetwork_grid : (grid k m hu hv).smithNetwork.graph.IsTree :=
  (pathGraphIsoSmithNetworkGrid k m hu hv).isTree_iff.1 (isTree_pathGraph_add_one m)

/-- The last and the first segment of a grid are the poles, carrying the top side of a tile at the
top edge and the bottom side of a tile at the bottom edge. -/
private theorem exists_poles_grid : ∃ i j,
    (grid k m hu hv).y i + (grid k m hu hv).b i = (grid k m hu hv).H ∧
      (grid k m hu hv).y j = 0 ∧
      gridSegment k m hu hv (Fin.last m) = (grid k m hu hv).topOf i ∧
      gridSegment k m hu hv 0 = (grid k m hu hv).bottomOf j := by
  obtain ⟨i, hi⟩ := (grid k m hu hv).exists_y_add_b_eq_H
  obtain ⟨j, hj⟩ := (grid k m hu hv).exists_y_eq_zero
  exact ⟨i, j, hi, hj, (level_eq_H_iff _ hi).1 (by simp), (level_eq_zero_iff _ hj).1 (by simp)⟩

/-- **Series and parallel resistors.** Between the top and the bottom edge, a grid has effective
resistance `m v / (k u)`. -/
@[simp] theorem effResistance_grid :
    (grid k m hu hv).smithNetwork.effResistance (gridSegment k m hu hv (Fin.last m))
      (gridSegment k m hu hv 0) = m * v / (k * u) := by
  obtain ⟨i, j, hi, hj, hti, hbj⟩ := exists_poles_grid k m hu hv
  rw [hti, hbj, effResistance_smithNetwork _ hi hj, grid_H, grid_W]

/-- The voltage of the unit current from the top to the bottom edge of a grid is `s v / (k u)` on
segment `s`. -/
@[simp] theorem voltage_grid (s : Fin (m + 1)) :
    (grid k m hu hv).smithNetwork.voltage (gridSegment k m hu hv (Fin.last m))
      (gridSegment k m hu hv 0) (gridSegment k m hu hv s) = s * v / (k * u) := by
  obtain ⟨i, j, hi, hj, hti, hbj⟩ := exists_poles_grid k m hu hv
  have h := level_eq_mul_voltage _ hi hj (gridSegment k m hu hv s)
  rw [level_gridSegment, grid_W] at h
  rw [hti, hbj, h, mul_div_cancel_left₀ _ (grid_W k m hu hv ▸ (grid k m hu hv).W_pos.ne')]

/-- Every edge of the Smith network of a grid carries the conductance `k u / v` of the `k` tiles of
a row. -/
private theorem edgeCond_grid_of_mem_edgeSet {e : Sym2 (grid k m hu hv).SmithVertex}
    (he : e ∈ (grid k m hu hv).smithNetwork.graph.edgeSet) :
    (grid k m hu hv).smithNetwork.edgeCond e = k * (u / v) := by
  induction e with | _ p q
  obtain ⟨p, rfl⟩ := (gridSegment k m hu hv).surjective p
  obtain ⟨q, rfl⟩ := (gridSegment k m hu hv).surjective q
  rw [mem_edgeSet] at he
  rw [ElectricalNetwork.edgeCond_mk, smithNetwork_cond, smithCond_gridSegment,
    ite_eq_left ((pathGraphIsoSmithNetworkGrid k m hu hv).map_adj_iff.1 he)]

/-- The Smith network of a grid with `m` rows has `m` edges. -/
private theorem card_edgeFinset_smithNetwork_grid
    [Fintype (grid k m hu hv).smithNetwork.graph.edgeSet] :
    (grid k m hu hv).smithNetwork.graph.edgeFinset.card = m := by
  have hcard := (isTree_smithNetwork_grid k m hu hv).card_edgeFinset
  rwa [card_smithVertex_grid, add_left_inj] at hcard

/-- **Spanning trees of a grid.** The total weight of the spanning trees of the Smith network of a
grid is `(k u / v) ^ m`. When the tiles are squares this is `k ^ m`, the number of ways to choose
one tile from each row. -/
theorem sum_forestWeight_edgeCond_grid [DecidableRel (grid k m hu hv).smithNetwork.graph.Adj] :
    ∑ T ∈ (grid k m hu hv).smithNetwork.graph.spanningTrees,
      forestWeight (grid k m hu hv).smithNetwork.edgeCond T = (k * (u / v)) ^ m := by
  rw [(isTree_smithNetwork_grid k m hu hv).spanningTrees_eq, Finset.sum_singleton,
    forestWeight_def]
  exact (Finset.prod_eq_pow_card fun e he =>
    edgeCond_grid_of_mem_edgeSet k m hu hv (mem_edgeFinset.1 he)).trans
      (congrArg _ (card_edgeFinset_smithNetwork_grid k m hu hv))

/-- The Smith multigraph of a grid with `k` columns and `m` rows has `k ^ m` spanning trees, the
number of ways to choose one tile from each row. The shape of the tiles does not matter. -/
@[simp] theorem card_spanningTree_smithMultigraph_grid :
    Nat.card (grid k m hu hv).smithMultigraph.SpanningTree = k ^ m := by
  classical
  rw [SerreGraph.card_spanningTree_ofEnds fun i _ =>
      (grid k m hu hv).smithNetwork_adj_topOf_bottomOf i,
    (isTree_smithNetwork_grid k m hu hv).spanningTrees_eq, Finset.sum_singleton]
  refine (Finset.prod_eq_pow_card fun e he => ?_).trans
    (congrArg _ (card_edgeFinset_smithNetwork_grid k m hu hv))
  -- The conductance of an edge is `u / v` for each tile over it, and it is `k u / v` in total.
  have h := edgeCond_grid_of_mem_edgeSet k m hu hv (mem_edgeFinset.1 he)
  simp only [edgeCond_smithNetwork, aspectRatio_apply, grid_a, grid_b, Finset.sum_const,
    nsmul_eq_mul, mul_left_inj' (div_pos hu hv).ne'] at h
  exact_mod_cast h

end RectTiling

end TauCeti
