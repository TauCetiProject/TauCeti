/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.EffectiveResistance
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.MatrixTree
import TauCeti.Combinatorics.ElectricalNetwork.ResistanceMetric
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Spanning trees and effective resistance

The Laplacian of an electrical network is the weighted Laplacian of its graph, weighted by the
conductances of the edges; loops enter neither side. So the rooted-forest theorem applies to it:
the principal minor of the Laplacian off a set `R` of vertices is the total conductance weight of
the spanning forests of the network rooted at `R`, the weight of a forest being the product of the
conductances of its edges. Deleting the row and the column of one vertex, the determinant of the
grounded Laplacian is the total weight of the spanning trees.

**Kirchhoff's formula** follows by Cramer's rule. The effective resistance `R(a ↔ z)` is the
diagonal entry at `a` of the inverse of the grounded Laplacian at `z`, the principal minor at `a`
of the grounded Laplacian divided by its determinant. For `a ≠ z`, that minor is the weight of the
forests rooted at `{a, z}`, the spanning forests with two trees, one containing `a` and the other
`z`. Hence

`R(a ↔ z) = (∑_{F rooted at {a, z}} ∏_{e ∈ F} c e) / ∑_T ∏_{e ∈ T} c e`.

On a disconnected network both sides vanish: there is no spanning tree, and the effective
resistance takes its junk value `0`; so no connectivity is assumed.

The same forests give the voltage at every vertex. The voltage at `x` of the unit current from
`a` to `z ≠ a` is the weight of the forests rooted at `{a, z}` in which `x` lies in the tree of
`a`, divided by the total weight of the spanning trees. Writing `F(A | B)` for the weight of the
two-component forests separating the vertices of `A` from those of `B`, Kirchhoff's formula reads
`R(a ↔ z) Z = F(a, x | z) + F(a | x, z)`, `R(x ↔ z) Z = F(a, x | z) + F(x | a, z)` and
`R(a ↔ x) Z = F(x | a, z) + F(a | x, z)` for a third vertex `x`, with `Z` the total weight of the
spanning trees; the voltage `(R(a ↔ z) + R(x ↔ z) - R(a ↔ x)) / 2` is therefore `F(a, x | z) / Z`.

Deleting an edge `s(a, z)` from the spanning trees through it gives the forests rooted at
`{a, z}`. So a spanning tree drawn with probability proportional to its weight contains `s(a, z)`
with probability `c(a, z) R(a ↔ z)`. This holds for all `a`, `z`: for `a = z`, for nonadjacent
vertices and on a disconnected network both sides are `0`.

Weighting the spanning trees `T` by `∏_{e ∈ T} c e`, the total weight of the signed crossings of a
pair `(x, y)` by the paths of `T` from `a` to `z` is `c(x, y)` times the difference between the
weight of the forests rooted at `{a, z}` that join `x` to `a` and the weight of those that join `y`
to `a`. Together with the expression of the voltage at a vertex through the forests rooted at
`{a, z}`, this gives Kirchhoff's current theorem: the unit current from `a` to `z` is the expected
crossing of the path from `a` to `z` in a spanning tree drawn with probability proportional to its
weight.

## Main results

* `TauCeti.ElectricalNetwork.laplacian_eq_laplacian_weightMatrix`: the Laplacian of a network is
  the weighted Laplacian of its graph with the edge conductances as weights.
* `TauCeti.ElectricalNetwork.det_submatrix_laplacian`: the rooted-forest theorem for a network.
* `TauCeti.ElectricalNetwork.det_groundedLaplacian`: the determinant of the grounded Laplacian is
  the total weight of the spanning trees.
* `TauCeti.ElectricalNetwork.sum_forestWeight_edgeCond_pos_iff`: the total weight of the spanning
  trees is positive exactly on a connected network.
* `TauCeti.ElectricalNetwork.forestWeight_edgeCond_eq_one_of_cond_eq_one`,
  `TauCeti.ElectricalNetwork.sum_forestWeight_edgeCond_eq_numSpanningTrees_of_cond_eq_one`: if
  every edge has conductance `1`, every finite set of edges has weight `1`, and the total weight of
  the spanning trees is their number.
* `TauCeti.ElectricalNetwork.effResistance_eq_sum_rootedForests_div`: **Kirchhoff's formula** for
  the effective resistance.
* `TauCeti.ElectricalNetwork.voltage_eq_sum_rootedForests_div`: the voltage at every vertex
  through the forests rooted at the two terminals.
* `TauCeti.ElectricalNetwork.sum_forestWeight_edgeCond_mem_div`: the edge probabilities of a random
  spanning tree drawn with probability proportional to its weight.
* `TauCeti.ElectricalNetwork.sum_forestWeight_edgeCond_mul_pathCrossing`: the weighted sum over the
  spanning trees of the signed crossings of a pair, through the forests rooted at `{a, z}`.

## References

* G. Kirchhoff, *Ueber die Auflösung der Gleichungen, auf welche man bei der Untersuchung der
  linearen Vertheilung galvanischer Ströme geführt wird*, Ann. Phys. Chem. 72 (1847), 497–508.
* R. B. Bapat, *Graphs and Matrices*, 2nd ed., Springer, 2014, (10.3), with Theorem 4.7.
* D. A. Spielman, *Spectral and Algebraic Graph Theory*, author manuscript, 2025, Theorem 13.5.1.
* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  Chapter 4, on Kirchhoff's effective resistance formula and uniform spanning trees.
-/

public section

open Finset Matrix SimpleGraph

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [DecidableEq V] (N : ElectricalNetwork V) [DecidableRel N.graph.Adj]

/-- The entries of the weight matrix of the graph of a network, weighted by the edge
conductances: the conductance off the diagonal, and `0` on it. -/
private theorem weightMatrix_graph_edgeCond_apply (x y : V) :
    N.graph.weightMatrix N.edgeCond x y = if x = y then 0 else N.cond x y := by
  by_cases hxy : x = y
  · simp [hxy]
  by_cases h : N.graph.Adj x y
  · rw [weightMatrix_apply_of_adj h, edgeCond_mk]
    simp [hxy]
  · simp [hxy, N.cond_eq_zero_of_not_adj hxy h]

variable [Fintype V]

/-- **Networks as weighted graphs.** The Laplacian of a network is the weighted Laplacian of its
graph, with the conductances of the edges as weights. A loop contributes to neither side. -/
theorem laplacian_eq_laplacian_weightMatrix :
    N.laplacian = WeightedGraph.laplacian (N.graph.weightMatrix N.edgeCond) := by
  ext x y
  rcases eq_or_ne x y with rfl | hxy
  · rw [laplacian_apply_self, WeightedGraph.laplacian_apply_self, WeightedGraph.degree_def,
      weight_eq_sum]
    simp [weightMatrix_graph_edgeCond_apply, sum_ite, ← ne_eq, filter_ne, sum_erase_eq_sub]
  · simp [hxy, weightMatrix_graph_edgeCond_apply]

/-- **The rooted-forest theorem for a network.** The principal minor of the Laplacian of a network
on the vertices off `R` is the total weight `∑_F ∏_{e ∈ F} c e` of the spanning forests of the
network rooted at `R`, the weight of an edge being its conductance. -/
theorem det_submatrix_laplacian (R : Finset V) :
    (N.laplacian.submatrix (fun x : {x // x ∉ R} => x.val) fun x => x.val).det =
      ∑ F ∈ N.graph.rootedForests R, forestWeight N.edgeCond F := by
  rw [laplacian_eq_laplacian_weightMatrix, det_submatrix_laplacian_weightMatrix]

/-- **The matrix-tree theorem for a network.** The determinant of the grounded Laplacian at any
vertex is the total weight `∑_T ∏_{e ∈ T} c e` of the spanning trees of the network. -/
theorem det_groundedLaplacian (z : V) :
    (N.groundedLaplacian z).det = ∑ T ∈ N.graph.spanningTrees, forestWeight N.edgeCond T := by
  rw [← rootedForests_singleton z, ← det_submatrix_laplacian,
    ← det_submatrix_equiv_self (Equiv.subtypeEquivRight fun x => by simp :
      {x // x ∉ ({z} : Finset V)} ≃ {x // x ≠ z})]
  congr 1
  ext x y
  simp [groundedLaplacian_apply]

omit [DecidableEq V] in
/-- The weight `∏_{e ∈ F} c e` of a set of edges of a network is positive: every edge of the
graph of a network has positive conductance. -/
theorem forestWeight_edgeCond_pos {F : Finset (Sym2 V)} (hF : F ⊆ N.graph.edgeFinset) :
    0 < forestWeight N.edgeCond F :=
  forestWeight_pos fun _ he => N.edgeCond_pos_of_mem_edgeSet (mem_edgeFinset.1 (hF he))

omit [DecidableEq V] in
/-- The total weight `∑_T ∏_{e ∈ T} c e` of the spanning trees of a network is positive exactly
when the network is connected; otherwise there is no spanning tree and it is `0`. -/
theorem sum_forestWeight_edgeCond_pos_iff :
    0 < ∑ T ∈ N.graph.spanningTrees, forestWeight N.edgeCond T ↔ N.graph.Connected :=
  ⟨fun h => spanningTrees_nonempty_iff.1 (nonempty_of_sum_ne_zero h.ne'),
    fun h => sum_pos (fun _ hT => N.forestWeight_edgeCond_pos (mem_spanningTrees.1 hT).1)
      (spanningTrees_nonempty_iff.2 h)⟩

omit [DecidableEq V] [DecidableRel N.graph.Adj] [Fintype V] in
/-- If every edge of a network has conductance `1`, then every finite set of edges has weight
`1`. -/
theorem forestWeight_edgeCond_eq_one_of_cond_eq_one
    (h : ∀ ⦃x y⦄, N.graph.Adj x y → N.cond x y = 1) {F : Finset (Sym2 V)}
    (hF : (F : Set (Sym2 V)) ⊆ N.graph.edgeSet) : forestWeight N.edgeCond F = 1 := by
  refine forestWeight_eq_one fun e he => ?_
  have hadj := hF he
  induction e with | _ x y
  rw [edgeCond_mk]
  exact h hadj

omit [DecidableEq V] [DecidableRel N.graph.Adj] [Fintype V] in
/-- If every edge of a network has conductance `1`, the total weight of the spanning trees is their
number. -/
theorem sum_forestWeight_edgeCond_eq_numSpanningTrees_of_cond_eq_one
    [Fintype N.graph.edgeSet] (h : ∀ ⦃x y⦄, N.graph.Adj x y → N.cond x y = 1) :
    ∑ T ∈ N.graph.spanningTrees, forestWeight N.edgeCond T = N.graph.numSpanningTrees := by
  rw [numSpanningTrees_def, ← nsmul_one, ← sum_const]
  exact sum_congr rfl fun T hT =>
    N.forestWeight_edgeCond_eq_one_of_cond_eq_one h
      (Set.subset_toFinset.1 (mem_spanningTrees.1 hT).1)

/-- The principal minor at `a` of the grounded Laplacian at `z ≠ a` is the total weight of the
spanning forests rooted at `{a, z}`. -/
private theorem det_submatrix_groundedLaplacian {a z : V} (h : a ≠ z) :
    ((N.groundedLaplacian z).submatrix (fun x : {x // x ≠ (⟨a, h⟩ : {x // x ≠ z})} => x.val)
        fun x => x.val).det =
      ∑ F ∈ N.graph.rootedForests {a, z}, forestWeight N.edgeCond F := by
  -- The vertices off `{a, z}` are the vertices other than `a` among those other than `z`.
  let e : {x // x ∉ ({a, z} : Finset V)} ≃ {x // x ≠ (⟨a, h⟩ : {x // x ≠ z})} :=
    ((Equiv.subtypeSubtypeEquivSubtypeExists (· ≠ z) (· ≠ ⟨a, h⟩)).trans
      (Equiv.subtypeEquivRight fun x => by simp [Subtype.ext_iff, not_or, and_comm])).symm
  rw [← det_submatrix_laplacian, ← det_submatrix_equiv_self e]
  congr 1
  ext x y
  simp [e, groundedLaplacian_apply]

/-- **Kirchhoff's formula.** For distinct vertices `a` and `z`, the effective resistance
`R(a ↔ z)` is the total weight of the spanning forests rooted at `{a, z}`, those with two trees
separating `a` from `z`, divided by the total weight of the spanning trees, the weight of a forest
being the product of the conductances of its edges. On a disconnected network both sides are
`0`. -/
theorem effResistance_eq_sum_rootedForests_div {a z : V} (h : a ≠ z) :
    N.effResistance a z =
      (∑ F ∈ N.graph.rootedForests {a, z}, forestWeight N.edgeCond F) /
        ∑ T ∈ N.graph.spanningTrees, forestWeight N.edgeCond T := by
  -- Cramer's rule: a diagonal entry of the inverse is a principal minor over the determinant.
  rw [effResistance_def, N.voltage_apply_of_ne h h, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
    Ring.inverse_eq_inv, adjugate_apply_self_eq_det_submatrix, det_groundedLaplacian,
    det_submatrix_groundedLaplacian, inv_mul_eq_div]

/-- **The voltage through two-component forests.** For distinct vertices `a` and `z` and every
vertex `x`, the voltage at `x` of the unit current from `a` to `z` is the total weight of the
spanning forests rooted at `{a, z}` in which `x` is joined to `a`, divided by the total weight of
the spanning trees, the weight of a forest being the product of the conductances of its edges. At
`x = a` this is Kirchhoff's formula for `R(a ↔ z)`, and at `x = z` both sides are `0`. On a
disconnected network both sides are `0`. -/
theorem voltage_eq_sum_rootedForests_div {a z : V} (h : a ≠ z) (x : V) :
    N.voltage a z x =
      (∑ F ∈ N.graph.rootedForests {a, z} with
          (fromEdgeSet ((F : Finset (Sym2 V)) : Set (Sym2 V))).Reachable x a,
          forestWeight N.edgeCond F) /
        ∑ T ∈ N.graph.spanningTrees, forestWeight N.edgeCond T := by
  rcases eq_or_ne x a with rfl | hxa
  · rw [filter_true_of_mem fun _ _ => .rfl, ← effResistance_eq_sum_rootedForests_div N h,
      effResistance_def]
  rcases eq_or_ne x z with rfl | hxz
  · -- No forest rooted at `{a, x}` joins `x` to `a`.
    rw [filter_false_of_mem fun F hF hxa' =>
      (reachable_iff_not_reachable_of_mem_rootedForests_pair hF h x).1 hxa' .rfl]
    simp
  -- Kirchhoff's formula for the three pairs among `a`, `x`, `z`, each family of forests split by
  -- the side of the third vertex; the three parts are shared between the pairs.
  have hB : {F ∈ N.graph.rootedForests {a, x} |
      (fromEdgeSet ((F : Finset (Sym2 V)) : Set (Sym2 V))).Reachable z x} =
      {F ∈ N.graph.rootedForests {a, z} |
        (fromEdgeSet ((F : Finset (Sym2 V)) : Set (Sym2 V))).Reachable x z} := by
    rw [pair_comm a x, pair_comm a z, filter_rootedForests_pair_reachable_eq h.symm hxa]
  have hC : {F ∈ N.graph.rootedForests {a, x} |
      (fromEdgeSet ((F : Finset (Sym2 V)) : Set (Sym2 V))).Reachable z a} =
      {F ∈ N.graph.rootedForests {x, z} |
        (fromEdgeSet ((F : Finset (Sym2 V)) : Set (Sym2 V))).Reachable a z} := by
    rw [pair_comm x z, filter_rootedForests_pair_reachable_eq hxz.symm hxa.symm]
  have hR₁ := N.effResistance_eq_sum_rootedForests_div h
  have hR₂ := N.effResistance_eq_sum_rootedForests_div hxz
  have hR₃ := N.effResistance_eq_sum_rootedForests_div hxa.symm
  rw [sum_rootedForests_pair_eq_add _ h x] at hR₁
  rw [sum_rootedForests_pair_eq_add _ hxz a,
    ← filter_rootedForests_pair_reachable_eq h hxz] at hR₂
  rw [sum_rootedForests_pair_eq_add _ hxa.symm z, hB, hC] at hR₃
  rw [N.voltage_eq_effResistance, hR₁, hR₂, hR₃]
  ring

/-- **Edge probabilities of a random spanning tree.** A spanning tree drawn with probability
proportional to its weight, the product of the conductances of its edges, contains the pair
`s(a, z)` with probability `c(a, z) R(a ↔ z)`. For `a = z`, for nonadjacent `a` and `z`, and on a
disconnected network both sides are `0`. -/
theorem sum_forestWeight_edgeCond_mem_div (a z : V) :
    (∑ T ∈ N.graph.spanningTrees with s(a, z) ∈ T, forestWeight N.edgeCond T) /
        ∑ T ∈ N.graph.spanningTrees, forestWeight N.edgeCond T =
      N.cond a z * N.effResistance a z := by
  by_cases h : N.graph.Adj a z
  · rw [sum_filter_spanningTrees_eq_mul_sum_rootedForests _ h, edgeCond_mk, mul_div_assoc,
      N.effResistance_eq_sum_rootedForests_div h.ne]
  -- Otherwise no spanning tree contains `s(a, z)`, and `c(a, z) R(a ↔ z) = 0`.
  have hT : ∑ T ∈ N.graph.spanningTrees with s(a, z) ∈ T, forestWeight N.edgeCond T = 0 := by
    refine sum_eq_zero fun T hT => absurd ?_ h
    rw [mem_filter, mem_spanningTrees] at hT
    exact N.graph.mem_edgeSet.1 (mem_edgeFinset.1 (hT.1.1 hT.2))
  rcases eq_or_ne a z with rfl | haz
  · simp [hT]
  simp [hT, N.cond_eq_zero_of_not_adj haz h]

/-- **The tree side of Kirchhoff's current theorem.** For all vertices `a`, `z`, `x`, `y`, the sum
over the spanning trees `T`, weighted by `∏_{e ∈ T} c e`, of the signed crossing of `(x, y)` by
the path of `T` from `a` to `z` is `c(x, y)` times the difference between the weights of the forests
rooted at `{a, z}` that join `x` to `a` and of those that join `y` to `a`. Dividing by the total
weight of the spanning trees, the left side is the expected crossing under the weighted uniform
spanning tree, and the forest formula for voltages turns the right side into the current
`c(x, y) (v x - v y)` of the unit current from `a` to `z`. No hypothesis is needed: when `s(x, y)`
is not an edge of the network both sides are `0`. -/
theorem sum_forestWeight_edgeCond_mul_pathCrossing (a z x y : V) :
    ∑ T ∈ N.graph.spanningTrees, forestWeight N.edgeCond T * pathCrossing T a z x y =
      N.cond x y * (∑ F ∈ N.graph.rootedForests {a, z} with
          (fromEdgeSet ((F : Finset (Sym2 V)) : Set (Sym2 V))).Reachable x a,
          forestWeight N.edgeCond F -
        ∑ F ∈ N.graph.rootedForests {a, z} with
          (fromEdgeSet ((F : Finset (Sym2 V)) : Set (Sym2 V))).Reachable y a,
          forestWeight N.edgeCond F) := by
  by_cases h : N.graph.Adj x y
  · rw [sum_forestWeight_mul_pathCrossing _ h, edgeCond_mk]
  -- Otherwise no spanning tree contains `s(x, y)`, and `c(x, y) = 0` or `x = y`.
  rw [sum_eq_zero fun T hT => by
    rw [pathCrossing_of_notMem (fun hs => h (N.graph.mem_edgeSet.1
      (mem_edgeFinset.1 ((mem_spanningTrees.1 hT).1 hs)))), Int.cast_zero, mul_zero]]
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · simp [N.cond_eq_zero_of_not_adj hxy h]

end TauCeti.ElectricalNetwork
