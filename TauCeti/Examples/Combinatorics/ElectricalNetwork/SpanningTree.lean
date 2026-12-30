/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
public import TauCeti.Combinatorics.ElectricalNetwork.SpanningTree
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.TransferCurrent

/-!
# Voltages through two-component forests on small networks

The voltage at `x` of the unit current from `a` to `z ≠ a` is the weight of the spanning forests
rooted at `{a, z}` in which `x` is joined to `a`, over the weight `Z` of the spanning trees
(`TauCeti.ElectricalNetwork.voltage_eq_sum_rootedForests_div`). This file evaluates both sides on
networks with three vertices.

* On the vertices `0, 1, 2`, with `01` and `12` edges, the forests rooted at `{0, 2}` are `{01}` and
  `{12}`, and `1` is joined to `0` only in `{01}`.
* On every network on `0, 1, 2`, the voltage of the unit current from `0` to `2` is
  `(c(0, 1) + c(1, 2)) / Z` at `0` and `c(0, 1) / Z` at `1`, where
  `Z = c(0, 1) c(0, 2) + c(0, 1) c(1, 2) + c(0, 2) c(1, 2)`.
* Unit path `0 — 1 — 2`: `Z = 1`, and the voltages at `0` and `1` are `2 = R(0 ↔ 2)` and `1`.
* Triangle with `c(0, 1) = 1`, `c(1, 2) = 2` and `c(0, 2) = 3`: the forests have weights `1` and
  `2`, `Z = 11`, and the voltages at `0` and `1` are `3/11` and `1/11`.
* The terminals must be distinct. For `a = z` the forests rooted at `{a}` are the spanning trees and
  each of them joins `x` to `a`, so on a connected network the quotient is `1`, while the voltage
  is `0`.

## References

* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  Chapter 4.
-/

public section

open Finset SimpleGraph

namespace TauCeti.Examples.ElectricalNetworkSpanningTree

open TauCeti ElectricalNetwork ElectricalNetworkCommuteTime ElectricalNetworkTransferCurrent

/-! ### Three vertices -/

/-- The two roots `0` and `2` are all vertices but `1`. -/
private theorem zero_two_eq_univ_erase : ({0, 2} : Finset (Fin 3)) = univ.erase 1 := by decide

/-- On the vertices `0, 1, 2`, with `01` and `12` edges, the forests rooted at `{0, 2}` are the two
single edges `01` and `12`, whether or not `02` is an edge. -/
theorem rootedForests_zero_two {G : SimpleGraph (Fin 3)} [Fintype G.edgeSet] (h01 : G.Adj 0 1)
    (h12 : G.Adj 1 2) : G.rootedForests {0, 2} = {{s(0, 1)}, {s(1, 2)}} := by
  classical
  have hN : G.neighborFinset 1 = {0, 2} := by
    ext y
    fin_cases y <;> simp [h01.symm, h12]
  rw [zero_two_eq_univ_erase, rootedForests_univ_erase, hN,
    image_insert, image_singleton, Sym2.eq_swap]

/-- The single edge `s(1, y)` joins `1` to `0` exactly when `y = 0`. -/
private theorem reachable_singleton_iff {y : Fin 3} (hy : y ≠ 1) :
    (fromEdgeSet (({s(1, y)} : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3)))).Reachable 1 0 ↔
      y = 0 := by
  have h1y : (fromEdgeSet (({s(1, y)} : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3)))).Reachable
      1 y := ((fromEdgeSet_adj _).2 ⟨by simp, hy.symm⟩).reachable
  -- `{s(1, y)}` is a forest rooted at `{0, 2}`, so it joins `1` to only one root.
  have hF : {s(1, y)} ∈ (⊤ : SimpleGraph (Fin 3)).rootedForests (univ.erase 1) := by
    rw [rootedForests_univ_erase]
    exact mem_image_of_mem _ (by simpa using hy)
  refine ⟨fun h => ((mem_rootedForests.1 hF).2.2 1).unique
    ⟨mem_erase.2 ⟨hy, mem_univ y⟩, h1y⟩ ⟨by decide, h⟩, ?_⟩
  rintro rfl
  exact h1y

/-- Of the two forests `{01}` and `{12}` rooted at `{0, 2}`, only `{01}` joins `1` to `0`. -/
theorem filter_rootedForests_zero_two {G : SimpleGraph (Fin 3)} [Fintype G.edgeSet]
    (h01 : G.Adj 0 1) (h12 : G.Adj 1 2)
    [DecidablePred fun F : Finset (Sym2 (Fin 3)) =>
      (fromEdgeSet (F : Set (Sym2 (Fin 3)))).Reachable 1 0] :
    {F ∈ G.rootedForests {0, 2} |
      (fromEdgeSet ((F : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3)))).Reachable 1 0} =
      {{s(0, 1)}} := by
  rw [rootedForests_zero_two h01 h12, filter_insert, filter_singleton, Sym2.eq_swap,
    ite_eq_left ((reachable_singleton_iff (by decide)).2 rfl),
    ite_eq_right (mt (reachable_singleton_iff (by decide)).1 (by decide)), insert_empty_eq]

section

variable (N : ElectricalNetwork (Fin 3)) [DecidableRel N.graph.Adj]

/-- The total weight of the spanning trees of a network on `0, 1, 2`, one term for each pair of
edges. Terms with a pair of conductance `0` vanish. -/
theorem sum_forestWeight_edgeCond_fin_three :
    ∑ T ∈ N.graph.spanningTrees, forestWeight N.edgeCond T =
      N.cond 0 1 * N.cond 0 2 + N.cond 0 1 * N.cond 1 2 + N.cond 0 2 * N.cond 1 2 := by
  -- The grounded Laplacian at `2`, with rows and columns `0` and `1`.
  rw [← N.det_groundedLaplacian 2, ← Matrix.det_submatrix_equiv_self (finSuccAboveEquiv 2),
    Matrix.det_fin_two]
  have h0 : (finSuccAboveEquiv (2 : Fin 3) 0 : Fin 3) = 0 := by decide
  have h1 : (finSuccAboveEquiv (2 : Fin 3) 1 : Fin 3) = 1 := by decide
  simp only [Matrix.submatrix_apply, groundedLaplacian_apply, h0, h1, laplacian_apply_self,
    N.laplacian_apply_of_ne (show (0 : Fin 3) ≠ 1 by decide),
    N.laplacian_apply_of_ne (show (1 : Fin 3) ≠ 0 by decide), weight_eq_sum, Fin.sum_univ_three,
    N.symm 1 0]
  ring

/-- The forests rooted at `{0, 2}` have total weight `c(0, 1) + c(1, 2)`. -/
theorem sum_rootedForests_zero_two :
    ∑ F ∈ N.graph.rootedForests {0, 2}, forestWeight N.edgeCond F = N.cond 0 1 + N.cond 1 2 := by
  rw [zero_two_eq_univ_erase, rootedForests_univ_erase,
    sum_image fun _ _ _ _ h => Sym2.congr_right.1 (singleton_injective h)]
  simp only [forestWeight_singleton, edgeCond_mk]
  -- Vertices that are not neighbours of `1` contribute conductance `0`.
  rw [N.symm 0 1, ← sum_pair (show (0 : Fin 3) ≠ 2 by decide), zero_two_eq_univ_erase]
  refine sum_subset (fun y hy => mem_erase.2 ⟨((mem_neighborFinset _ _ _).1 hy).ne', mem_univ y⟩)
    fun y hy h => N.cond_eq_zero_of_not_adj (ne_of_mem_erase hy).symm ?_
  rwa [mem_neighborFinset] at h

/-- The forests rooted at `{0, 2}` that join `1` to `0` have total weight `c(0, 1)`. -/
theorem sum_filter_rootedForests_zero_two :
    ∑ F ∈ N.graph.rootedForests {0, 2} with
        (fromEdgeSet ((F : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3)))).Reachable 1 0,
      forestWeight N.edgeCond F = N.cond 0 1 := by
  rw [zero_two_eq_univ_erase, rootedForests_univ_erase, filter_image,
    sum_image fun _ _ _ _ h => Sym2.congr_right.1 (singleton_injective h),
    filter_congr fun y hy =>
      reachable_singleton_iff ((mem_neighborFinset _ _ _).1 hy).ne', filter_eq', N.symm 0 1]
  split_ifs with h
  · simp
  · rw [sum_empty, N.cond_eq_zero_of_not_adj (by decide) (by rwa [mem_neighborFinset] at h)]

omit [DecidableRel N.graph.Adj] in
/-- **Voltages on three vertices.** On every network on `0, 1, 2`, the voltage of the unit current
from `0` to `2` is the weight `c(0, 1) + c(1, 2)` of the forests rooted at `{0, 2}` at `0`, and the
weight `c(0, 1)` of those that join `1` to `0` at `1`, both over the weight of the spanning trees.
On a disconnected network the denominator is `0`, and so is every voltage. -/
theorem voltage_zero_two :
    N.voltage 0 2 = ![
      (N.cond 0 1 + N.cond 1 2) /
        (N.cond 0 1 * N.cond 0 2 + N.cond 0 1 * N.cond 1 2 + N.cond 0 2 * N.cond 1 2),
      N.cond 0 1 /
        (N.cond 0 1 * N.cond 0 2 + N.cond 0 1 * N.cond 1 2 + N.cond 0 2 * N.cond 1 2),
      0] := by
  classical
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  rw [← sum_forestWeight_edgeCond_fin_three]
  ext x
  fin_cases x
  · simp [← effResistance_def, N.effResistance_eq_sum_rootedForests_div h02,
      sum_rootedForests_zero_two N]
  · simp [N.voltage_eq_sum_rootedForests_div h02, sum_filter_rootedForests_zero_two N]
  · simp

end

/-! ### The unit path -/

section UnitPath

variable [DecidableRel unitPath.graph.Adj]

/-- The spanning trees of the unit path `0 — 1 — 2` have total weight `1`: the path is the only
one. -/
theorem sum_forestWeight_edgeCond_unitPath :
    ∑ T ∈ unitPath.graph.spanningTrees, forestWeight unitPath.edgeCond T = 1 := by
  simp [sum_forestWeight_edgeCond_fin_three, unitPath_cond]

/-- **The forests of the unit path.** The forests rooted at `{0, 2}` are `{01}` and `{12}`, of
weight `1` each. Both have `0` on the side of `0`, and `{01}` alone has `1` on that side: the
weights are `2` and `1`. As the only spanning tree has weight `1`, these are the voltages at `0` and
`1` of the unit current from `0` to `2`, and the first is `R(0 ↔ 2) = 2`. -/
theorem sum_rootedForests_unitPath :
    ∑ F ∈ unitPath.graph.rootedForests {0, 2}, forestWeight unitPath.edgeCond F = 2 ∧
      ∑ F ∈ unitPath.graph.rootedForests {0, 2} with
          (fromEdgeSet ((F : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3)))).Reachable 1 0,
        forestWeight unitPath.edgeCond F = 1 := by
  rw [sum_rootedForests_zero_two, sum_filter_rootedForests_zero_two]
  constructor <;> norm_num [unitPath_cond]

end UnitPath

/-! ### The weighted triangle -/

section WeightedTriangle

variable [DecidableRel weightedTriangle.graph.Adj]

/-- The three spanning trees of the triangle with `c(0, 1) = 1`, `c(1, 2) = 2` and `c(0, 2) = 3`
have total weight `3 + 2 + 6 = 11`. -/
theorem sum_forestWeight_edgeCond_weightedTriangle :
    ∑ T ∈ weightedTriangle.graph.spanningTrees, forestWeight weightedTriangle.edgeCond T = 11 := by
  rw [sum_forestWeight_edgeCond_fin_three]
  norm_num [weightedTriangle_cond]

/-- **The forests of the weighted triangle.** The forests rooted at `{0, 2}` are `{01}`, of weight
`1`, and `{12}`, of weight `2`. Both have `0` on the side of `0`, and `{01}` alone has `1` on that
side: the weights are `3` and `1`. Dividing them by the weight `11` of the spanning trees gives the
voltages `3/11` and `1/11` of `voltage_weightedTriangle_zero_two`. -/
theorem sum_rootedForests_weightedTriangle :
    ∑ F ∈ weightedTriangle.graph.rootedForests {0, 2},
        forestWeight weightedTriangle.edgeCond F = 3 ∧
      ∑ F ∈ weightedTriangle.graph.rootedForests {0, 2} with
          (fromEdgeSet ((F : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3)))).Reachable 1 0,
        forestWeight weightedTriangle.edgeCond F = 1 := by
  rw [sum_rootedForests_zero_two, sum_filter_rootedForests_zero_two]
  constructor <;> norm_num [weightedTriangle_cond]

end WeightedTriangle

/-! ### Equal terminals -/

section EqualTerminals

variable {V : Type*} [Fintype V] [DecidableEq V] (N : ElectricalNetwork V)
  [DecidableRel N.graph.Adj]

/-- For equal terminals the quotient of the forest formula is `1` on a connected network: the
forests rooted at `{a}` are the spanning trees, and each of them joins every vertex `x` to `a`. -/
theorem sum_rootedForests_div_eq_one (hN : N.graph.Connected) (a x : V) :
    (∑ F ∈ N.graph.rootedForests {a, a} with
        (fromEdgeSet ((F : Finset (Sym2 V)) : Set (Sym2 V))).Reachable x a,
        forestWeight N.edgeCond F) /
      ∑ T ∈ N.graph.spanningTrees, forestWeight N.edgeCond T = 1 := by
  rw [pair_eq_singleton, rootedForests_singleton, filter_true_of_mem fun T hT =>
    (mem_spanningTrees.1 hT).2.connected.preconnected x a]
  exact div_self (N.sum_forestWeight_edgeCond_pos_iff.2 hN).ne'

/-- **Distinct terminals are needed.** On a connected network the forest formula for the voltage
fails for `a = z` at every vertex: the voltage is `0` and the quotient is `1`. -/
theorem voltage_self_ne_sum_rootedForests_div (hN : N.graph.Connected) (a x : V) :
    N.voltage a a x ≠
      (∑ F ∈ N.graph.rootedForests {a, a} with
          (fromEdgeSet ((F : Finset (Sym2 V)) : Set (Sym2 V))).Reachable x a,
          forestWeight N.edgeCond F) /
        ∑ T ∈ N.graph.spanningTrees, forestWeight N.edgeCond T := by
  rw [sum_rootedForests_div_eq_one N hN, voltage_self]
  simp

end EqualTerminals

end TauCeti.Examples.ElectricalNetworkSpanningTree
