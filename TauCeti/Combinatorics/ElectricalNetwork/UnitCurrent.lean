/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.TransferCurrent
public import TauCeti.Combinatorics.ElectricalNetwork.UniformSpanningTree

/-!
# Kirchhoff's current theorem

In a spanning tree `T` of a network exactly one path leads from a vertex `a` to a vertex `z`.
Kirchhoff's current theorem says that the unit current from `a` to `z` is the average of the unit
flows along these paths, when `T` is the weighted uniform spanning tree of the network: the current
across `(x, y)` is the expected signed crossing `pathCrossing T a z x y` of `(x, y)` by the path of
`T` from `a` to `z`. Equivalently, it is the probability that the path steps from `x` to `y` minus
the probability that it steps from `y` to `x`.

The current is stated as the transfer current `Y((a, z), (x, y))`, the unit current from `a` to `z`
read across `(x, y)`. No connectivity is assumed: on a disconnected network there is no spanning
tree, the weighted uniform spanning tree is the zero measure, and every current is `0`.

If the graph of the network is itself a tree, it is its own only spanning tree, and the unit current
from `a` to `z` is the unit flow along the path from `a` to `z`, whatever the conductances.

The proof writes the voltage at `x` as the weight of the forests rooted at `{a, z}` that join `x` to
`a` over the weight of the spanning trees
(`TauCeti.ElectricalNetwork.voltage_eq_sum_rootedForests_div`). The current
`c(x, y) (v x - v y)` is then the weighted sum of the signed crossings over the spanning trees
(`TauCeti.ElectricalNetwork.sum_forestWeight_edgeCond_mul_pathCrossing`) over the same total weight.

## Main results

* `TauCeti.ElectricalNetwork.transferCurrent_eq_integral_pathCrossing`: **Kirchhoff's current
  theorem**.
* `TauCeti.ElectricalNetwork.transferCurrent_eq_ust_real_sub_ust_real`: the unit current as a
  difference of two probabilities.
* `TauCeti.ElectricalNetwork.transferCurrent_eq_pathCrossing_of_isTree`: the unit current of a
  network whose graph is a tree.

## References

* G. Kirchhoff, *Ueber die Auflösung der Gleichungen, auf welche man bei der Untersuchung der
  linearen Vertheilung galvanischer Ströme geführt wird*, Ann. Phys. Chem. 72 (1847), 497–508.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016;
  corrected and updated paperback edition, author's version of 19 August 2026,
  `rdlyons.pages.iu.edu/prbtree/book.pdf`: Exercise 4.23, p. 128.
-/

public section

open Finset MeasureTheory SimpleGraph

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] [DecidableEq V] (N : ElectricalNetwork V)

/-- **Kirchhoff's current theorem.** On every network, for all vertices `a`, `z`, `x`, `y`, the
current across `(x, y)` of the unit current from `a` to `z` is the expected signed crossing of
`(x, y)` by the path from `a` to `z` in the weighted uniform spanning tree. No connectivity is
assumed: on a disconnected network both sides are `0`. -/
theorem transferCurrent_eq_integral_pathCrossing (a z x y : V) :
    N.transferCurrent (a, z) (x, y) = ∫ T, (pathCrossing T a z x y : ℝ) ∂N.ust := by
  classical
  rcases eq_or_ne a z with rfl | h
  · simp
  rw [transferCurrent_apply, N.voltage_eq_sum_rootedForests_div h,
    N.voltage_eq_sum_rootedForests_div h, ← sub_div, ← mul_div_assoc,
    ← sum_forestWeight_edgeCond_mul_pathCrossing, integral_ust, sum_div]
  exact sum_congr rfl fun T _ => by rw [smul_eq_mul, div_mul_eq_mul_div]

/-- **Kirchhoff's current theorem through probabilities.** The current across `(x, y)` of the unit
current from `a` to `z` is the probability that the path from `a` to `z` in the weighted uniform
spanning tree steps from `x` to `y`, minus the probability that it steps from `y` to `x`. -/
theorem transferCurrent_eq_ust_real_sub_ust_real (a z x y : V) :
    N.transferCurrent (a, z) (x, y) =
      N.ust.real {T | ∃ p : (fromEdgeSet (T : Set (Sym2 V))).Walk a z,
          p.IsPath ∧ (x, y) ∈ p.darts.map Dart.toProd} -
        N.ust.real {T | ∃ p : (fromEdgeSet (T : Set (Sym2 V))).Walk a z,
          p.IsPath ∧ (y, x) ∈ p.darts.map Dart.toProd} := by
  classical
  have hstep {T : Finset (Sym2 V)} (hT : T ∈ N.graph.spanningTrees) (x y : V) :
      (∃ p : (fromEdgeSet (T : Set (Sym2 V))).Walk a z,
        p.IsPath ∧ (x, y) ∈ p.darts.map Dart.toProd) ↔ pathCrossing T a z x y = 1 := by
    obtain ⟨q, hq⟩ := ((mem_spanningTrees.1 hT).2.connected a z).exists_isPath
    exact ⟨fun ⟨p, hp, hxy⟩ => (hp.pathCrossing_eq_one_iff_mem hT x y).2 hxy,
      fun h => ⟨q, hq, (hq.pathCrossing_eq_one_iff_mem hT x y).1 h⟩⟩
  rw [transferCurrent_eq_integral_pathCrossing, ← integral_indicator_one .of_discrete,
    ← integral_indicator_one .of_discrete, ← integral_sub .of_finite .of_finite]
  refine integral_congr_ae (N.ae_ust_mem_spanningTrees.mono fun T hT => ?_)
  -- On a spanning tree the signed crossing is `1`, `-1` or `0`.
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, hstep hT, pathCrossing_swap_right T a z x y,
    Pi.one_apply]
  have h : pathCrossing T a z x y = 1 ∨ pathCrossing T a z x y = -1 ∨
      pathCrossing T a z x y = 0 := by
    rw [pathCrossing_eq_ite_sub_ite hT]
    split_ifs <;> simp
  rcases h with h | h | h <;> simp [h]

/-- **The unit current of a tree.** On a network whose graph is a tree, the unit current from `a` to
`z` across `(x, y)` is the signed crossing of `(x, y)` by the path of the tree from `a` to `z`: the
unit current flows along this path, whatever the conductances. -/
theorem transferCurrent_eq_pathCrossing_of_isTree [DecidableRel N.graph.Adj] (hN : N.graph.IsTree)
    (a z x y : V) :
    N.transferCurrent (a, z) (x, y) = pathCrossing N.graph.edgeFinset a z x y := by
  rw [transferCurrent_eq_integral_pathCrossing, integral_ust, hN.spanningTrees_eq, sum_singleton,
    sum_singleton, div_self (N.forestWeight_edgeCond_pos subset_rfl).ne', one_smul]

end TauCeti.ElectricalNetwork
