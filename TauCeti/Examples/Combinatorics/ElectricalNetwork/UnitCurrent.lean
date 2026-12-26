/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Tactic.FinCases
public import TauCeti.Combinatorics.ElectricalNetwork.UnitCurrent
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.EffectiveResistance
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.TransferCurrent

/-!
# Kirchhoff's current theorem on small networks

Kirchhoff's current theorem `TauCeti.ElectricalNetwork.transferCurrent_eq_integral_pathCrossing`
in examples: the unit current from `a` to `z` across `(x, y)` is the expected signed crossing of
`(x, y)` by the path from `a` to `z` in the weighted uniform spanning tree.

* Unit triangle: the expected crossing of `(0, 2)` by the path from `0` to `1` is `1/3`. Of the
  three spanning trees only `{02, 12}` routes `0` to `1` through `2`.
* Unit 4-cycle `0, 1, 2, 3`: the expected crossing of `(0, 1)` by the path from `0` to `2` is `1/2`.
  The orientation matters: across `(1, 0)` the current is `-1/2`, while the expected number of
  crossings, without sign, is `1/2`.
* Triangle `0, 1, 2` with a pendant edge `23`: the current from `0` to `3` across the bridge `23` is
  `1`, and the path from `0` to `3` crosses it in expectation once.
* A path of three vertices with any two positive conductances: the unit current between the ends is
  `1` across each edge.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Exercise 4.23.
-/

public section

open Finset MeasureTheory SimpleGraph

namespace TauCeti.Examples.ElectricalNetworkUnitCurrent

open TauCeti ElectricalNetwork ElectricalNetworkCommuteTime ElectricalNetworkTransferCurrent
open ElectricalNetworkEffectiveResistance (unitSquare unitSquare_cond unitSquare_preconnected)

/-! ### The unit triangle -/

/-- On the unit triangle, the expected signed crossing of `(0, 2)` by the path from `0` to `1` in
the uniform spanning tree is `1/3`. -/
theorem integral_pathCrossing_unitTriangle :
    ∫ T, (pathCrossing T 0 1 0 2 : ℝ) ∂unitTriangle.ust = 1 / 3 := by
  rw [← transferCurrent_eq_integral_pathCrossing, unitTriangle_eq_complete,
    transferCurrent_complete]
  norm_num

/-- The edges `02` and `12` form a spanning tree of the triangle. -/
theorem mem_spanningTrees_triangle :
    ({s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))) ∈ (⊤ : SimpleGraph (Fin 3)).spanningTrees := by
  rw [← rootedForests_singleton 2, mem_rootedForests_iff_card]
  refine ⟨by decide, by decide, fun v => ⟨2, mem_singleton_self 2, ?_⟩⟩
  fin_cases v
  · exact Adj.reachable (by simp)
  · exact Adj.reachable (by simp)
  · exact .refl _

/-- The spanning tree `{02, 12}` of the triangle routes `0` to `1` through `2`, and crosses
`(0, 2)` once. -/
theorem pathCrossing_triangle_zero_two_one_two :
    pathCrossing ({s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))) 0 1 0 2 = 1 := by
  rw [← pathCrossing_add_pathCrossing mem_spanningTrees_triangle 0 2 1,
    pathCrossing_of_mk_mem mem_spanningTrees_triangle (by decide),
    pathCrossing_of_mk_mem mem_spanningTrees_triangle (by decide)]
  decide

/-- A spanning tree of the triangle through the edge `01` routes `0` to `1` along it, and does not
cross `(0, 2)`. -/
theorem pathCrossing_triangle_of_mem {T : Finset (Sym2 (Fin 3))}
    (hT : T ∈ (⊤ : SimpleGraph (Fin 3)).spanningTrees) (h : s(0, 1) ∈ T) :
    pathCrossing T 0 1 0 2 = 0 := by
  simp [pathCrossing_of_mk_mem hT h]

/-! ### The unit 4-cycle -/

/-- On the unit 4-cycle, the voltage of the unit current from `0` to `2` is `(1, 1/2, 0, 1/2)`. -/
theorem voltage_unitSquare_zero_two :
    unitSquare.voltage 0 2 = ![1, 1 / 2, 0, 1 / 2] := by
  refine unitSquare.voltage_eq_of_harmonicAt unitSquare_preconnected
    (fun x hx => ?_) (by simp) ?_
  · fin_cases x
    · simp at hx
    · norm_num [harmonicAt_def, Fin.sum_univ_four, unitSquare_cond]
    · simp at hx
    · norm_num [harmonicAt_def, Fin.sum_univ_four, unitSquare_cond]
  · norm_num [Fin.sum_univ_four, unitSquare_cond]

/-- On the unit 4-cycle, the expected signed crossing of `(0, 1)` by the path from `0` to `2` in the
uniform spanning tree is `1/2`: the path takes either side of the cycle with probability `1/2`. -/
theorem integral_pathCrossing_unitSquare :
    ∫ T, (pathCrossing T 0 2 0 1 : ℝ) ∂unitSquare.ust = 1 / 2 := by
  rw [← transferCurrent_eq_integral_pathCrossing]
  norm_num [transferCurrent_apply, voltage_unitSquare_zero_two, unitSquare_cond]

/-- **The sign of the crossing matters.** On the unit 4-cycle, the unit current from `0` to `2`
across `(1, 0)` is `-1/2`, but the expected number of crossings of `(1, 0)` by the path from `0` to
`2`, counted without sign, is `1/2`. -/
theorem integral_abs_pathCrossing_unitSquare :
    unitSquare.transferCurrent (0, 2) (1, 0) = -(1 / 2) ∧
      ∫ T, |(pathCrossing T 0 2 1 0 : ℝ)| ∂unitSquare.ust = 1 / 2 := by
  classical
  constructor
  · norm_num [transferCurrent_apply, voltage_unitSquare_zero_two, unitSquare_cond]
  · rw [← integral_pathCrossing_unitSquare]
    refine integral_congr_ae (unitSquare.ae_ust_mem_spanningTrees.mono fun T hT => ?_)
    -- A path from `0` never steps from `1` to `0`.
    have h : 0 ≤ pathCrossing T 0 2 0 1 := by
      rw [pathCrossing_eq_ite_sub_ite hT, ite_eq_left .rfl]
      split_ifs <;> simp
    dsimp only
    rw [pathCrossing_swap_right T 0 2 0 1, Int.cast_neg, abs_neg]
    exact abs_of_nonneg (by exact_mod_cast h)

/-! ### A bridge -/

/-- On the triangle `0, 1, 2` with a pendant edge `23`, the path from `0` to `3` in the uniform
spanning tree crosses the bridge `(2, 3)` once in expectation: all of the unit current from `0` to
`3` enters `3` through the bridge. -/
theorem integral_pathCrossing_pendantTriangle :
    ∫ T, (pathCrossing T 0 3 2 3 : ℝ) ∂pendantTriangle.ust = 1 := by
  have h := (pendantTriangle.isUnitFlow_current pendantTriangle_preconnected
    (by decide : (0 : Fin 4) ≠ 3)).sum_eq_neg_one
  -- The bridge is the only edge at `3`, so the unit of current entering `3` crosses it.
  rw [← transferCurrent_eq_integral_pathCrossing, transferCurrent_apply]
  norm_num [Fin.sum_univ_four, current_apply, pendantTriangle_cond] at h ⊢
  linarith

/-! ### Paths -/

/-- In a network whose graph is the path `0, 1, 2`, the unit current from `0` to `2` is `1` across
both edges, whatever their conductances. -/
theorem transferCurrent_pathGraph_three (N : ElectricalNetwork (Fin 3))
    (hN : N.graph = pathGraph 3) :
    N.transferCurrent (0, 2) (0, 1) = 1 ∧ N.transferCurrent (0, 2) (1, 2) = 1 := by
  classical
  have hT : N.graph.IsTree := hN ▸ isTree_pathGraph_add_one 2
  have hmem := hT.edgeFinset_mem_spanningTrees le_rfl
  have h₁ : s(0, 1) ∈ N.graph.edgeFinset := by simp [hN, pathGraph_adj]
  have h₂ : s(1, 2) ∈ N.graph.edgeFinset := by simp [hN, pathGraph_adj]
  simp only [N.transferCurrent_eq_pathCrossing_of_isTree hT,
    ← pathCrossing_add_pathCrossing hmem 0 1 2, pathCrossing_of_mk_mem hmem h₁,
    pathCrossing_of_mk_mem hmem h₂]
  norm_num

end TauCeti.Examples.ElectricalNetworkUnitCurrent
