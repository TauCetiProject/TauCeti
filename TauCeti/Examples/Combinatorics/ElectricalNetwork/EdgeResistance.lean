/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Complete
public import TauCeti.Combinatorics.ElectricalNetwork.EdgeResistance
public import TauCeti.Combinatorics.ElectricalNetwork.EscapeProbability
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.Flow

/-!
# The lower bound for the resistance of an edge: sharpness and connectivity

Two checks of `TauCeti.ElectricalNetwork.inv_add_inv_le_effResistance`,
`(c(x) + c(x, y))⁻¹ + (c(y) + c(x, y))⁻¹ ≤ R(x ↔ y)` on a preconnected network.

* The bound is an equality on every complete graph with unit conductances and no loops: on `n`
  vertices every weight is `n - 1`, and two distinct vertices have `R(x ↔ y) = 2 / n`
  (`SimpleGraph.effResistance_unitNetwork_top`). For `n = 2` this is a single unit edge,
  `1 / 2 + 1 / 2 = 1`, and for `n = 4` it is `1 / 4 + 1 / 4 = 1 / 2`.
* Preconnectedness is needed: on a unit edge `0 — 1` together with an isolated vertex `2`
  (`TauCeti.Examples.ElectricalNetworkFlow.unitEdgeAndPoint`), the resistance `R(0 ↔ 1)` is the
  junk value `0` of a disconnected network, below `1 / 2 + 1 / 2`.
-/

public section

namespace TauCeti.Examples.ElectricalNetworkEdgeResistance

open TauCeti ElectricalNetwork ElectricalNetworkFlow Finset

/-! ### Complete graphs -/

section Complete

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On `n` vertices, every vertex of the complete graph with unit conductances has weight
`n - 1`. -/
theorem weight_unitNetwork_top (x : V) :
    (⊤ : SimpleGraph V).unitNetwork.weight x = Fintype.card V - 1 := by
  have : Nonempty V := ⟨x⟩
  rw [SimpleGraph.weight_unitNetwork, SimpleGraph.complete_graph_degree,
    Nat.cast_pred Fintype.card_pos]

/-- **The lower bound is sharp on complete graphs**: for two distinct vertices of the complete
graph with unit conductances, `(c(x) + c(x, y))⁻¹ + (c(y) + c(x, y))⁻¹ = R(x ↔ y)`, both sides
being `2 / n` on `n` vertices. -/
theorem inv_add_inv_eq_effResistance_unitNetwork_top {x y : V} (hxy : x ≠ y) :
    ((⊤ : SimpleGraph V).unitNetwork.weight x + (⊤ : SimpleGraph V).unitNetwork.cond x y)⁻¹ +
        ((⊤ : SimpleGraph V).unitNetwork.weight y + (⊤ : SimpleGraph V).unitNetwork.cond x y)⁻¹ =
      (⊤ : SimpleGraph V).unitNetwork.effResistance x y := by
  rw [SimpleGraph.effResistance_unitNetwork_top hxy, weight_unitNetwork_top,
    weight_unitNetwork_top]
  simp [SimpleGraph.unitNetwork_cond, hxy]
  ring

/-- On the complete graph with `n` vertices, unit conductances and no loops, the walk from `x`
enters `y ≠ x` before it returns with probability `n / (2 (n - 1))`. -/
theorem escapeProb_unitNetwork_top [MeasurableSpace V] [MeasurableSingletonClass V] {x y : V}
    (hxy : x ≠ y) : (⊤ : SimpleGraph V).unitNetwork.escapeProb {x} {y} x =
      Fintype.card V / (2 * (Fintype.card V - 1)) := by
  rw [escapeProb_eq (by simp) hxy, weight_unitNetwork_top,
    SimpleGraph.effResistance_unitNetwork_top hxy, ← mul_div_assoc, inv_div, mul_comm _ (2 : ℝ)]

end Complete

/-! ### A unit edge with an isolated vertex -/

/-- **Preconnectedness is needed**: on a unit edge `0 — 1` with an isolated vertex `2`, the
resistance `R(0 ↔ 1)` is the junk value `0`, below `(c(0) + c(0, 1))⁻¹ + (c(1) + c(0, 1))⁻¹ = 1`. -/
theorem effResistance_lt_inv_add_inv_unitEdgeAndPoint :
    unitEdgeAndPoint.effResistance 0 1 <
      (unitEdgeAndPoint.weight 0 + unitEdgeAndPoint.cond 0 1)⁻¹ +
        (unitEdgeAndPoint.weight 1 + unitEdgeAndPoint.cond 0 1)⁻¹ := by
  rw [effResistance_unitEdgeAndPoint]
  norm_num [weight_eq_sum, Fin.sum_univ_three, unitEdgeAndPoint_cond]

end TauCeti.Examples.ElectricalNetworkEdgeResistance
