/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.EdgeResistance
public import TauCeti.Combinatorics.ElectricalNetwork.EscapeProbability
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.Flow

/-!
# The lower bound for the resistance of an edge: sharpness and connectivity

Two checks of `TauCeti.ElectricalNetwork.inv_add_inv_le_effResistance`,
`(c(x) + c(x, y))⁻¹ + (c(y) + c(x, y))⁻¹ ≤ R(x ↔ y)` on a preconnected network.

* The bound is an equality on every complete graph with unit conductances and no loops: on `n`
  vertices every weight is `n - 1`, and two distinct vertices have `R(x ↔ y) = 2 / n`, read off
  the potential equal to `1` at `x`, `0` at `y` and `1 / 2` elsewhere through
  `TauCeti.ElectricalNetwork.effResistance_eq_div`. For `n = 2` this is a single unit edge,
  `1 / 2 + 1 / 2 = 1`, and for `n = 4` it is `1 / 4 + 1 / 4 = 1 / 2`.
* Preconnectedness is needed: on a unit edge `0 — 1` together with an isolated vertex `2`
  (`TauCeti.Examples.ElectricalNetworkFlow.unitEdgeAndPoint`), the resistance `R(0 ↔ 1)` is the
  junk value `0` of a disconnected network, below `1 / 2 + 1 / 2`.
-/

public section

namespace TauCeti.Examples.ElectricalNetworkEdgeResistance

open TauCeti ElectricalNetwork ElectricalNetworkFlow Finset

/-! ### Complete graphs -/

/-- The complete graph on `V` with unit conductances and no loops. -/
noncomputable def complete (V : Type*) [DecidableEq V] : ElectricalNetwork V where
  cond x y := if x = y then 0 else 1
  symm x y := by simp only [eq_comm]
  nonneg x y := by split_ifs <;> norm_num

section Complete

variable {V : Type*} [DecidableEq V]

/-- The conductances of the complete graph. -/
theorem complete_cond (x y : V) : (complete V).cond x y = if x = y then 0 else 1 := (rfl)

/-- The complete graph is preconnected. -/
theorem preconnected_complete : (complete V).graph.Preconnected := fun x y => by
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  · exact ((complete V).graph_adj.2 ⟨hxy, by simp [complete_cond, hxy]⟩).reachable

variable [Fintype V]

/-- On `n` vertices, every vertex of the complete graph has weight `n - 1`. -/
theorem weight_complete (x : V) : (complete V).weight x = Fintype.card V - 1 := by
  have h (y : V) : (complete V).cond x y = 1 - if y = x then 1 else 0 := by
    by_cases hyx : y = x
    · simp [complete_cond, hyx]
    · simp [complete_cond, hyx, Ne.symm hyx]
  simp [weight_eq_sum, h, sum_sub_distrib]

/-- On `n` vertices, two distinct vertices of the complete graph have effective resistance
`2 / n`. -/
theorem effResistance_complete {x y : V} (hxy : x ≠ y) :
    (complete V).effResistance x y = 2 / Fintype.card V := by
  set W : V → ℝ := fun u => if u = x then 1 else if u = y then 0 else 1 / 2
  -- At a vertex `u` other than `x` and `y`, the currents to `x` and to `y` cancel.
  have hW (u : V) (hu : u ∉ ({x, y} : Set V)) : (complete V).HarmonicAt W u := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
    have h (w : V) : (complete V).cond u w * (W w - W u) =
        (1 / 2 * if w = x then 1 else 0) - 1 / 2 * if w = y then 1 else 0 := by
      by_cases hwx : w = x
      · simp [W, complete_cond, hwx, hxy, hu.1, hu.2]
        norm_num
      · by_cases hwy : w = y
        · simp [W, complete_cond, hwy, hxy.symm, hu.1, hu.2]
        · by_cases hwu : u = w
          · simp [hwu, hwx, hwy]
          · simp [W, complete_cond, hwx, hwy, hwu, hu.1, hu.2]
    simp [harmonicAt_def, h, sum_sub_distrib]
  -- The current out of `x` is `1` towards `y` and `1 / 2` towards each of the other vertices.
  have hcur (w : V) : (complete V).cond x w * (W x - W w) =
      (1 / 2 * (1 - if w = x then 1 else 0)) + 1 / 2 * if w = y then 1 else 0 := by
    by_cases hwx : w = x
    · simp [W, complete_cond, hwx, hxy]
    · by_cases hwy : w = y
      · simp [W, complete_cond, hwy, hxy, hxy.symm]
        norm_num
      · simp [W, complete_cond, hwx, hwy, Ne.symm hwx]
        norm_num
  rw [(complete V).effResistance_eq_div preconnected_complete hW (by simp [W, hxy.symm])]
  simp only [hcur, sum_add_distrib, ← mul_sum, sum_sub_distrib]
  simp [W, hxy.symm]
  ring

/-- **The lower bound is sharp on complete graphs**: for two distinct vertices of the complete
graph with unit conductances, `(c(x) + c(x, y))⁻¹ + (c(y) + c(x, y))⁻¹ = R(x ↔ y)`, both sides
being `2 / n` on `n` vertices. -/
theorem inv_add_inv_eq_effResistance_complete {x y : V} (hxy : x ≠ y) :
    ((complete V).weight x + (complete V).cond x y)⁻¹ +
        ((complete V).weight y + (complete V).cond x y)⁻¹ =
      (complete V).effResistance x y := by
  rw [effResistance_complete hxy, weight_complete, weight_complete]
  simp [complete_cond, hxy]
  ring

/-- On the complete graph with `n` vertices, unit conductances and no loops, the walk from `x`
enters `y ≠ x` before it returns with probability `n / (2 (n - 1))`. -/
theorem escapeProb_complete [MeasurableSpace V] [MeasurableSingletonClass V] {x y : V}
    (hxy : x ≠ y) :
    (complete V).escapeProb {x} {y} x = Fintype.card V / (2 * (Fintype.card V - 1)) := by
  rw [escapeProb_eq preconnected_complete hxy, weight_complete, effResistance_complete hxy,
    ← mul_div_assoc, inv_div, mul_comm _ (2 : ℝ)]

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
