/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
public import TauCeti.Combinatorics.ElectricalNetwork.HittingTime
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.EscapeProbability

/-!
# Mean hitting times from voltages and effective resistances

Three small networks illustrate the hitting time identity `E_a τ_z = ∑ x, c x * v x`
(`TauCeti.ElectricalNetwork.meanHittingTime_walk_eq_sum`), where `v` is the voltage of the unit
current from `a` to `z`. The unit-path voltage is computed from an explicit potential through
`TauCeti.ElectricalNetwork.apply_eq_add_div_effResistance_mul_voltage`, and the edge-with-loop
voltage from its effective resistance
`TauCeti.Examples.ElectricalNetworkEscapeProbability.effResistance_loopEdge`.
The voltage on the network with no edge is never computed: its weights vanish.

The unit path also illustrates Tetali's formula
`E_a τ_z = (∑ x, c x * (R(a ↔ z) + R(z ↔ x) - R(x ↔ a))) / 2`
(`TauCeti.ElectricalNetwork.meanHittingTime_walk_eq_sum_effResistance`), which computes a mean
hitting time from effective resistances alone. The resistances `R(0 ↔ 1) = R(1 ↔ 2) = 1` of its
edges follow from the path distance formula `SimpleGraph.effResistance_unitNetwork_pathGraph`.

* The unit path `0 — 1 — 2`: the voltage from `0` to `2` is `(2, 1, 0)` and the weights are
  `(1, 2, 1)`, so `E_0 τ_2 = 2 + 2 = 4`. By symmetry also `E_2 τ_0 = 4`, and the two add up to the
  commute time `8` of `TauCeti.Examples.ElectricalNetworkCommuteTime.commuteTime_unitPath`.
* Tetali's formula on the unit path
  (`TauCeti.ElectricalNetwork.meanHittingTime_walk_eq_sum_effResistance`): with `R(0 ↔ 2) = 2` and
  `R(0 ↔ 1) = R(1 ↔ 2) = 1`, the terms `c x * (R(1 ↔ 2) + R(2 ↔ x) - R(x ↔ 1))` for `x = 0, 1, 2`
  are `2, 4, 0`, so `E_1 τ_2 = 3`. For the first step, from `0` to `1`, they are `2, 0, 0`, so
  `E_0 τ_1 = 1`.
* A loop counts in the weight: on the unit edge `01` with a unit loop at `0`, the voltage from `0`
  to `1` is `(1, 0)` and the weight of `0` is `2`, so `E_0 τ_1 = 2`. Without the loop the weight
  of `0` would be `1`.
* Preconnectedness is needed: on two vertices with no edge, the walk never leaves `0`, so
  `E_0 τ_1 = ⊤`, while `∑ x, c x * v x = 0`.

## References

* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  Proposition 2.20 and Exercise 2.108.
* P. Tetali, Random walks and the effective resistance of networks, *Journal of Theoretical
  Probability* 4 (1991), 101–109.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Examples.ElectricalNetworkHittingTime

open TauCeti ElectricalNetwork ElectricalNetworkCommuteTime
open ElectricalNetworkEscapeProbability (loopEdge loopEdge_cond preconnected_loopEdge
  effResistance_loopEdge)

/-- The voltage of the unit current from `0` to `2` on the unit path is `(2, 1, 0)`. -/
theorem voltage_unitPath : unitPath.voltage 0 2 = ![2, 1, 0] := by
  funext x
  have h := unitPath.apply_eq_add_div_effResistance_mul_voltage (a := 0) (z := 2)
    unitPath_preconnected (W := ![2, 1, 0]) (fun x hx => by
      fin_cases x
      · simp at hx
      · simp [harmonicAt_def, Fin.sum_univ_three, unitPath_cond]
        norm_num
      · simp at hx) x
  rw [effResistance_unitPath] at h
  simpa using h.symm

/-- **The hitting time identity on the unit path**: `E_0 τ_2 = 1 · 2 + 2 · 1 + 1 · 0 = 4`. -/
theorem meanHittingTime_unitPath :
    unitPath.walk.meanHittingTime (Measure.dirac 0) {2} = 4 := by
  rw [unitPath.meanHittingTime_walk_eq_sum unitPath_preconnected, voltage_unitPath]
  simp [Fin.sum_univ_three, weight_eq_sum, unitPath_cond]
  norm_num

/-- The mean time from `2` to `0` on the two-edge unit path is four steps. -/
theorem meanHittingTime_unitPath_two_zero :
    unitPath.walk.meanHittingTime (Measure.dirac 2) {0} = 4 := by
  rw [← ENNReal.add_right_inj (unitPath.meanHittingTime_walk_ne_top unitPath_preconnected 0 2),
    commuteTime_unitPath, meanHittingTime_unitPath]
  norm_num

/-- **Tetali's formula on the unit path**: `E_1 τ_2 = (1 · 2 + 2 · 2 + 1 · 0) / 2 = 3`, from the
effective resistances `R(0 ↔ 2) = 2` and `R(0 ↔ 1) = R(1 ↔ 2) = 1` alone. -/
theorem meanHittingTime_unitPath_one_two :
    unitPath.walk.meanHittingTime (Measure.dirac 1) {2} = 3 := by
  rw [unitPath.meanHittingTime_walk_eq_sum_effResistance unitPath_preconnected,
    Fin.sum_univ_three, unitPath.effResistance_comm 2 0, unitPath.effResistance_comm 2 1,
    effResistance_unitPath, effResistance_unitPath_zero_one,
    effResistance_unitPath_one_two]
  simp [weight_eq_sum, Fin.sum_univ_three, unitPath_cond]
  norm_num

/-- **Tetali's formula for the first step on the unit path**: from `0` the walk always moves to `1`,
and `E_0 τ_1 = (1 · 2 + 2 · 0 + 1 · 0) / 2 = 1`. -/
theorem meanHittingTime_unitPath_zero_one :
    unitPath.walk.meanHittingTime (Measure.dirac 0) {1} = 1 := by
  rw [unitPath.meanHittingTime_walk_eq_sum_effResistance unitPath_preconnected,
    Fin.sum_univ_three, unitPath.effResistance_comm 1 0, unitPath.effResistance_comm 2 0,
    effResistance_unitPath, effResistance_unitPath_zero_one, effResistance_unitPath_one_two]
  norm_num [weight_eq_sum, Fin.sum_univ_three, unitPath_cond]

/-- The voltage of the unit current from `0` to `1` across the unit edge with a loop is `(1, 0)`:
the loop carries no current. -/
theorem voltage_loopEdge : loopEdge.voltage 0 1 = ![1, 0] := by
  funext x
  fin_cases x
  · simpa [effResistance_def] using effResistance_loopEdge
  · simp

/-- **A loop counts in the weight**: across the unit edge with a unit loop at `0`,
`E_0 τ_1 = 2 · 1 + 1 · 0 = 2`. -/
theorem meanHittingTime_loopEdge :
    loopEdge.walk.meanHittingTime (Measure.dirac 0) {1} = 2 := by
  rw [loopEdge.meanHittingTime_walk_eq_sum preconnected_loopEdge, voltage_loopEdge]
  simp [weight_eq_sum, loopEdge_cond]
  norm_num

/-- Two vertices with no edge. -/
noncomputable def noEdge : ElectricalNetwork (Fin 2) where
  cond _ _ := 0
  symm _ _ := rfl
  nonneg _ _ := le_rfl

/-- The conductances of two vertices with no edge all vanish. -/
@[simp]
theorem noEdge_cond (i j : Fin 2) : noEdge.cond i j = 0 :=
  (rfl)

/-- **Preconnectedness is needed**: on two vertices with no edge the walk never leaves `0`, so
`E_0 τ_1 = ⊤`, while `∑ x, c x * v x = 0`. -/
theorem meanHittingTime_noEdge :
    noEdge.walk.meanHittingTime (Measure.dirac 0) {1} = ⊤ ∧
      ∑ x, noEdge.weight x * noEdge.voltage 0 1 x = 0 := by
  have hw (x : Fin 2) : noEdge.weight x = 0 := by simp [weight_eq_sum, noEdge]
  refine ⟨Kernel.meanHittingTime_dirac_eq_top_of_apply_eq_dirac (measurableSet_singleton 1)
    (by simp) (noEdge.walk_apply_of_weight_eq_zero (hw 0)), by simp [hw]⟩

/-- With no edge, the mean time from `1` to `0` is infinite. -/
theorem meanHittingTime_noEdge_one_zero :
    noEdge.walk.meanHittingTime (Measure.dirac 1) {0} = ⊤ :=
  Kernel.meanHittingTime_dirac_eq_top_of_apply_eq_dirac (measurableSet_singleton 0)
    (by simp) (noEdge.walk_apply_of_weight_eq_zero (by simp [weight_eq_sum]))

end TauCeti.Examples.ElectricalNetworkHittingTime
