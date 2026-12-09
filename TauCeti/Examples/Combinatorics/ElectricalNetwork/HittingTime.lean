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
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.CommuteTime

/-!
# Mean hitting times from voltages

Three small networks illustrate the hitting time identity `E_a τ_z = ∑ x, c x * v x`
(`TauCeti.ElectricalNetwork.meanHittingTime_walk_eq_sum`), where `v` is the voltage of the unit
current from `a` to `z`. The unit-path voltage is computed from an explicit potential through
`TauCeti.ElectricalNetwork.apply_eq_add_div_effResistance_mul_voltage`, and the edge-with-loop
voltage from its effective resistance through `TauCeti.ElectricalNetwork.effResistance_eq_div`.
The voltage on the network with no edge is never computed: its weights vanish.

* The unit path `0 — 1 — 2`: the voltage from `0` to `2` is `(2, 1, 0)` and the weights are
  `(1, 2, 1)`, so `E_0 τ_2 = 2 + 2 = 4`. By symmetry also `E_2 τ_0 = 4`, and the two add up to the
  commute time `8` of `TauCeti.Examples.ElectricalNetworkCommuteTime.commuteTime_unitPath`.
* A loop counts in the weight: on the unit edge `01` with a unit loop at `0`, the voltage from `0`
  to `1` is `(1, 0)` and the weight of `0` is `2`, so `E_0 τ_1 = 2`. Without the loop the weight
  of `0` would be `1`.
* Preconnectedness is needed: on two vertices with no edge, the walk never leaves `0`, so
  `E_0 τ_1 = ⊤`, while `∑ x, c x * v x = 0`.

## References

* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  Proposition 2.20.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Examples.ElectricalNetworkHittingTime

open TauCeti ElectricalNetwork ElectricalNetworkCommuteTime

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
  simp [Fin.sum_univ_three, weight_def, unitPath_cond]
  norm_num

/-- The unit edge `01` with a unit loop at `0`. -/
noncomputable def edgeWithLoop : ElectricalNetwork (Fin 2) where
  cond i j := ![![1, 1], ![1, 0]] i j
  symm i j := by fin_cases i <;> fin_cases j <;> rfl
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The unit edge with a loop is preconnected. -/
theorem edgeWithLoop_preconnected : edgeWithLoop.graph.Preconnected := by
  have h01 : edgeWithLoop.graph.Adj 0 1 := by simp [edgeWithLoop]
  intro x y
  fin_cases x <;> fin_cases y
  exacts [SimpleGraph.Reachable.refl _, h01.reachable, h01.symm.reachable,
    SimpleGraph.Reachable.refl _]

/-- The voltage of the unit current from `0` to `1` across the unit edge with a loop is `(1, 0)`:
the loop carries no current. -/
theorem voltage_edgeWithLoop : edgeWithLoop.voltage 0 1 = ![1, 0] := by
  have hR : edgeWithLoop.effResistance 0 1 = 1 := by
    rw [edgeWithLoop.effResistance_eq_div edgeWithLoop_preconnected (W := ![1, 0])
      (fun x hx => by fin_cases x <;> simp at hx) (by simp)]
    simp [edgeWithLoop]
  funext x
  fin_cases x
  · simpa [effResistance_def] using hR
  · simp

/-- **A loop counts in the weight**: across the unit edge with a unit loop at `0`,
`E_0 τ_1 = 2 · 1 + 1 · 0 = 2`. -/
theorem meanHittingTime_edgeWithLoop :
    edgeWithLoop.walk.meanHittingTime (Measure.dirac 0) {1} = 2 := by
  rw [edgeWithLoop.meanHittingTime_walk_eq_sum edgeWithLoop_preconnected, voltage_edgeWithLoop]
  simp [weight_def, edgeWithLoop]
  norm_num

/-- Two vertices with no edge. -/
noncomputable def noEdge : ElectricalNetwork (Fin 2) where
  cond _ _ := 0
  symm _ _ := rfl
  nonneg _ _ := le_rfl

/-- **Preconnectedness is needed**: on two vertices with no edge the walk never leaves `0`, so
`E_0 τ_1 = ⊤`, while `∑ x, c x * v x = 0`. -/
theorem meanHittingTime_noEdge :
    noEdge.walk.meanHittingTime (Measure.dirac 0) {1} = ⊤ ∧
      ∑ x, noEdge.weight x * noEdge.voltage 0 1 x = 0 := by
  have hw (x : Fin 2) : noEdge.weight x = 0 := by simp [weight_def, noEdge]
  refine ⟨Kernel.meanHittingTime_dirac_eq_top_of_apply_eq_dirac (measurableSet_singleton 1)
    (by simp) (noEdge.walk_apply_of_weight_eq_zero (hw 0)), by simp [hw]⟩

end TauCeti.Examples.ElectricalNetworkHittingTime
