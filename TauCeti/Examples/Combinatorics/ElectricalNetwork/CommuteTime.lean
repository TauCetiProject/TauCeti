/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
public import TauCeti.Combinatorics.ElectricalNetwork.CommuteTime

/-!
# Commute times on three vertices

Three networks on the vertices `0, 1, 2`, each with the unit edges `01` and `12`, illustrate the
commute time identity `E_a τ_b + E_b τ_a = c_G R(a ↔ b)`
(`TauCeti.ElectricalNetwork.meanHittingTime_add_meanHittingTime`). In each case the effective
resistance is computed from an explicit potential that is harmonic away from the two ends, through
`TauCeti.ElectricalNetwork.effResistance_eq_div`, and the identity gives the commute time.

* The unit path `0 — 1 — 2` has `c_G = 4` and `R(0 ↔ 2) = 2`, so the commute time between its ends
  is `8`. The factor is the total weight, which counts each edge twice: the sum of the edge
  conductances times `R` would give `4`.
* The unit triangle has `c_G = 6` and `R(0 ↔ 2) = 2/3`, so the commute time is `4`.
* The lazy unit path, with a loop of conductance `c x` added at every vertex `x`, has the same
  effective resistance `2` and the doubled total weight `8`, so its commute time is `16`: loops
  slow the walk down without changing any effective resistance.

## References

* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, American
  Mathematical Society, 2017, Proposition 10.7 and Example 10.10.
-/

public section

open MeasureTheory

namespace TauCeti.Examples.ElectricalNetworkCommuteTime

open TauCeti ElectricalNetwork

/-- A network on three vertices with edges `01` and `12` is preconnected. -/
theorem graph_preconnected_of_adj {N : ElectricalNetwork (Fin 3)} (h01 : N.graph.Adj 0 1)
    (h12 : N.graph.Adj 1 2) : N.graph.Preconnected := by
  have h1 (x : Fin 3) : N.graph.Reachable 1 x := by
    fin_cases x
    exacts [h01.symm.reachable, SimpleGraph.Reachable.refl _, h12.reachable]
  exact fun x y => (h1 x).symm.trans (h1 y)

/-- The path `0 — 1 — 2` with unit conductances. -/
noncomputable def unitPath : ElectricalNetwork (Fin 3) where
  cond i j := ![![0, 1, 0], ![1, 0, 1], ![0, 1, 0]] i j
  symm i j := by fin_cases i <;> fin_cases j <;> rfl
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The conductances of the unit path. -/
theorem unitPath_cond (i j : Fin 3) :
    unitPath.cond i j = ![![0, 1, 0], ![1, 0, 1], ![0, 1, 0]] i j :=
  (rfl)

/-- The triangle on `0, 1, 2` with unit conductances. -/
noncomputable def unitTriangle : ElectricalNetwork (Fin 3) where
  cond i j := ![![0, 1, 1], ![1, 0, 1], ![1, 1, 0]] i j
  symm i j := by fin_cases i <;> fin_cases j <;> rfl
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The conductances of the unit triangle. -/
theorem unitTriangle_cond (i j : Fin 3) :
    unitTriangle.cond i j = ![![0, 1, 1], ![1, 0, 1], ![1, 1, 0]] i j :=
  (rfl)

/-- The lazy unit path: the unit path `0 — 1 — 2` with a loop of conductance `c x` at every
vertex `x`, so that its walk is the lazy version `(I + P) / 2` of the walk `P` of the unit
path. -/
noncomputable def lazyUnitPath : ElectricalNetwork (Fin 3) where
  cond i j := ![![1, 1, 0], ![1, 2, 1], ![0, 1, 1]] i j
  symm i j := by fin_cases i <;> fin_cases j <;> rfl
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The unit path is preconnected. -/
theorem unitPath_preconnected : unitPath.graph.Preconnected :=
  graph_preconnected_of_adj (by simp [unitPath]) (by simp [unitPath])

/-- The unit triangle is preconnected. -/
theorem unitTriangle_preconnected : unitTriangle.graph.Preconnected :=
  graph_preconnected_of_adj (by simp [unitTriangle]) (by simp [unitTriangle])

/-- The lazy unit path is preconnected. -/
theorem lazyUnitPath_preconnected : lazyUnitPath.graph.Preconnected :=
  graph_preconnected_of_adj (by simp [lazyUnitPath]) (by simp [lazyUnitPath])

/-- The unit path has total weight `4`, twice its number of edges. -/
theorem totalWeight_unitPath : unitPath.totalWeight = 4 := by
  simp [totalWeight_eq_sum_sum, Fin.sum_univ_three, unitPath]
  norm_num

/-- The unit triangle has total weight `6`. -/
theorem totalWeight_unitTriangle : unitTriangle.totalWeight = 6 := by
  simp [totalWeight_eq_sum_sum, Fin.sum_univ_three, unitTriangle]
  norm_num

/-- The lazy unit path has total weight `8`, twice that of the unit path. -/
theorem totalWeight_lazyUnitPath : lazyUnitPath.totalWeight = 8 := by
  simp [totalWeight_eq_sum_sum, Fin.sum_univ_three, lazyUnitPath]
  norm_num

/-- The two unit resistors of the unit path are in series: `R(0 ↔ 2) = 2`. -/
theorem effResistance_unitPath : unitPath.effResistance 0 2 = 2 := by
  have h := unitPath.effResistance_eq_div (a := 0) (z := 2) unitPath_preconnected
    (W := ![2, 1, 0]) (fun x hx => by
      fin_cases x
      · simp at hx
      · simp [harmonicAt_def, Fin.sum_univ_three, unitPath]
        norm_num
      · simp at hx) (by simp)
  rw [h]
  simp [Fin.sum_univ_three, unitPath]
  norm_num

/-- On the unit triangle, a unit resistor is in parallel with two in series: `R(0 ↔ 2) = 2/3`. -/
theorem effResistance_unitTriangle : unitTriangle.effResistance 0 2 = 2 / 3 := by
  have h := unitTriangle.effResistance_eq_div (a := 0) (z := 2) unitTriangle_preconnected
    (W := ![1, 1 / 2, 0])
    (fun x hx => by
      fin_cases x
      · simp at hx
      · simp [harmonicAt_def, Fin.sum_univ_three, unitTriangle]
        norm_num
      · simp at hx) (by simp)
  rw [h]
  simp [Fin.sum_univ_three, unitTriangle]
  norm_num

/-- Loops carry no current, so the lazy unit path has the effective resistance `2` of the unit
path. -/
theorem effResistance_lazyUnitPath : lazyUnitPath.effResistance 0 2 = 2 := by
  have h := lazyUnitPath.effResistance_eq_div (a := 0) (z := 2) lazyUnitPath_preconnected
    (W := ![2, 1, 0])
    (fun x hx => by
      fin_cases x
      · simp at hx
      · simp [harmonicAt_def, Fin.sum_univ_three, lazyUnitPath]
        norm_num
      · simp at hx) (by simp)
  rw [h]
  simp [Fin.sum_univ_three, lazyUnitPath]
  norm_num

/-- The commute time between the ends of the unit path is `c_G R = 4 · 2 = 8`. -/
theorem commuteTime_unitPath :
    unitPath.walk.meanHittingTime (Measure.dirac 0) {2} +
      unitPath.walk.meanHittingTime (Measure.dirac 2) {0} = 8 := by
  rw [unitPath.meanHittingTime_add_meanHittingTime unitPath_preconnected, totalWeight_unitPath,
    effResistance_unitPath]
  norm_num

/-- The commute time between two vertices of the unit triangle is `c_G R = 6 · 2/3 = 4`. -/
theorem commuteTime_unitTriangle :
    unitTriangle.walk.meanHittingTime (Measure.dirac 0) {2} +
      unitTriangle.walk.meanHittingTime (Measure.dirac 2) {0} = 4 := by
  rw [unitTriangle.meanHittingTime_add_meanHittingTime unitTriangle_preconnected,
    totalWeight_unitTriangle, effResistance_unitTriangle]
  norm_num

/-- The lazy walk doubles the commute time: between the ends of the lazy unit path it is
`c_G R = 8 · 2 = 16`, twice that of the unit path. -/
theorem commuteTime_lazyUnitPath :
    lazyUnitPath.walk.meanHittingTime (Measure.dirac 0) {2} +
      lazyUnitPath.walk.meanHittingTime (Measure.dirac 2) {0} = 16 := by
  rw [lazyUnitPath.meanHittingTime_add_meanHittingTime lazyUnitPath_preconnected,
    totalWeight_lazyUnitPath, effResistance_lazyUnitPath]
  norm_num

end TauCeti.Examples.ElectricalNetworkCommuteTime
