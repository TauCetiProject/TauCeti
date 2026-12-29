/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.BirthDeath
public import TauCeti.Combinatorics.ElectricalNetwork.MeanExitTime
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.TwoWell
import Mathlib.Tactic.FinCases

/-!
# The two-well network as a birth–death chain

The network of `TauCeti.Examples.Combinatorics.ElectricalNetwork.TwoWell` is a path with loops at
its two ends, and the resistances of its edges are `1, 20, 20, 1`. The formulas for birth–death
chains give:

* `cap({0}, {4}) = 1/42`, while `cap({0, 1}, {3, 4}) = 1/40`: between these sets only the edges
  between `1` and `3` count;
* the equilibrium potential `P_·(τ_0 < τ_4) = (1, 41/42, 1/2, 1/42, 0)`;
* from the state `1` next to the well `0`, the walk reaches the other well `4` before `0` with
  probability `P_1(τ_4 < τ_0) = 1/42`, the resistance `1` between `0` and `1` over the total `42`;
* the mean times `E_0 τ_4 = 11 + 20 · 241/20 + 20 · 243/20 + 66/5 = 2541/5` to cross from one well
  to the other, against `E_4 τ_0 = 4641/5` back from the deeper well. The two add up to the commute
  time `c_G R(0 ↔ 4) = 171/5 · 42 = 7182/5`.

The capacities `cap({1}, {4}) = cap({3}, {0}) = 1/41` and `cap({1}, {0}) = cap({3}, {4}) = 1` have
the ratio `δ = 1/41`, so the vertex `1` belongs to the valley of `0` and `3` to that of `4`. The
two-sided bounds on mean exit times then give
`482/41 ≤ cap({0}, {4}) · E_0 τ_4 ≤ 2496/205`, around the exact value `121/10`.
-/

public section

open MeasureTheory

namespace TauCeti.Examples.ElectricalNetworkTwoWell

open TauCeti ElectricalNetwork

/-- **The capacity between the wells** is `1/42`, the inverse of `1 + 20 + 20 + 1`. -/
theorem capacity_twoWell_zero_four : twoWell.capacity {0} {4} = 1 / 42 := by
  rw [capacity_eq_inv_of_graph_eq_pathGraph graph_twoWell (i := 0) (j := 4) (by decide)
    (by simp) (by simp), Finset.sum_filter]
  norm_num [Fin.sum_univ_four, twoWell_cond, Fin.lt_def, Fin.le_def]

/-- Between `{0, 1}` and `{3, 4}` only the two edges at the saddle count: the capacity is
`1/40`. -/
theorem capacity_twoWell_pairs : twoWell.capacity {0, 1} {3, 4} = 1 / 40 := by
  rw [capacity_eq_inv_of_graph_eq_pathGraph graph_twoWell (i := 1) (j := 3) (by decide)
    (by simp [IsGreatest, upperBounds]) (by simp [IsLeast, lowerBounds]), Finset.sum_filter]
  norm_num [Fin.sum_univ_four, twoWell_cond, Fin.lt_def, Fin.le_def]

/-- **The equilibrium potential** `P_·(τ_0 < τ_4)` of the two wells. -/
theorem hitBefore_twoWell :
    twoWell.hitBefore {0} {4} = ![1, 41 / 42, 1 / 2, 1 / 42, 0] := by
  funext x
  rw [hitBefore_eq_div_of_graph_eq_pathGraph graph_twoWell (by decide), Finset.sum_filter,
    Finset.sum_filter]
  fin_cases x <;> norm_num [Fin.sum_univ_four, twoWell_cond, Fin.lt_def, Fin.le_def]

/-- From the state `1` next to the well `0`, the other well `4` is reached first with probability
`1/42`. -/
theorem hitBefore_twoWell_four_zero_one : twoWell.hitBefore {4} {0} 1 = 1 / 42 := by
  rw [hitBefore_eq_div_of_graph_eq_pathGraph_of_ge graph_twoWell (by decide), Finset.sum_filter,
    Finset.sum_filter]
  norm_num [Fin.sum_univ_four, twoWell_cond, Fin.lt_def, Fin.le_def]

/-- **The mean time to cross** from the well `0` to the well `4` is `2541/5`. -/
theorem meanHittingTime_twoWell_zero_four :
    twoWell.walk.meanHittingTime (Measure.dirac 0) {4} = ENNReal.ofReal (2541 / 5) := by
  rw [meanHittingTime_eq_sum_of_graph_eq_pathGraph_of_le graph_twoWell (by decide), weight_twoWell]
  simp_rw [Finset.sum_filter]
  rw [Fin.sum_univ_four]
  iterate 4 rw [Fin.sum_univ_five]
  norm_num [twoWell_cond, Fin.lt_def, Fin.le_def]

/-- The mean time to cross back from the deeper well `4` to the well `0` is `4641/5`. -/
theorem meanHittingTime_twoWell_four_zero :
    twoWell.walk.meanHittingTime (Measure.dirac 4) {0} = ENNReal.ofReal (4641 / 5) := by
  rw [meanHittingTime_eq_sum_of_graph_eq_pathGraph_of_ge graph_twoWell (by decide), weight_twoWell]
  simp_rw [Finset.sum_filter]
  rw [Fin.sum_univ_four]
  iterate 4 rw [Fin.sum_univ_five]
  norm_num [twoWell_cond, Fin.lt_def, Fin.le_def]

/-- The vertex `1` is tied to the well `0` with capacity `1` and to the well `4` with capacity
`1/41`. -/
theorem capacity_twoWell_one :
    twoWell.capacity {1} {0} = 1 ∧ twoWell.capacity {1} {4} = 1 / 41 := by
  rw [capacity_comm (by decide), capacity_eq_inv_of_graph_eq_pathGraph graph_twoWell
    (i := 0) (j := 1) (by decide) (by simp) (by simp), capacity_eq_inv_of_graph_eq_pathGraph
    graph_twoWell (i := 1) (j := 4) (by decide) (by simp) (by simp)]
  simp_rw [Finset.sum_filter]
  norm_num [Fin.sum_univ_four, twoWell_cond, Fin.lt_def, Fin.le_def]

/-- The vertex `3` is tied to the well `4` with capacity `1` and to the well `0` with capacity
`1/41`. -/
theorem capacity_twoWell_three :
    twoWell.capacity {3} {4} = 1 ∧ twoWell.capacity {3} {0} = 1 / 41 := by
  rw [capacity_comm (A := {3}) (B := {0}) (by decide), capacity_eq_inv_of_graph_eq_pathGraph
    graph_twoWell (i := 3) (j := 4) (by decide) (by simp) (by simp),
    capacity_eq_inv_of_graph_eq_pathGraph graph_twoWell (i := 0) (j := 3) (by decide) (by simp)
    (by simp)]
  simp_rw [Finset.sum_filter]
  norm_num [Fin.sum_univ_four, twoWell_cond, Fin.lt_def, Fin.le_def]

/-- The exact value of `cap({0}, {4}) * E_0 τ_4` is `121/10`. -/
theorem capacity_mul_meanHittingTime_twoWell :
    ENNReal.ofReal (twoWell.capacity {0} {4}) *
      twoWell.walk.meanHittingTime (Measure.dirac 0) {4} = ENNReal.ofReal (121 / 10) := by
  rw [capacity_twoWell_zero_four, meanHittingTime_twoWell_zero_four,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- **The lower bound on the mean exit time**, with the valley `U = {0, 1}` of `0` and
`δ = 1/41`: `482/41 ≤ cap({0}, {4}) * E_0 τ_4`. -/
theorem le_capacity_mul_meanHittingTime_twoWell :
    ENNReal.ofReal (482 / 41) ≤ ENNReal.ofReal (twoWell.capacity {0} {4}) *
      twoWell.walk.meanHittingTime (Measure.dirac 0) {4} := by
  have h := le_ofReal_capacity_mul_meanHittingTime (N := twoWell) (B := {4}) (U := {0, 1}) (x := 0)
    (δ := 1 / 41) (fun v => ⟨4, by simp, preconnected_twoWell v 4⟩) (by decide) (by norm_num)
    (by simp [capacity_twoWell_one])
  rw [Finset.coe_singleton, Finset.sum_pair (by decide), weight_twoWell] at h
  convert h using 2
  norm_num

/-- **The upper bound on the mean exit time**, with the valley `W = {3}` of `4` and `δ = 1/41`:
`cap({0}, {4}) * E_0 τ_4 ≤ 2496/205`. -/
theorem capacity_mul_meanHittingTime_twoWell_le :
    ENNReal.ofReal (twoWell.capacity {0} {4}) *
      twoWell.walk.meanHittingTime (Measure.dirac 0) {4} ≤ ENNReal.ofReal (2496 / 205) := by
  have h := ofReal_capacity_mul_meanHittingTime_le (N := twoWell) (B := {4}) (W := {3}) (x := 0)
    (δ := 1 / 41) (fun v => ⟨4, by simp, preconnected_twoWell v 4⟩)
    (by simp [capacity_twoWell_three])
  rw [Finset.coe_singleton, show (({4} ∪ {3} : Finset (Fin 5))ᶜ) = {0, 1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), Finset.sum_singleton,
    weight_twoWell] at h
  convert h using 2
  norm_num

end TauCeti.Examples.ElectricalNetworkTwoWell
