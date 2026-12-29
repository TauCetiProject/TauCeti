/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.BirthDeath
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.TwoWell
import Mathlib.Tactic.FinCases

/-!
# The two-well network as a birth–death chain

The network `TauCeti.Examples.ElectricalNetworkTwoWell.twoWell` is the path `0, 1, 2, 3, 4` with
edge resistances `1, 20, 20, 1` and weights `11, 21/20, 1/10, 21/20, 21`, so the formulas of
`TauCeti.Combinatorics.ElectricalNetwork.BirthDeath` compute its capacities and mean hitting
times from these numbers alone.

* The capacity between the wells is the inverse of the series resistance `1 + 20 + 20 + 1`:
  `cap({0}, {4}) = 1/42`.
* From the state `1` next to the well `0`, the walk reaches the other well `4` before `0` with
  probability `1/42`, the resistance `1` between `0` and `1` over the total resistance `42`.
* The mean time from `0` to `4` is `1 · 11 + 20 · 241/20 + 20 · 243/20 + 1 · 66/5 = 2541/5`: each
  edge contributes its resistance times the weight on the side of `0`. Back from `4` to `0` the
  weights on the side of `4` count, and the mean time is
  `1 · 116/5 + 20 · 443/20 + 20 · 441/20 + 1 · 21 = 4641/5`. The two add up to the commute time
  `c_G R(0 ↔ 4) = 171/5 · 42 = 7182/5`.
-/

public section

open MeasureTheory Finset

namespace TauCeti.Examples.ElectricalNetworkBirthDeath

open TauCeti ElectricalNetwork ElectricalNetworkTwoWell

/-- The graph of the two-well network is the path `0 — 1 — 2 — 3 — 4`. -/
theorem graph_twoWell : twoWell.graph = SimpleGraph.pathGraph 5 := by
  ext i j
  rw [graph_adj, twoWell_cond, SimpleGraph.pathGraph_adj]
  fin_cases i <;> fin_cases j <;> norm_num

/-- **Check: the capacity between the wells** is the inverse of the series resistance
`1 + 20 + 20 + 1`. -/
theorem capacity_twoWell_zero_four : twoWell.capacity {0} {4} = 1 / 42 := by
  rw [capacity_singleton_eq_inv_sum_of_graph_eq_pathGraph graph_twoWell (by decide)]
  simp [Fin.sum_univ_four, twoWell_cond, Fin.le_def]
  norm_num

/-- **Check: from the state next to one well, the other well is reached first with probability
`1/42`.** -/
theorem hitBefore_twoWell_four_zero_one : twoWell.hitBefore {4} {0} 1 = 1 / 42 := by
  rw [hitBefore_eq_sum_div_of_graph_eq_pathGraph graph_twoWell (by decide)]
  simp [sum_filter, Fin.sum_univ_four, twoWell_cond, Fin.le_def]
  norm_num

/-- **Check: the mean time from one well to the other** is `2541/5`. -/
theorem meanHittingTime_twoWell_zero_four :
    twoWell.walk.meanHittingTime (Measure.dirac 0) {4} = ENNReal.ofReal (2541 / 5) := by
  rw [meanHittingTime_walk_eq_sum_of_graph_eq_pathGraph graph_twoWell]
  congr 1
  simp [sum_filter, Fin.sum_univ_four, Fin.sum_univ_five, twoWell_cond, Fin.le_def,
    weight_eq_sum]
  norm_num

/-- **Check: the mean time back from the deeper well** is `4641/5`. -/
theorem meanHittingTime_twoWell_four_zero :
    twoWell.walk.meanHittingTime (Measure.dirac 4) {0} = ENNReal.ofReal (4641 / 5) := by
  rw [meanHittingTime_walk_eq_sum_of_graph_eq_pathGraph graph_twoWell]
  congr 1
  simp [sum_filter, Fin.sum_univ_four, Fin.sum_univ_five, twoWell_cond, Fin.le_def,
    weight_eq_sum]
  norm_num

end TauCeti.Examples.ElectricalNetworkBirthDeath
