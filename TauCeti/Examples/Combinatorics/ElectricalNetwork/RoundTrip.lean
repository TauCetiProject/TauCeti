/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Combinatorics.ElectricalNetwork.EdgeResistance

/-!
# Escape and round trips on small networks

We compute the escape probability and commute time on the complete graph on four
vertices and the mean hitting times in both directions on the unit triangle.

See Levin and Peres, *Markov chains and mixing times*, second edition,
Propositions 9.5 and 10.7.
-/

public section

open MeasureTheory

namespace TauCeti.Examples.ElectricalNetworkCommuteTime

open TauCeti.ElectricalNetwork ElectricalNetworkEdgeResistance

/-- On the unit complete graph on four vertices the walk hits `1` before returning to
`0` with probability `2/3`. -/
theorem escapeProb_complete_four :
    (⊤ : SimpleGraph (Fin 4)).unitNetwork.escapeProb {0} {1} 0 = 2 / 3 := by
  have h : (⊤ : SimpleGraph (Fin 4)).unitNetwork.graph.Preconnected := by
    rw [SimpleGraph.graph_unitNetwork]
    exact SimpleGraph.preconnected_top
  rw [escapeProb_eq h (by decide),
    weight_unitNetwork_top, SimpleGraph.effResistance_unitNetwork_top (by decide)]
  norm_num

/-- On the unit complete graph on four vertices the mean round trip from `0` to `1`
and back takes six steps. -/
theorem meanHittingTime_add_meanHittingTime_complete_four :
    (⊤ : SimpleGraph (Fin 4)).unitNetwork.walk.meanHittingTime (Measure.dirac 0) {1} +
      (⊤ : SimpleGraph (Fin 4)).unitNetwork.walk.meanHittingTime (Measure.dirac 1) {0} = 6 := by
  have h : (⊤ : SimpleGraph (Fin 4)).unitNetwork.graph.Preconnected := by
    rw [SimpleGraph.graph_unitNetwork]
    exact SimpleGraph.preconnected_top
  rw [meanHittingTime_add_meanHittingTime _ h,
    SimpleGraph.effResistance_unitNetwork_top (by decide)]
  norm_num [totalWeight_def, weight_unitNetwork_top]

/-- The mean time from `0` to `2` on the unit triangle is two steps. -/
theorem meanHittingTime_unitTriangle_zero_two :
    unitTriangle.walk.meanHittingTime (Measure.dirac 0) {2} = 2 := by
  rw [unitTriangle.meanHittingTime_walk_eq_sum unitTriangle_preconnected,
    ElectricalNetworkFlow.voltage_unitTriangle]
  norm_num [weight_eq_sum, Fin.sum_univ_three, unitTriangle_cond]

/-- The mean time from `2` to `0` on the unit triangle is two steps. -/
theorem meanHittingTime_unitTriangle_two_zero :
    unitTriangle.walk.meanHittingTime (Measure.dirac 2) {0} = 2 := by
  rw [← ENNReal.add_right_inj
      (unitTriangle.meanHittingTime_walk_ne_top unitTriangle_preconnected 0 2),
    commuteTime_unitTriangle, meanHittingTime_unitTriangle_zero_two]
  norm_num

end TauCeti.Examples.ElectricalNetworkCommuteTime
