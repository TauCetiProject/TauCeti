/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.Cycle
public import TauCeti.Probability.MarkovChain.Mixing

/-!
# Mixing distances for the exchange chain

The deterministic exchange chain is `TauCeti.Probability.cycleKernel 2`. Its stationary law is
`uniformOn Set.univ`, by `TauCeti.Probability.cycleKernel_invariant_uniformOn`. The normalized
worst-case distances `Kernel.tvToStationary` and `Kernel.tvBetweenStarts` stay at `1 / 2` and
`1`, respectively: even though the uniform law is stationary, the chain does not mix.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace TauCeti.Examples.ExchangeChain

/-- The exchange chain stays at normalized worst-case distance `1 / 2` from stationarity. -/
theorem tvToStationary_eq_half (t : ℕ) :
    (cycleKernel 2).tvToStationary (uniformOn (Set.univ : Set (Fin 2))) t = 1 / 2 := by
  have distance (x : Fin 2) :
      tvDist ((cycleKernel 2 ^ t) x) (uniformOn (Set.univ : Set (Fin 2))) / 2 = 1 / 2 := by
    have h := cycleKernel_tvDist_uniformOn 2 t x
    rw [Measure.dirac_bind (Kernel.measurable _)] at h
    rw [h]
    norm_num
  refine le_antisymm (Kernel.tvToStationary_le_iff.mpr fun x => (distance x).le) ?_
  rw [← distance 0]
  exact (cycleKernel 2).tvDist_pow_apply_div_two_le_tvToStationary (t := t) 0

/-- At every time the exchange chain has normalized worst-case distance `1` between starts. -/
theorem tvBetweenStarts_eq_one (t : ℕ) : (cycleKernel 2).tvBetweenStarts t = 1 := by
  have distance : tvDist ((cycleKernel 2 ^ t) 0) ((cycleKernel 2 ^ t) 1) / 2 = 1 := by
    rw [cycleKernel_pow_apply, cycleKernel_pow_apply, tvDist_dirac_left]
    simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _)]
  refine le_antisymm (Kernel.tvBetweenStarts_le_one (κ := cycleKernel 2)) ?_
  rw [← distance]
  exact (cycleKernel 2).tvDist_pow_apply_div_two_le_tvBetweenStarts (t := t) 0 1

end TauCeti.Examples.ExchangeChain
