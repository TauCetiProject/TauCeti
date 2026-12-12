/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.Cycle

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
  rw [cycleKernel_tvToStationary_uniformOn]
  norm_num

/-- At every time the exchange chain has normalized worst-case distance `1` between starts. -/
theorem tvBetweenStarts_eq_one (t : ℕ) : (cycleKernel 2).tvBetweenStarts t = 1 :=
  cycleKernel_tvBetweenStarts 2 (by norm_num) t

end TauCeti.Examples.ExchangeChain
