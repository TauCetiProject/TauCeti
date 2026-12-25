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
From every start `Kernel.sepDist` is `1` and a strong stationary time is almost surely infinite.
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

/-- From every start and at every time the exchange chain is at separation `1` from uniform. -/
theorem sepDist_eq_one (x : Fin 2) (t : ℕ) :
    (cycleKernel 2).sepDist (uniformOn (Set.univ : Set (Fin 2))) x t = 1 :=
  cycleKernel_sepDist 2 (by norm_num) _ x t

/-- From any start, a strong stationary time of the exchange chain for uniform is a.s. infinite. -/
theorem ae_eq_top_of_isStrongStationaryTime {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → Fin 2} {τ : Ω → WithTop ℕ}
    {x : Fin 2} (h : IsStrongStationaryTime ℱ X (uniformOn Set.univ) τ μ)
    (hX : IsMarkovChain ℱ X (cycleKernel 2) μ) (h₀ : ∀ᵐ ω ∂μ, X 0 ω = x) : ∀ᵐ ω ∂μ, τ ω = ⊤ :=
  h.ae_eq_top_cycleKernel (by norm_num) hX h₀

end TauCeti.Examples.ExchangeChain
