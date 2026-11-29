/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure.Flow
public import TauCeti.Dynamics.Flow.InvariantProbabilities.Basic
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
import TauCeti.Dynamics.Ergodic.MeasureEntropy.FlowAverage
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Pressure.Variational

/-!
# The variational principle for continuous real flows

On a compact metric space the pressure of a continuous real flow is the supremum of time-one
measure entropy plus the integral of the potential over all flow-invariant probabilities.
Averaging a time-one invariant probability keeps its entropy and converts the integral of the
time-one potential into the integral of the original potential. This is the averaging
argument from ClassicalErgodicTheory §7.3.
-/

public section

open Flow MeasureTheory

namespace Flow

open TauCeti

/-- Integrating the original potential against the flow average gives the integral of the
time-one potential against the input. -/
theorem integral_flowAverage_eq_integral_flowTimeOnePotential {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (ϕ : Flow ℝ X) (F : C(X, ℝ)) (ν : ProbabilityMeasure X) :
    (∫ x, F x ∂(flowAverage ϕ ν : Measure X)) =
      ∫ x, flowTimeOnePotential ϕ F x ∂(ν : Measure X) := by
  simpa only [flowTimeOnePotential_def] using
    integral_flowAverage_eq_integral_intervalIntegral ϕ F ν

end Flow

namespace TauCeti

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The variational principle for continuous real flows. The free energies and pressure are
extended real, so the equality includes infinite entropy. -/
theorem flowTopologicalPressure_eq_iSup (ϕ : Flow ℝ X) (F : C(X, ℝ)) :
    flowTopologicalPressure ϕ F = ⨆ ν ∈ flowInvariantProbabilities ϕ,
      (measureEntropy (ν : Measure X) (ϕ 1) : EReal) + (∫ x, F x ∂(ν : Measure X)) := by
  rw [flowTopologicalPressure_def, topologicalPressure_eq_iSup_measureEntropy_add_integral
    (ϕ.continuous_toFun 1) (continuous_flowTimeOnePotential ϕ F)]
  refine le_antisymm (iSup₂_le fun ν hν ↦ ?_) (iSup₂_le fun ν hν ↦ ?_)
  · have h_av := flowAverage_mem_flowInvariantProbabilities ϕ hν
    refine le_iSup₂_of_le (flowAverage ϕ ν) h_av ?_
    rw [measureEntropy_flowAverage ϕ ν hν, integral_flowAverage_eq_integral_flowTimeOnePotential]
  · have h_one := flowInvariantProbabilities_subset_invariantProbabilities ϕ 1 hν
    refine le_iSup₂_of_le ν h_one ?_
    rw [← integral_flowAverage_eq_integral_flowTimeOnePotential, flowAverage_eq_self_of_mem ϕ hν]

end TauCeti
