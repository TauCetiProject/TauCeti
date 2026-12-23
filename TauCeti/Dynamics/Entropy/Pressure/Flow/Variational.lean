/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure.Flow
public import TauCeti.Dynamics.Flow.InvariantProbabilities.Basic
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Flow.Average
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Pressure.Variational

/-!
# The variational principle for continuous real flows

On a compact metric space the pressure of a continuous real flow is the supremum of time-one
measure entropy plus the integral of the potential over all flow-invariant probabilities.

The proof starts from the variational principle for the time-one map,
`TauCeti.topologicalPressure_eq_iSup_measureEntropy_add_integral`, applied to the time-one
potential. By `Flow.image_flowAverage_invariantProbabilities`, flow averaging maps the time-one
invariant probabilities onto the flow-invariant probabilities. Averaging keeps the time-one
entropy by `Flow.measureEntropy_flowAverage`, and converts the integral of the time-one
potential into the integral of the original potential by
`Flow.integral_flowAverage_eq_integral_intervalIntegral`.
-/

public section

open Dynamics MeasureTheory Set TauCeti

namespace Flow

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The variational principle for continuous real flows. The free energies and pressure are
extended real, so the equality includes infinite entropy. -/
theorem flowTopologicalPressure_eq_iSup_measureEntropy_add_integral (ϕ : Flow ℝ X)
    (F : C(X, ℝ)) :
    flowTopologicalPressure ϕ F = ⨆ ν ∈ flowInvariantProbabilities ϕ,
      (measureEntropy (ν : Measure X) (ϕ 1) : EReal) + (∫ x, F x ∂(ν : Measure X)) := by
  rw [flowTopologicalPressure_def, topologicalPressure_eq_iSup_measureEntropy_add_integral
    (ϕ.continuous_toFun 1) (continuous_flowTimeOnePotential ϕ F),
    ← image_flowAverage_invariantProbabilities ϕ, iSup_image]
  refine iSup_congr fun ν ↦ iSup_congr fun hν ↦ ?_
  rw [measureEntropy_flowAverage ϕ ν hν, integral_flowAverage_eq_integral_intervalIntegral]
  simp only [flowTimeOnePotential_def]

/-- For finite time-one topological entropy, the variational flow pressure is the real supremum of
the free energies of its flow-invariant probabilities. -/
theorem flowTopologicalPressure_toReal_eq_sSup [Nonempty X] (ϕ : Flow ℝ X) (F : C(X, ℝ))
    (hfinite : coverEntropy (ϕ 1) univ < ⊤) :
    (flowTopologicalPressure ϕ F).toReal =
      sSup ((fun η : ProbabilityMeasure X ↦
        (measureEntropy (η : Measure X) (ϕ 1)).toReal + (∫ x, F x ∂(η : Measure X))) ''
          flowInvariantProbabilities ϕ) := by
  let G : C(X, ℝ) := ⟨flowTimeOnePotential ϕ F, continuous_flowTimeOnePotential ϕ F⟩
  have hG : ⇑G = flowTimeOnePotential ϕ F := rfl
  have hreal := topologicalPressure_toReal_eq_sSup (ϕ.continuous_toFun 1) G hfinite
  rw [hG] at hreal
  rw [flowTopologicalPressure_def, hreal]
  congr 1
  rw [← image_flowAverage_invariantProbabilities ϕ, Set.image_image]
  refine Set.image_congr fun η hη ↦ ?_
  rw [measureEntropy_flowAverage ϕ η hη, integral_flowAverage_eq_integral_intervalIntegral]
  simp only [flowTimeOnePotential_def]

end Flow
