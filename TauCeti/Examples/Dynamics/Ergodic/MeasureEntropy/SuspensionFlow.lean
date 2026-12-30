/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
public import TauCeti.Examples.Dynamics.Ergodic.SuspensionFlow
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Flow.Suspension

/-!
# Worked example: the entropy of a suspension flow under a constant roof

Under a constant roof `c > 0`, the time-`c` map of the suspension flow of `T` is
`(x, s) ↦ (T x, s)`, so it should have the entropy of `T`. This is what Abramov's formula gives.
-/

public section

open MeasureTheory

namespace TauCeti.MeasureEntropyExamples

open Examples.SuspensionFlow

variable {X : Type*} [MeasurableSpace X] {T : X ≃ᵐ X} {μ : Measure X} {c : ℝ}

/-- **Check.** Under the constant roof `c`, the time-`c` map of the suspension flow of `T` has the
entropy of `T`. -/
theorem measureEntropy_vadd_const [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    (hc : 0 < c) :
    measureEntropy (suspensionProbability (isSuspensionRoof_const T hc) μ)
      (c +ᵥ · : SuspensionSpace (isSuspensionRoof_const T hc) → _) = measureEntropy μ T := by
  rw [measureEntropy_vadd_suspensionProbability _ hT (integrable_const c), abs_of_pos hc,
    integral_const, probReal_univ, one_smul,
    ENNReal.mul_div_cancel (by simpa using hc) ENNReal.ofReal_ne_top]

end TauCeti.MeasureEntropyExamples
