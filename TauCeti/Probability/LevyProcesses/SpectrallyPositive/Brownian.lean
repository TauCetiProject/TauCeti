/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.LevyTriplet
public import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Basic
import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Triplet

/-!
# Spectral positivity of scaled Brownian motion

A nonzero scalar multiple of Brownian motion with measurable coordinates is spectrally positive.
-/

public section

open MeasureTheory TauCeti
open scoped NNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- A nonzero real scalar multiple of Brownian motion with measurable coordinates is spectrally
positive. -/
theorem IsBrownianReal.isSpectrallyPositive_const_mul (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) {σ : ℝ} (hσ : σ ≠ 0) :
    IsSpectrallyPositive (fun t ω ↦ σ * B t ω) P := by
  have hL : IsLevyProcess (fun t ω ↦ σ * B t ω) P := by
    simpa using (IsLevyProcess.of_isBrownianReal hB hm).affine 0 σ
  have hT : HasLevyTriplet (P.map fun ω ↦ σ * B 1 ω)
      (.gaussian 0 (.mk (σ ^ 2) (sq_nonneg _))) := by
    simpa using hB.hasLevyTriplet_map_const_add_const_mul 0 σ
  exact (isSpectrallyPositive_iff hL hT).2 (by simp [← NNReal.coe_eq_zero, hσ])

end ProbabilityTheory
