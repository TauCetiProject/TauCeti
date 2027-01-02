/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Basic
import TauCeti.Probability.BrownianMotion.LevyTriplet
import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Triplet

/-!
# Spectral positivity of Brownian motion with drift

For a Brownian motion `B` with measurable coordinates and real `b` and `σ ≠ 0`, the process
`t ↦ b t + σ B t` is spectrally positive
(`ProbabilityTheory.IsBrownianReal.isSpectrallyPositive_affine`).
-/

public section

open MeasureTheory TauCeti
open scoped NNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- If `B` is a Brownian motion with measurable coordinates and `σ ≠ 0`, then `t ↦ b t + σ B t` is
spectrally positive for every real `b`. For `σ = 0` this is the drift `t ↦ b t`, which is not
spectrally positive when `b ≥ 0`. -/
theorem IsBrownianReal.isSpectrallyPositive_affine (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (b : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    IsSpectrallyPositive (fun t ω ↦ b * t + σ * B t ω) P := by
  have hT : HasLevyTriplet (P.map fun ω ↦ b * (1 : ℝ≥0) + σ * B 1 ω)
      (.gaussian b (.mk (σ ^ 2) (sq_nonneg _))) := by
    simpa using hB.hasLevyTriplet_map_const_add_const_mul b σ
  exact (isSpectrallyPositive_iff ((IsLevyProcess.of_isBrownianReal hB hm).affine b σ) hT).2
    (by simp [← NNReal.coe_eq_zero, hσ])

end ProbabilityTheory
