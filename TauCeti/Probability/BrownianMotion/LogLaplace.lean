/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import TauCeti.Probability.InfinitelyDivisible.LogLaplace.RightInverse
import TauCeti.Probability.InfinitelyDivisible.LogLaplace.Gaussian

/-!
# Laplace exponent of scaled Brownian motion

The time-one law of pre-Brownian motion scaled by `σ` has Laplace exponent
`ψ(s) = σ² s² / 2` and right inverse `Φ(q) = √(2 q / σ²)`. This includes the convention
`Φ(q) = 0` when `q < 0` or `σ = 0`. Both are the formulas for the centered Gaussian law `N(0, σ²)`.
-/

public section

open MeasureTheory TauCeti
open scoped NNReal

namespace ProbabilityTheory.IsPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The time-one law of pre-Brownian motion scaled by `σ` is `N(0, σ²)`. -/
private theorem map_const_mul_eval_one (hB : IsPreBrownianReal B P) (σ : ℝ) :
    P.map (fun ω ↦ σ * B 1 ω) = gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg _)) := by
  simpa using (gaussianReal_const_mul (hB.hasLaw_eval 1) σ).map_eq

/-- The time-one Laplace exponent of pre-Brownian motion scaled by `σ` is `σ² s² / 2` for every
real `s`. -/
theorem logLaplace_map_const_mul (hB : IsPreBrownianReal B P) (σ s : ℝ) :
    logLaplace (P.map fun ω ↦ σ * B 1 ω) s = σ ^ 2 * s ^ 2 / 2 := by
  simp [hB.map_const_mul_eval_one, logLaplace_gaussianReal]

/-- The right inverse of the time-one Laplace exponent of pre-Brownian motion scaled by `σ` is
`√(2 q / σ²)`. Both sides are zero for `q < 0` or `σ = 0`. -/
theorem logLaplaceRightInv_map_const_mul (hB : IsPreBrownianReal B P) (σ q : ℝ) :
    logLaplaceRightInv (P.map fun ω ↦ σ * B 1 ω) q = √(2 * q / σ ^ 2) := by
  rw [hB.map_const_mul_eval_one, logLaplaceRightInv_gaussianReal_zero, NNReal.coe_mk]

end ProbabilityTheory.IsPreBrownianReal
