/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Integrability of functions of quadratic growth against Gaussian measures

A Gaussian measure on a separable Banach space has finite moments of every order, by Fernique's
theorem (Mathlib's `ProbabilityTheory.IsGaussian.memLp_id`). In particular every almost everywhere
strongly measurable function bounded by `a + b ‖x‖ + c ‖x‖²` is integrable
(`ProbabilityTheory.IsGaussian.integrable_of_norm_le_quadratic`). This covers the test functions
with bounded second derivative of Gaussian integration by parts and interpolation, and their first
and second derivatives.
-/

public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory.IsGaussian

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] [NormedAddCommGroup F]
  {μ : Measure E} [IsGaussian μ]

/-- A function of at most quadratic growth is integrable for a Gaussian measure. -/
theorem integrable_of_norm_le_quadratic {g : E → F} (hg : AEStronglyMeasurable g μ) (a b c : ℝ)
    (h : ∀ x, ‖g x‖ ≤ a + b * ‖x‖ + c * ‖x‖ ^ 2) : Integrable g μ := by
  have h₁ : Integrable (fun x : E ↦ ‖x‖) μ := IsGaussian.integrable_id.norm
  have h₂ : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := by
    simpa using (IsGaussian.memLp_two_id (μ := μ)).integrable_norm_pow (p := 2) (by norm_num)
  exact Integrable.mono' (((integrable_const a).add (h₁.const_mul b)).add (h₂.const_mul c))
    hg (ae_of_all _ h)

/-- A Lipschitz function is integrable under a Gaussian measure. -/
theorem integrable_of_lipschitzWith {K : ℝ≥0} {g : E → F} (hg : LipschitzWith K g) :
    Integrable g μ := by
  have hbound : ∀ x, ‖g x‖ ≤ ‖g 0‖ + (K : ℝ) * ‖x‖ := by
    intro x
    calc
      ‖g x‖ ≤ ‖g x - g 0‖ + ‖g 0‖ := by
        simpa only [sub_add_cancel] using norm_add_le (g x - g 0) (g 0)
      _ ≤ (K : ℝ) * ‖x - 0‖ + ‖g 0‖ := by gcongr; exact hg.norm_sub_le x 0
      _ = ‖g 0‖ + (K : ℝ) * ‖x‖ := by simp [add_comm]
  exact IsGaussian.integrable_of_norm_le_quadratic hg.continuous.aestronglyMeasurable _ _ 0
    (fun x => by simpa using hbound x)

end ProbabilityTheory.IsGaussian
