/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.LipschitzSmooth
public import TauCeti.InformationTheory.FisherInformation.Relative
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Bounds for the relative score

The relative Fisher information controls the pairing of the score with a displacement
field by Cauchy–Schwarz. For nonnegative functions with Lipschitz gradient, the information
is finite against any finite reference measure, even when the density vanishes.
-/

public section

open MeasureTheory TauCeti
open scoped ENNReal Gradient InnerProductSpace NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] {f : E → ℝ}

/-- A nonnegative function with `K`-Lipschitz gradient has relative Fisher information
at most `2 K` times the mass of the reference measure. -/
theorem TauCeti.LipschitzSmoothWith.relativeFisherInformation_le {K : ℝ≥0}
    (hf : LipschitzSmoothWith ℝ K f) (hn : ∀ x, 0 ≤ f x) (μ : Measure E) :
    μ.relativeFisherInformation f ≤ ENNReal.ofReal (2 * K) * μ Set.univ := by
  rw [Measure.relativeFisherInformation_def, ← lintegral_const]
  refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
  rcases (hn x).eq_or_lt with hx | hx
  · rw [← hx, div_zero]
    positivity
  exact (div_le_iff₀ hx).2 (by simpa using hf.norm_gradient_sq_le hn x)

/-- The squared pairing of the relative score with a vector field is bounded by the
relative Fisher information times the squared `L²` norm of the field under the law. -/
theorem MeasureTheory.Measure.enorm_integral_inner_gradient_log_sq_le
    [BorelSpace E] [SecondCountableTopology E] (μ : Measure E) (hf : Differentiable ℝ f)
    (v : E → E) :
    let ν := μ.withDensity fun x ↦ ENNReal.ofReal (f x)
    ‖∫ x, ⟪∇ (fun y ↦ Real.log (f y)) x, v x⟫_ℝ ∂ν‖ₑ ^ 2 ≤
      μ.relativeFisherInformation f * eLpNorm v 2 ν ^ 2 := by
  intro ν
  refine (pow_le_pow_left₀ (bot_le : (0 : ℝ≥0∞) ≤ _)
    (enorm_integral_inner_le (𝕜 := ℝ) (μ := ν) (u := ∇ fun y ↦ Real.log (f y))
      (v := v) (p := 2) (q := 2)) 2).trans_eq ?_
  rw [mul_pow, eLpNorm_two_sq_eq_lintegral (measurable_gradient _).aestronglyMeasurable,
    μ.relativeFisherInformation_eq_lintegral_gradient_log hf]
