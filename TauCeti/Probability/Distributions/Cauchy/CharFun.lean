/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Bochner.CharFun.Inversion
public import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Fourier inversion for the Cauchy law

The characteristic function `exp (i t x₀ - γ |t|)` of the Cauchy law of location `x₀` and scale
`γ ≠ 0` is integrable, and Fourier inversion recovers the Cauchy density from it. The second
statement also holds at `γ = 0`, where both sides vanish: the density is the zero function by Lean's
conventions, and the characteristic function of the point mass at `x₀` has modulus one, so it is not
integrable.

## Main results

* `TauCeti.Probability.norm_charFun_cauchyMeasure`: the modulus of the characteristic function is
  `exp (-γ |t|)`.
* `TauCeti.Probability.integrable_charFun_cauchyMeasure_iff`: the characteristic function is
  integrable exactly when the scale is nonzero.
* `TauCeti.Probability.charFunDensity_cauchyMeasure`: the inversion density of a Cauchy law is its
  density.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability

/-- The modulus of the characteristic function of the Cauchy law of scale `γ` is `exp (-γ |t|)`. -/
@[simp↓]
theorem norm_charFun_cauchyMeasure (x₀ : ℝ) (γ : ℝ≥0) (t : ℝ) :
    ‖charFun (cauchyMeasure x₀ γ) t‖ = Real.exp (-(γ * |t|)) := by
  simp [Complex.norm_exp]

/-- The characteristic function of a Cauchy law is integrable exactly when the scale is nonzero. -/
@[simp]
theorem integrable_charFun_cauchyMeasure_iff {x₀ : ℝ} {γ : ℝ≥0} :
    Integrable (charFun (cauchyMeasure x₀ γ)) ↔ γ ≠ 0 := by
  rw [← integrable_norm_iff measurable_charFun.aestronglyMeasurable,
    funext (norm_charFun_cauchyMeasure x₀ γ)]
  refine ⟨?_, fun hγ ↦ ?_⟩
  · rintro h rfl
    have : IsFiniteMeasure (volume : Measure ℝ) := by simpa [integrable_const_iff] using h
    exact measure_ne_top volume Set.univ Real.volume_univ
  · simpa only [neg_mul] using integrable_exp_neg_mul_abs (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hγ))

/-- The inversion density of a Cauchy law is its density. For `γ = 0` both sides are `0`. -/
@[simp]
theorem charFunDensity_cauchyMeasure (x₀ : ℝ) (γ : ℝ≥0) :
    (cauchyMeasure x₀ γ).charFunDensity = cauchyPDFReal x₀ γ := by
  by_cases hγ : γ = 0
  · ext x
    rw [Measure.charFunDensity_of_not_integrable
      (integrable_charFun_cauchyMeasure_iff.not.2 (not_not.2 hγ))]
    simp [cauchyPDFReal_def, hγ]
  · exact Measure.charFunDensity_eq_of_eq_withDensity (integrable_charFun_cauchyMeasure_iff.2 hγ)
      (contDiff_cauchyPDFReal x₀ γ (n := 0)).continuous
      (fun x ↦ by rw [Pi.zero_apply, cauchyPDFReal_def]; positivity)
      (by rw [cauchyMeasure_of_scale_ne_zero x₀ hγ, funext (cauchyPDF_def x₀ γ)])

end TauCeti.Probability
