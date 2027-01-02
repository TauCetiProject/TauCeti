/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Bochner.CharFun.Inversion
public import TauCeti.Probability.Distributions.Cauchy.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The characteristic function of the Cauchy law and Fourier inversion

The characteristic function `exp (i t x₀ - γ |t|)` of the Cauchy law of location `x₀` and scale
`γ ≠ 0` has a corner at `0`: it is not differentiable there, as befits a law without a first
moment. It is integrable, and Fourier inversion recovers the Cauchy density from it. The inversion
formula also holds at `γ = 0`, where both sides vanish: the density is the zero function by Lean's
conventions, and the characteristic function of the point mass at `x₀` has modulus one, so it is not
integrable.

## Main results

* `TauCeti.Probability.norm_charFun_cauchyMeasure`: the modulus of the characteristic function is
  `exp (-γ |t|)`.
* `TauCeti.Probability.differentiableAt_charFun_cauchyMeasure_zero_iff`: the characteristic
  function is differentiable at `0` exactly when the scale is zero.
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

/-- The characteristic function `exp (i t x₀ - γ |t|)` of the Cauchy law of location `x₀` and scale
`γ` is differentiable at `0` exactly when the scale is zero, that is, when the law is the point mass
at `x₀`. -/
@[simp]
theorem differentiableAt_charFun_cauchyMeasure_zero_iff {x₀ : ℝ} {γ : ℝ≥0} :
    DifferentiableAt ℝ (charFun (cauchyMeasure x₀ γ)) 0 ↔ γ = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hγ
    -- Otherwise `|t| = -γ⁻¹ log ‖charFun (cauchyMeasure x₀ γ) t‖` would be differentiable at `0`.
    have hlog : DifferentiableAt ℝ
        (fun t ↦ -(γ : ℝ)⁻¹ * Real.log ‖charFun (cauchyMeasure x₀ γ) t‖) 0 :=
      ((h.norm ℂ (by simp)).log (by simp)).const_mul _
    refine not_differentiableAt_abs_zero (hlog.congr_of_eventuallyEq (.of_forall fun t ↦ ?_))
    have : (γ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hγ
    simp only [norm_charFun_cauchyMeasure, Real.log_exp]
    field_simp
  · rintro rfl
    have : charFun (cauchyMeasure x₀ 0) = fun t : ℝ ↦ Complex.exp (t * x₀ * Complex.I) := by
      ext t
      simp
    rw [this]
    fun_prop

/-- The characteristic function of a Cauchy law is integrable exactly when the scale is nonzero. -/
@[simp↓]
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
  · simp [hγ]
  · exact Measure.charFunDensity_eq_of_eq_withDensity (integrable_charFun_cauchyMeasure_iff.2 hγ)
      (contDiff_cauchyPDFReal x₀ γ (n := 0)).continuous
      (fun x ↦ (cauchyPDF_pos x₀ hγ x).le)
      (by rw [cauchyMeasure_of_scale_ne_zero x₀ hγ, funext (cauchyPDF_def x₀ γ)])

end TauCeti.Probability
