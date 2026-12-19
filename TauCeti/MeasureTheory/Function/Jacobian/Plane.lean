/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian
public import TauCeti.Analysis.Complex.RealChart

/-!
# Change of variables in the plane for densities scaling by the Jacobian

A density `f` on a region `s` of `ℝ × ℝ` that is `|det dφ|` times `g ∘ φ`, for an injective
differentiable change of coordinates `φ`, is integrable on `s` exactly when `g` is integrable on
`φ '' s`, and has the same integral over `s` as `g` over `φ '' s`. If
instead `f` is the signed `det dφ` times `g ∘ φ`, then the lower Lebesgue integral of `‖f‖ₑ` over
`s` equals that of `‖g‖ₑ` over `φ '' s`, without any orientation assumption. This packages
Mathlib's change of variables formula
(`MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`) for Lebesgue measure on the
plane, where densities of this kind arise as coefficients of two-forms.

## Main results

* `TauCeti.integral_image_eq_integral_of_eq_abs_det_smul`,
  `TauCeti.integrableOn_image_iff_of_eq_abs_det_smul`: the Bochner integral and the integrability
  of a density scaling by `|det dφ|`.
* `TauCeti.setIntegral_det_mul_comp_le_integral`: for a nonnegative Jacobian and a nonnegative
  integrable `g`, the integral of `det dφ · g ∘ φ` over `s` is at most the integral of `g`.
* `TauCeti.setIntegral_Icc_prod_Icc_det_mul_norm_comp_sq_le_integral`: on a rectangle where
  `0 ≤ det dφ ≤ w ∘ φ`, the integral of `(det dφ ‖f ∘ φ‖)²` is at most that of `w ‖f‖²`.
* `TauCeti.integral_image_realChart_inv`: the change of variables along the inversion `w ↦ w⁻¹`
  of the plane, on sets avoiding `0`.
* `TauCeti.lintegral_enorm_image_eq_lintegral_enorm_of_eq_det_smul`: the lower Lebesgue integral
  of the size of a density scaling by `det dφ`.
* `TauCeti.lintegral_ofReal_image_eq_lintegral_ofReal_of_eq_abs_det_mul`: the lower Lebesgue
  integral of the positive part of a real density scaling by `|det dφ|`.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : ℝ × ℝ → ℝ × ℝ}
  {s : Set (ℝ × ℝ)} {f g : ℝ × ℝ → F}

/-- **Change of variables for a density.** If a density `f` on a measurable set `s` is
`|det dφ|` times `g ∘ φ`, for a change of coordinates `φ` that is injective and differentiable on
`s`, then the integral of `g` over `φ '' s` is the integral of `f` over `s`. -/
theorem integral_image_eq_integral_of_eq_abs_det_smul (hs : MeasurableSet s) (hinj : InjOn φ s)
    (hφ : ∀ w ∈ s, DifferentiableAt ℝ φ w)
    (hf : ∀ w ∈ s, f w = |(fderiv ℝ φ w).det| • g (φ w)) :
    ∫ z in φ '' s, g z = ∫ w in s, f w := by
  -- Lebesgue measure on `ℝ × ℝ` is the product measure, an additive Haar measure.
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun w hw ↦ (hφ w hw).hasFDerivAt.hasFDerivWithinAt) hinj]
  exact setIntegral_congr_fun hs fun w hw ↦ (hf w hw).symm

/-- **Change of variables for the integrability of a density.** If a density `f` on a measurable
set `s` is `|det dφ|` times `g ∘ φ`, for a change of coordinates `φ` that is injective and
differentiable on `s`, then `g` is integrable on `φ '' s` exactly when `f` is integrable on `s`. -/
theorem integrableOn_image_iff_of_eq_abs_det_smul (hs : MeasurableSet s) (hinj : InjOn φ s)
    (hφ : ∀ w ∈ s, DifferentiableAt ℝ φ w)
    (hf : ∀ w ∈ s, f w = |(fderiv ℝ φ w).det| • g (φ w)) :
    IntegrableOn g (φ '' s) ↔ IntegrableOn f s := by
  -- Lebesgue measure on `ℝ × ℝ` is the product measure, an additive Haar measure.
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs
    (fun w hw ↦ (hφ w hw).hasFDerivAt.hasFDerivWithinAt) hinj]
  exact integrableOn_congr_fun (fun w hw ↦ (hf w hw).symm) hs

/-- **Change of variables for the size of a density.** If a density `f` on a measurable set `s`
is `det dφ` times `g ∘ φ`, for a change of coordinates `φ` that is injective and differentiable
on `s`, then the lower Lebesgue integral of `‖g‖ₑ` over `φ '' s` is that of `‖f‖ₑ` over `s`. No
orientation, integrability or measurability hypothesis is needed. -/
theorem lintegral_enorm_image_eq_lintegral_enorm_of_eq_det_smul (hs : MeasurableSet s)
    (hinj : InjOn φ s) (hφ : ∀ w ∈ s, DifferentiableAt ℝ φ w)
    (hf : ∀ w ∈ s, f w = (fderiv ℝ φ w).det • g (φ w)) :
    ∫⁻ z in φ '' s, ‖g z‖ₑ = ∫⁻ w in s, ‖f w‖ₑ := by
  -- Lebesgue measure on `ℝ × ℝ` is the product measure, an additive Haar measure.
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun w hw ↦ (hφ w hw).hasFDerivAt.hasFDerivWithinAt) hinj]
  refine setLIntegral_congr_fun hs fun w hw ↦ ?_
  rw [hf w hw, eNorm_smul, Real.eNorm_eq_ofReal_abs]

/-- **Change of variables for the positive part of a density.** If a real density `f` on a
measurable set `s` is `|det dφ|` times `g ∘ φ`, for a change of coordinates `φ` that is injective
and differentiable on `s`, then the lower Lebesgue integral of the positive part of `g` over
`φ '' s` is that of `f` over `s`. No integrability or measurability hypothesis is needed. -/
theorem lintegral_ofReal_image_eq_lintegral_ofReal_of_eq_abs_det_mul {f g : ℝ × ℝ → ℝ}
    (hs : MeasurableSet s) (hinj : InjOn φ s) (hφ : ∀ w ∈ s, DifferentiableAt ℝ φ w)
    (hf : ∀ w ∈ s, f w = |(fderiv ℝ φ w).det| * g (φ w)) :
    ∫⁻ z in φ '' s, ENNReal.ofReal (g z) = ∫⁻ w in s, ENNReal.ofReal (f w) := by
  -- Lebesgue measure on `ℝ × ℝ` is the product measure, an additive Haar measure.
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun w hw ↦ (hφ w hw).hasFDerivAt.hasFDerivWithinAt) hinj]
  refine setLIntegral_congr_fun hs fun w hw ↦ ?_
  rw [hf w hw, ENNReal.ofReal_mul (abs_nonneg _)]

/-- **Change of variables as an inequality.** For a change of coordinates `φ` that is injective and
differentiable on a measurable set `s`, with nonnegative Jacobian there, and a nonnegative
integrable function `g`, the integral of `det dφ · g ∘ φ` over `s` is at most the integral of `g`:
it is the integral of `g` over `φ '' s`. -/
theorem setIntegral_det_mul_comp_le_integral {g : ℝ × ℝ → ℝ} (hs : MeasurableSet s)
    (hinj : InjOn φ s) (hφ : ∀ w ∈ s, DifferentiableAt ℝ φ w)
    (hdet : ∀ w ∈ s, 0 ≤ (fderiv ℝ φ w).det) (hg : ∀ z, 0 ≤ g z) (hgi : Integrable g) :
    ∫ w in s, (fderiv ℝ φ w).det * g (φ w) ≤ ∫ z, g z := by
  rw [← integral_image_eq_integral_of_eq_abs_det_smul hs hinj hφ fun w hw ↦ by
    rw [abs_of_nonneg (hdet w hw), smul_eq_mul]]
  exact setIntegral_le_integral hgi (ae_of_all _ hg)

omit [NormedSpace ℝ F] in
/-- **Absorbing one Jacobian factor by a change of variables.** Let `φ` be injective and
differentiable on the open rectangle `(a, b) × (c, d)`, with `0 ≤ det dφ ≤ w ∘ φ` there for a weight
`w ≥ 0`, and let `w ‖f‖²` be integrable. Then the integral of `(det dφ ‖f ∘ φ‖)²` over the closed
rectangle is at most the integral of `w ‖f‖²`: one factor of the Jacobian is bounded by `w` and the
other is absorbed by the change of variables. -/
theorem setIntegral_Icc_prod_Icc_det_mul_norm_comp_sq_le_integral {w : ℝ × ℝ → ℝ}
    {a b c d : ℝ} (hinj : InjOn φ (Ioo a b ×ˢ Ioo c d))
    (hφ : ∀ z ∈ Ioo a b ×ˢ Ioo c d, DifferentiableAt ℝ φ z)
    (hdet : ∀ z ∈ Ioo a b ×ˢ Ioo c d, 0 ≤ (fderiv ℝ φ z).det)
    (hw : ∀ z ∈ Ioo a b ×ˢ Ioo c d, (fderiv ℝ φ z).det ≤ w (φ z)) (hw₀ : ∀ z, 0 ≤ w z)
    (hint : Integrable fun z ↦ w z * ‖f z‖ ^ 2) :
    ∫ z in Icc a b ×ˢ Icc c d, ((fderiv ℝ φ z).det * ‖f (φ z)‖) ^ 2 ≤
      ∫ z, w z * ‖f z‖ ^ 2 := by
  have hs : MeasurableSet (Ioo a b ×ˢ Ioo c d) := measurableSet_Ioo.prod measurableSet_Ioo
  have hg (z : ℝ × ℝ) : 0 ≤ w z * ‖f z‖ ^ 2 := mul_nonneg (hw₀ z) (sq_nonneg _)
  -- The dominating density `det dφ · (w ‖f‖²) ∘ φ` is integrable on the open rectangle.
  have hint' : IntegrableOn (fun z ↦ (fderiv ℝ φ z).det * (w (φ z) * ‖f (φ z)‖ ^ 2))
      (Ioo a b ×ˢ Ioo c d) :=
    (integrableOn_image_iff_of_eq_abs_det_smul hs hinj hφ
      fun z hz ↦ by rw [abs_of_nonneg (hdet z hz), smul_eq_mul]).1 hint.integrableOn
  -- The boundary of the rectangle is negligible.
  rw [setIntegral_congr_set (s := Icc a b ×ˢ Icc c d) (t := Ioo a b ×ˢ Ioo c d) (by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc.symm Ioo_ae_eq_Icc.symm)]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hint'
    ((ae_restrict_iff' hs).2 (ae_of_all _ fun z hz ↦ ?_))).trans
    (setIntegral_det_mul_comp_le_integral hs hinj hφ hdet hg hint)
  -- `(det dφ ‖f ∘ φ‖)² ≤ det dφ · w (φ) ‖f ∘ φ‖²`.
  rw [mul_pow, sq ((fderiv ℝ φ z).det), mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hw z hz) (sq_nonneg _))
    (hdet z hz)

/-- **Change of variables along the inversion.** For a measurable set `s` of the plane avoiding
`0`, the integral of `g` over the image of `s` under the inversion `ι = realChart (·⁻¹)` is the
integral of `det dι • g ∘ ι` over `s`. -/
theorem integral_image_realChart_inv (hs : MeasurableSet s)
    (hs0 : ∀ w ∈ s, Complex.equivRealProdCLM.symm w ≠ 0) (g : ℝ × ℝ → F) :
    ∫ z in Complex.realChart (·⁻¹) '' s, g z =
      ∫ w in s, (fderiv ℝ (Complex.realChart (·⁻¹)) w).det • g (Complex.realChart (·⁻¹) w) :=
  integral_image_eq_integral_of_eq_abs_det_smul hs Complex.realChart_inv_involutive.injective.injOn
    (fun w hw ↦ (Complex.contDiffAt_realChart_inv (hs0 w hw) (n := 1)).differentiableAt
      one_ne_zero)
    fun w hw ↦ by
      rw [abs_of_nonneg (by rw [Complex.det_fderiv_realChart_inv (hs0 w hw)]; positivity)]

end TauCeti
