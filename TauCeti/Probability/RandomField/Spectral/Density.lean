/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Bochner.CharFun.Inversion
public import TauCeti.Probability.RandomField.MeanSquareContinuity
import TauCeti.Analysis.Bochner.CharFun.Bochner
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Exp.NegAbs
import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Spectral densities of integrable covariances

Let `C` be the covariance of a mean-square continuous second-order stationary field on a
finite-dimensional real inner product space `E` of dimension `d`, so that `C = charFun F` for its
spectral measure `F` (`TauCeti.IsSecondOrderStationary.existsUnique_spectralMeasure`). When `C` is
integrable, `F` is absolutely continuous with the continuous nonnegative **spectral density**

`f(ω) = (2π)^{-d} Re ∫ exp(-i⟪h, ω⟫) C(h) dh`,

and conversely `C(h) = ∫ cos⟪h, ω⟫ f(ω) dω`. This is the inversion formula of the Fourier pair
between covariance and spectral density on the angular-frequency side, where
`charFun F h = ∫ exp(i⟪ω, h⟫) dF(ω)`.

In the ordinary-frequency convention `∫ exp(2πi⟪h, ξ⟫) dG(ξ)` of Mathlib's Fourier transform, the
spectral measure of `C` is the image `G` of `F` under `ω ↦ ω / (2π)`. Whenever `F` has a density
`f`, `G` has the density `(2π)^d f(2πξ)`; for integrable `C` this is `Re 𝓕 C(ξ)`.

The proofs read Tau Ceti's Fourier inversion for measures,
`MeasureTheory.Measure.eq_withDensity_re_fourierInv_charFun`, through the substitution
`h = -2πv`, which converts Mathlib's `2π`-convention into the angular one.

## Main declarations

* `TauCeti.spectralDensity C`: the function `f` above.
* `TauCeti.spectralDensity_eq_re_fourier`: `f(ω) = (2π)^{-d} Re 𝓕 C(ω / (2π))`.
* `TauCeti.spectralDensity_eq_charFunDensity`: on `ℝ` it is the inversion density
  `MeasureTheory.Measure.charFunDensity` of the measure with characteristic function `C`.
* `TauCeti.spectralDensity_of_not_integrable`: the function is `0` when `C` is not integrable.
* `TauCeti.spectralDensity_const_mul`: the density of `c C` is `c` times the density of `C`.
* `TauCeti.continuous_spectralDensity`, `TauCeti.spectralDensity_nonneg` and
  `TauCeti.integrable_spectralDensity`: the density is continuous, and nonnegative and integrable
  for a continuous positive definite `C`.
* `MeasureTheory.Measure.eq_withDensity_spectralDensity`: a finite measure whose characteristic
  function is an integrable real function `C` has density `spectralDensity C`.
* `TauCeti.integral_cos_inner_mul_spectralDensity`: `∫ cos⟪h, ω⟫ f(ω) dω = C(h)`.
* `TauCeti.IsSecondOrderStationary.stationaryCov_eq_integral_cos_inner_mul_spectralDensity`: the
  same identity for the covariance of a mean-square continuous stationary field.
* `TauCeti.map_inv_two_pi_smul_withDensity_ofReal`: if `F` has the density `f`, then the
  ordinary-frequency measure `F.map (ω ↦ ω / (2π))` has the density `(2π)^d f(2πξ)`.
* `MeasureTheory.Measure.map_inv_two_pi_smul_eq_withDensity_re_fourier`: for integrable `C` that
  density is `Re 𝓕 C`.
* `TauCeti.spectralDensity_exp_neg_mul_abs` and `TauCeti.spectralDensity_exp_neg_mul_sq_norm`:
  for `a > 0` the exponential covariance `e^{-a|h|}` on `ℝ` has the Cauchy density
  `a / (π(a² + ω²))`, and the Gaussian covariance `e^{-a‖h‖²}` on `E` has the density
  `(4πa)^{-d/2} e^{-‖ω‖²/(4a)}`; `TauCeti.spectralDensity_exp_neg_abs` and
  `TauCeti.spectralDensity_exp_neg_sq_norm` are the cases `a = 1`.

## References

* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer, 1999, §2.5,
  (11), p. 25.
* J.-P. Chilès and P. Delfiner, *Geostatistics: Modeling Spatial Uncertainty*, 2nd ed., Wiley,
  2012, p. 68.
* A. E. Gelfand, P. J. Diggle, M. Fuentes and P. Guttorp (eds.), *Handbook of Spatial
  Statistics*, CRC Press, 2010, chapter 2 by T. Gneiting and P. Guttorp, (2.7), p. 20.
-/

public section

noncomputable section

open MeasureTheory Complex
open scoped FourierTransform RealInnerProductSpace Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace TauCeti

/-- The **spectral density** of a real function `C` on a finite-dimensional real inner product
space `E` of dimension `d`: `f(ω) = (2π)^{-d} Re ∫ exp(-i⟪h, ω⟫) C(h) dh`. For a stationary
covariance `C` that is integrable this is the density of the spectral measure
(`MeasureTheory.Measure.eq_withDensity_spectralDensity`). If `C` is not integrable the integral
takes Mathlib's default value and the function is `0`. -/
def spectralDensity (C : E → ℝ) (ω : E) : ℝ :=
  ((2 * π) ^ Module.finrank ℝ E)⁻¹ * (∫ h, cexp (-(⟪h, ω⟫ * I)) * C h).re

theorem spectralDensity_def (C : E → ℝ) (ω : E) :
    spectralDensity C ω =
      ((2 * π) ^ Module.finrank ℝ E)⁻¹ * (∫ h, cexp (-(⟪h, ω⟫ * I)) * C h).re := by
  rw [spectralDensity]

/-- The spectral density is a rescaled Fourier transform in Mathlib's `2π`-convention:
`f(ω) = (2π)^{-d} Re 𝓕 C(ω / (2π))`. -/
theorem spectralDensity_eq_re_fourier (C : E → ℝ) (ω : E) :
    spectralDensity C ω = ((2 * π) ^ Module.finrank ℝ E)⁻¹ *
      (𝓕 (fun h ↦ (C h : ℂ)) ((2 * π)⁻¹ • ω)).re := by
  rw [spectralDensity_def, Real.fourier_eq']
  congr 2
  refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
  simp only [smul_eq_mul, real_inner_smul_right]
  field_simp
  push_cast
  ring_nf

/-- The spectral density is the real part of the inverse Fourier transform, in Mathlib's
`2π`-convention, of `v ↦ C((-2π) • v)`: substitute `h = -2πv`. -/
theorem spectralDensity_eq_re_fourierInv (C : E → ℝ) (ω : E) :
    spectralDensity C ω = (𝓕⁻ (fun v ↦ (C ((-2 * π) • v) : ℂ)) ω).re := by
  rw [spectralDensity_eq_re_fourier, fourierInv_comp_smul (fun h ↦ (C h : ℂ)) (-2 * π),
    Real.fourierInv_eq_fourier_neg, Complex.smul_re, smul_eq_mul]
  simp [abs_of_pos Real.pi_pos]

/-- On the real line the spectral density of a real characteristic function is the inversion
density `MeasureTheory.Measure.charFunDensity` of the measure. -/
theorem spectralDensity_eq_charFunDensity {C : ℝ → ℝ} {μ : Measure ℝ}
    (hμ : ∀ t, charFun μ t = C t) (x : ℝ) : spectralDensity C x = μ.charFunDensity x := by
  simp_rw [spectralDensity_eq_re_fourierInv, Measure.charFunDensity_eq_re_fourierInv, hμ]

/-- The spectral density of a non-integrable function is `0`. -/
theorem spectralDensity_of_not_integrable {C : E → ℝ} (hC : ¬Integrable C) :
    spectralDensity C = 0 := by
  have hC' : ¬Integrable fun v ↦ (C ((-2 * π) • v) : ℂ) := fun h ↦
    hC ((integrable_comp_smul_iff volume C neg_two_pi_ne_zero).1 (by simpa using h.re))
  funext ω
  rw [spectralDensity_eq_re_fourierInv, Real.fourierInv_eq_zero_of_not_integrable hC']
  simp

/-- The spectral density is linear in a constant factor of the covariance: the density of
`c C` is `c` times the density of `C`. -/
theorem spectralDensity_const_mul (c : ℝ) (C : E → ℝ) (ω : E) :
    spectralDensity (fun h ↦ c * C h) ω = c * spectralDensity C ω := by
  simp_rw [spectralDensity_def, ofReal_mul, mul_left_comm _ (c : ℂ), integral_const_mul,
    re_ofReal_mul]
  ring

/-- The spectral density of every real function is continuous. -/
theorem continuous_spectralDensity (C : E → ℝ) : Continuous (spectralDensity C) := by
  by_cases hC : Integrable C
  · rw [funext (spectralDensity_eq_re_fourierInv C)]
    exact continuous_re.comp
      ((hC.ofReal (𝕜 := ℂ)).comp_smul neg_two_pi_ne_zero).continuous_fourierInv
  · rw [spectralDensity_of_not_integrable hC]
    exact continuous_const

/-- The spectral density of a continuous real positive definite function is nonnegative. -/
theorem spectralDensity_nonneg {C : E → ℝ} (hpd : IsPositiveDefiniteSub fun h ↦ (C h : ℂ))
    (hc : Continuous C) (ω : E) : 0 ≤ spectralDensity C ω := by
  rw [spectralDensity_eq_re_fourierInv]
  exact fourierInv_re_nonneg_of_posSemidef _
    (isPositiveDefiniteSub_iff_posSemidef.1 (hpd.comp_smul (-2 * π))) (by fun_prop) ω

/-- The spectral density of a continuous real positive definite function is integrable. -/
theorem integrable_spectralDensity {C : E → ℝ} (hpd : IsPositiveDefiniteSub fun h ↦ (C h : ℂ))
    (hc : Continuous C) : Integrable (spectralDensity C) := by
  rw [funext (spectralDensity_eq_re_fourierInv C)]
  exact (integrable_fourierInv_of_posSemidef _
    (isPositiveDefiniteSub_iff_posSemidef.1 (hpd.comp_smul (-2 * π))) (by fun_prop)).re

/-- **Change of variables to ordinary frequency.** If a measure has the density `f` with respect
to Lebesgue measure on a real inner product space of dimension `d`, then its image under
`ω ↦ ω / (2π)` has the density `(2π)^d f(2πξ)`. No measurability of `f` is needed. -/
theorem map_inv_two_pi_smul_withDensity_ofReal (f : E → ℝ) :
    (volume.withDensity fun ω ↦ ENNReal.ofReal (f ω)).map (fun ω ↦ (2 * π)⁻¹ • ω) =
      volume.withDensity fun ξ ↦
        ENNReal.ofReal ((2 * π) ^ Module.finrank ℝ E * f ((2 * π) • ξ)) := by
  let A : E ≃L[ℝ] E := .smulLeft (Units.mk0 (2 * π)⁻¹ (inv_ne_zero Real.two_pi_pos.ne'))
  have hA (ω : E) : A ω = (2 * π)⁻¹ • ω := by
    simp only [A, ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def, Units.val_mk0]
  have hdet : (A : E →ₗ[ℝ] E) = (2 * π)⁻¹ • LinearMap.id := LinearMap.ext hA
  rw [show (fun ω : E ↦ (2 * π)⁻¹ • ω) = fun ω ↦ 0 + A ω by simp only [hA, zero_add],
    Measure.map_affine_withDensity]
  congr 1 with ξ
  have hsymm : A.symm ξ = (2 * π) • ξ :=
    A.symm_apply_eq.2 (by rw [hA, inv_smul_smul₀ Real.two_pi_pos.ne'])
  rw [hdet, LinearMap.det_smul, LinearMap.det_id, mul_one, inv_pow, inv_inv, sub_zero, hsymm,
    abs_of_pos (pow_pos Real.two_pi_pos _), ENNReal.ofReal_mul (pow_nonneg Real.two_pi_pos.le _)]

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

/-- **Integrable covariances have a spectral density.** A finite measure `F` on a
finite-dimensional real inner product space whose characteristic function is an integrable real
function `C` has the continuous nonnegative density
`spectralDensity C ω = (2π)^{-d} Re ∫ exp(-i⟪h, ω⟫) C(h) dh` with respect to Lebesgue measure.
Stein, §2.5, (11), p. 25; Chilès–Delfiner, p. 68; Handbook of Spatial Statistics, (2.7),
p. 20. -/
theorem eq_withDensity_spectralDensity {C : E → ℝ} (F : Measure E) [IsFiniteMeasure F]
    (hF : ∀ h, charFun F h = C h) (hC : Integrable C) :
    F = volume.withDensity fun ω ↦ ENNReal.ofReal (spectralDensity C ω) := by
  have hφ : charFun F = fun h ↦ (C h : ℂ) := funext hF
  have hint : Integrable (charFun F) := hφ ▸ hC.ofReal (𝕜 := ℂ)
  conv_lhs => rw [eq_withDensity_re_fourierInv_charFun hint]
  simp_rw [hφ, spectralDensity_eq_re_fourierInv]

/-- **The spectral measure in ordinary frequency.** If a finite measure `F` has an integrable
real characteristic function `C`, then its image `G` under `ω ↦ ω / (2π)`, which represents `C`
in the convention `C(h) = ∫ exp(2πi⟪h, ξ⟫) dG(ξ)` of Mathlib's Fourier transform, has the density
`Re 𝓕 C`. This is `TauCeti.map_inv_two_pi_smul_withDensity_ofReal` applied to the density
`f = spectralDensity C`, since `(2π)^d f(2πξ) = Re 𝓕 C(ξ)`. -/
theorem map_inv_two_pi_smul_eq_withDensity_re_fourier {C : E → ℝ} (F : Measure E)
    [IsFiniteMeasure F] (hF : ∀ h, charFun F h = C h) (hC : Integrable C) :
    F.map (fun ω ↦ (2 * π)⁻¹ • ω) =
      volume.withDensity fun ξ ↦ ENNReal.ofReal (𝓕 (fun h ↦ (C h : ℂ)) ξ).re := by
  rw [F.eq_withDensity_spectralDensity hF hC, map_inv_two_pi_smul_withDensity_ofReal]
  congr 2 with ξ
  rw [spectralDensity_eq_re_fourier, inv_smul_smul₀ Real.two_pi_pos.ne',
    mul_inv_cancel_left₀ (pow_ne_zero _ Real.two_pi_pos.ne')]

end MeasureTheory.Measure

namespace TauCeti

/-- **The inversion formula for covariances.** A continuous, integrable, real positive definite
function `C` is the cosine transform `C(h) = ∫ cos⟪h, ω⟫ f(ω) dω` of its spectral density
`f = spectralDensity C`. -/
theorem integral_cos_inner_mul_spectralDensity {C : E → ℝ}
    (hpd : IsPositiveDefiniteSub fun h ↦ (C h : ℂ)) (hc : Continuous C) (hC : Integrable C)
    (h : E) : ∫ ω, Real.cos ⟪h, ω⟫ * spectralDensity C ω = C h := by
  obtain ⟨F, ⟨hF, hFC⟩, -⟩ := (bochner_charFun fun h ↦ (C h : ℂ)).1 ⟨by fun_prop, hpd⟩
  calc ∫ ω, Real.cos ⟪h, ω⟫ * spectralDensity C ω
      = ∫ ω, Real.cos ⟪ω, h⟫ ∂F := by
        rw [F.eq_withDensity_spectralDensity (congrFun hFC) hC,
          integral_withDensity_eq_integral_toReal_smul
            (continuous_spectralDensity C).measurable.ennreal_ofReal
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (spectralDensity_nonneg hpd hc ω), smul_eq_mul, mul_comm,
          real_inner_comm]
    _ = C h := by rw [integral_cos_inner_eq_re_charFun, hFC, ofReal_re]

/-- The spectral density of a continuous, integrable, real positive definite function `C` has
total mass `C(0)`. -/
theorem integral_spectralDensity {C : E → ℝ} (hpd : IsPositiveDefiniteSub fun h ↦ (C h : ℂ))
    (hc : Continuous C) (hC : Integrable C) : ∫ ω, spectralDensity C ω = C 0 := by
  simpa using integral_cos_inner_mul_spectralDensity hpd hc hC 0

/-- **The covariance of a stationary field as a cosine transform.** The stationary covariance `C`
of a mean-square continuous second-order stationary field on a finite-dimensional real inner
product space, if integrable, is the cosine transform `C(h) = ∫ cos⟪h, ω⟫ f(ω) dω` of its
spectral density `f = spectralDensity C`. -/
theorem IsSecondOrderStationary.stationaryCov_eq_integral_cos_inner_mul_spectralDensity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {Z : E → Ω → ℝ}
    (hZ : IsSecondOrderStationary Z P) (hms : IsMeanSquareContinuous Z P)
    (hC : Integrable (stationaryCov Z P)) (h : E) :
    stationaryCov Z P h = ∫ ω, Real.cos ⟪h, ω⟫ * spectralDensity (stationaryCov Z P) ω := by
  have hpd := hZ.isPositiveDefiniteSub_stationaryCov
  exact (integral_cos_inner_mul_spectralDensity hpd (continuous_of_isPositiveDefiniteSub hpd
    (hZ.isMeanSquareContinuous_iff_continuousAt.1 hms)) hC h).symm

/-! ### Examples -/

/-- The exponential covariance `e^{-a|h|}` on `ℝ` with `a > 0` has the Cauchy spectral density
`a / (π(a² + ω²))`. -/
theorem spectralDensity_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    spectralDensity (fun h : ℝ ↦ Real.exp (-(a * |h|))) ω = a / (π * (a ^ 2 + ω ^ 2)) := by
  rw [spectralDensity_eq_re_fourier, fourier_exp_neg_mul_abs ha, ofReal_re, Module.finrank_self,
    pow_one, smul_eq_mul]
  field_simp

/-- The exponential covariance `e^{-|h|}` on `ℝ` has the Cauchy spectral density
`1 / (π(1 + ω²))`. -/
theorem spectralDensity_exp_neg_abs (ω : ℝ) :
    spectralDensity (fun h : ℝ ↦ Real.exp (-|h|)) ω = (π * (1 + ω ^ 2))⁻¹ := by
  simpa using spectralDensity_exp_neg_mul_abs one_pos ω

/-- The Gaussian covariance `e^{-a‖h‖²}` with `a > 0` on a real inner product space of dimension
`d` has the spectral density `(4πa)^{-d/2} e^{-‖ω‖²/(4a)}`. -/
theorem spectralDensity_exp_neg_mul_sq_norm {a : ℝ} (ha : 0 < a) (ω : E) :
    spectralDensity (fun h : E ↦ Real.exp (-(a * ‖h‖ ^ 2))) ω =
      (4 * π * a) ^ (-(Module.finrank ℝ E / 2 : ℝ)) * Real.exp (-‖ω‖ ^ 2 / (4 * a)) := by
  have hfun : (fun v : E ↦ ((Real.exp (-(a * ‖(-2 * π) • v‖ ^ 2)) : ℝ) : ℂ)) =
      fun v ↦ ((Real.exp (-(4 * π ^ 2 * a * ‖v‖ ^ 2)) : ℝ) : ℂ) := by
    funext v
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring_nf
  rw [spectralDensity_eq_re_fourierInv, hfun, fourierInv_exp_neg_mul_norm_sq ha, ofReal_re,
    heatKernel_apply, neg_div]

/-- The Gaussian covariance `e^{-‖h‖²}` on a real inner product space of dimension `d` has the
spectral density `(4π)^{-d/2} e^{-‖ω‖²/4}`. -/
theorem spectralDensity_exp_neg_sq_norm (ω : E) :
    spectralDensity (fun h : E ↦ Real.exp (-‖h‖ ^ 2)) ω =
      (4 * π) ^ (-(Module.finrank ℝ E / 2 : ℝ)) * Real.exp (-‖ω‖ ^ 2 / 4) := by
  simpa using spectralDensity_exp_neg_mul_sq_norm one_pos ω

end TauCeti
