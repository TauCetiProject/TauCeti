/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.ComplexMeasure
public import TauCeti.Analysis.Fourier.Continuous
public import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Fourier–Stieltjes multipliers

Convolution with an integrable complex density against a positive measure acts on the inverse
Fourier image of integrable frequency data by its Fourier–Stieltjes symbol. Its bound on every
Bochner `Lᵖ`, for `1 ≤ p ≤ ∞`, is the integral of the absolute value of the density. Taking the
polar density of a finite complex measure gives its total variation as the bound.

The Fourier character is `exp(-2πi⟪y, ξ⟫)`. No spatial integrability assumption is needed on the
inverse Fourier input. In particular these estimates apply to the full Fourier core used to
construct bounded multipliers on Banach-valued spaces. The core identity uses Mathlib’s
`VectorFourier.integral_fourierIntegral_smul_eq_flip`; the estimate uses Minkowski’s integral
inequality and translation invariance.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  §§5.2–5.3.
-/

public section

open MeasureTheory MeasureTheory.VectorMeasure
open scoped ENNReal FourierTransform RealInnerProductSpace

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {μ : Measure V} [SigmaFinite μ] {k : V → ℂ} {v : V → F}

namespace TauCeti

/-- Convolution against a complex density is multiplication by its Fourier–Stieltjes symbol
on inverse transforms of integrable frequency data. -/
theorem integral_smul_fourierInv_eq (hk : Integrable k μ) (hv : Integrable v) (x : V) :
    (∫ y, k y • 𝓕⁻ v (x - y) ∂μ) =
      𝓕⁻ (fun ξ ↦ (∫ y, 𝐞 (-⟪y, ξ⟫) • k y ∂μ) • v ξ) x := by
  let g : V → F := fun ξ ↦ 𝐞 ⟪ξ, x⟫ • v ξ
  have hg : Integrable g := hv.fourierChar_smul (by fun_prop)
  have hinner (y : V) :
      VectorFourier.fourierIntegral 𝐞 volume (innerₗ V).flip g y = 𝓕⁻ v (x - y) := by
    simp only [VectorFourier.fourierIntegral, LinearMap.flip_apply, innerₗ_apply_apply,
      Real.fourierInv_eq, g]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [] with ξ
    rw [← mul_smul, ← Real.fourierChar.map_add_eq_mul]
    rw [inner_sub_right]
    simp only [sub_eq_neg_add, real_inner_comm]
  calc
    _ = ∫ y, k y • VectorFourier.fourierIntegral 𝐞 volume (innerₗ V).flip g y ∂μ := by
      simp_rw [hinner]
    _ = ∫ ξ, VectorFourier.fourierIntegral 𝐞 μ (innerₗ V) k ξ • g ξ :=
      (VectorFourier.integral_fourierIntegral_smul_eq_flip Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hk hg).symm
    _ = _ := by
      simp only [VectorFourier.fourierIntegral, innerₗ_apply_apply, Real.fourierInv_eq, g,
        Circle.smul_def]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with ξ
      exact smul_comm _ _ _

/-- The Fourier–Stieltjes symbol of an integrable density has the same `Lᵖ` multiplier bound
as convolution by that density, including both endpoints. -/
theorem eLpNorm_fourierInv_integral_smul_le (hk : Integrable k μ) (hv : Integrable v)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (𝓕⁻ (fun ξ ↦ (∫ y, 𝐞 (-⟪y, ξ⟫) • k y ∂μ) • v ξ)) p volume ≤
      (∫⁻ y, ‖k y‖ₑ ∂μ) * eLpNorm (𝓕⁻ v) p volume := by
  have hF : AEStronglyMeasurable
      (fun z : V × V ↦ k z.2 • 𝓕⁻ v (z.1 - z.2)) (volume.prod μ) :=
    hk.aestronglyMeasurable.comp_snd.smul
      ((hv.continuous_fourierInv.comp (by fun_prop)).aestronglyMeasurable)
  have heq : 𝓕⁻ (fun ξ ↦ (∫ y, 𝐞 (-⟪y, ξ⟫) • k y ∂μ) • v ξ) =
      fun x ↦ ∫ y, k y • 𝓕⁻ v (x - y) ∂μ :=
    funext fun x ↦ (integral_smul_fourierInv_eq hk hv x).symm
  rw [heq]
  refine (eLpNorm_integral_le_lintegral_eLpNorm hF
    (fun y ↦ continuous_const.smul
      (hv.continuous_fourierInv.comp (continuous_sub_right y))) hp).trans (le_of_eq ?_)
  calc
    _ = ∫⁻ y, ‖k y‖ₑ * eLpNorm (𝓕⁻ v) p volume ∂μ := by
      apply lintegral_congr
      intro y
      convert (eLpNorm_const_smul (k y) (fun x ↦ 𝓕⁻ v (x - y)) p volume).trans
        (congrArg (‖k y‖ₑ * ·) (eLpNorm_comp_sub_right (𝓕⁻ v) y)) using 1
      congr 1
    _ = _ := lintegral_mul_const'' _ hk.aestronglyMeasurable.eNorm

end TauCeti

namespace MeasureTheory.ComplexMeasure

/-- Convolution against a finite complex measure has its Fourier–Stieltjes symbol on the full
inverse Fourier core. The convolution integral exists at every spatial point. -/
theorem integral_fourierInv_eq (η : ComplexMeasure V) (hv : Integrable v) (x : V) :
    (∫ᵛ y, 𝓕⁻ v (x - y) ∂[(ContinuousLinearMap.lsmul ℝ ℂ).flip; η]) =
      𝓕⁻ (fun ξ ↦ η.fourier ξ • v ξ) x := by
  have hf : η.Integrable (fun y ↦ 𝓕⁻ v (x - y)) := by
    refine Integrable.of_bound
      (hv.continuous_fourierInv.comp (by fun_prop)).aestronglyMeasurable (∫ ξ, ‖v ξ‖) ?_
    exact Filter.Eventually.of_forall fun y ↦ by
      rw [Real.fourierInv_eq_fourier_neg]
      exact Real.norm_fourier_le_integral_norm v (-(x - y))
  rw [VectorMeasure.integral_eq_integral_scalarRNDeriv η η.variation
    Measure.AbsolutelyContinuous.rfl _ hf]
  simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply,
    ComplexMeasure.fourier_eq_integral] using
    TauCeti.integral_smul_fourierInv_eq (VectorMeasure.integrable_scalarRNDeriv η η.variation) hv x

/-- A finite complex measure defines a Fourier multiplier on every Bochner `Lᵖ`, with bound
its total variation, when tested on the full inverse Fourier core. -/
theorem eLpNorm_fourierInv_smul_le (η : ComplexMeasure V) (hv : Integrable v)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (𝓕⁻ (fun ξ ↦ η.fourier ξ • v ξ)) p volume ≤
      η.variation Set.univ * eLpNorm (𝓕⁻ v) p volume := by
  have hmass : (∫⁻ y, ‖η.scalarRNDeriv η.variation y‖ₑ ∂η.variation) =
      η.variation Set.univ := by
    calc
      _ = ∫⁻ _, (1 : ℝ≥0∞) ∂η.variation := by
        apply lintegral_congr_ae
        filter_upwards [VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one η] with _y hy
        rw [← ofReal_norm, hy]
        simp
      _ = _ := by simp
  simpa only [ComplexMeasure.fourier_eq_integral, hmass] using
    TauCeti.eLpNorm_fourierInv_integral_smul_le
      (VectorMeasure.integrable_scalarRNDeriv η η.variation) hv hp

end MeasureTheory.ComplexMeasure
