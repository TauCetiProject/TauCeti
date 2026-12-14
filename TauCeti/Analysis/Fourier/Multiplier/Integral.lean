/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Basic
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Integrating Fourier multiplier symbols

An operator-norm strongly measurable family of symbols, dominated uniformly in frequency by
an integrable function of the parameter, can be integrated. For `1 ≤ p ≤ ∞`, the resulting
full-core multiplier bound is the integral of the individual bounds. This permits averaging
directional multipliers, as in the method of rotations for Riesz transforms, without a loss
in the constant. The parameter measure need only be s-finite.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.5 (averages of directional Hilbert transforms).
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace

namespace TauCeti

variable {α V X Y : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
  [MeasurableSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {m : α → V → X →L[ℂ] Y} {B : α → ℝ}

/-- Integrating a jointly operator-norm strongly measurable symbol family with an integrable
uniform frequency bound gives a Fourier symbol. -/
theorem isFourierSymbol_integral {ν : Measure V}
    (hm : StronglyMeasurable (Function.uncurry m)) (hB : Integrable B μ)
    (hb : ∀ t ξ, ‖m t ξ‖ ≤ B t) :
    IsFourierSymbol ν (fun ξ ↦ ∫ t, m t ξ ∂μ) := by
  refine isFourierSymbol_iff.mpr ⟨⟨∫ t, B t ∂μ, .of_forall fun ξ ↦ ?_⟩, fun x ↦ ?_⟩
  · exact norm_integral_le_of_norm_le hB (.of_forall fun t ↦ hb t ξ)
  · exact (ContinuousLinearMap.apply ℂ Y x).continuous.comp_aestronglyMeasurable
      hm.integral_prod_left.aestronglyMeasurable

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [BorelSpace V]

/-- Inverse Fourier transformation commutes with integration of a dominated family of
operator-valued symbols applied to integrable frequency data. -/
theorem fourierInv_integral_symbol_apply
    (hm : StronglyMeasurable (Function.uncurry m)) (hB : Integrable B μ)
    (hb : ∀ t ξ, ‖m t ξ‖ ≤ B t) {g : V → X} (hg : Integrable g) (x : V) :
    𝓕⁻ (fun ξ ↦ (∫ t, m t ξ ∂μ) (g ξ)) x =
      ∫ t, 𝓕⁻ (fun ξ ↦ m t ξ (g ξ)) x ∂μ := by
  have hmi (ξ : V) : Integrable (fun t ↦ m t ξ) μ :=
    hB.mono' (hm.comp_measurable
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (.of_forall fun t ↦ hb t ξ)
  simp only [Real.fourierInv_eq, Circle.smul_def]
  simp_rw [ContinuousLinearMap.integral_apply (hmi _)]
  simp_rw [← integral_smul]
  apply integral_integral_swap
  have hi : Integrable (fun z : α × V ↦ m z.1 z.2 (g z.2)) (μ.prod volume) := by
    refine (hB.mul_prod hg.norm).mono'
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hm.aestronglyMeasurable.prodMk hg.aestronglyMeasurable.comp_snd)) ?_
    exact .of_forall fun z ↦ (m z.1 z.2).le_of_opNorm_le (hb z.1 z.2) _
  simpa only [Circle.smul_def, Function.comp_def, Function.uncurry_def,
    Prod.fst_swap, Prod.snd_swap] using
    (hi.fourierChar_smul (φ := fun z : α × V ↦ ⟪z.2, x⟫)
      (by fun_prop)).swap

variable [CompleteSpace X] [CompleteSpace Y]

/-- An integrable average of full-core multiplier bounds is a multiplier bound for the
integrated symbol. The majorant `B` controls the symbols uniformly in frequency; the sharper
constants `C` control their multiplier estimates. The conclusion includes `p = ∞`. -/
theorem FourierMultiplierBound.integral {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hm : StronglyMeasurable (Function.uncurry m)) (hB : Integrable B μ)
    (hb : ∀ t ξ, ‖m t ξ‖ ≤ B t) {C : α → ℝ≥0} {D : ℝ≥0}
    (hC : ∀ᵐ t ∂μ, FourierMultiplierBound p (m t) (C t))
    (hD : ∫⁻ t, (C t : ℝ≥0∞) ∂μ ≤ D) :
    FourierMultiplierBound p (fun ξ ↦ ∫ t, m t ξ ∂μ) D := by
  apply FourierMultiplierBound.of_eLpNorm_le (zero_lt_one.trans_le hp).ne'
    (isFourierSymbol_integral hm hB hb)
  intro g hg hgp
  have hmeas : AEStronglyMeasurable
      (fun z : V × α ↦ 𝓕⁻ (fun ξ ↦ m z.2 ξ (g ξ)) z.1) (volume.prod μ) := by
    simp only [Real.fourierInv_eq]
    apply AEStronglyMeasurable.integral_prod_right'
      (f := fun z : (V × α) × V ↦ 𝐞 ⟪z.2, z.1.1⟫ • m z.1.2 z.2 (g z.2))
    have hm' : StronglyMeasurable (fun z : (V × α) × V ↦ m z.1.2 z.2) :=
      hm.comp_measurable (measurable_fst.snd.prodMk measurable_snd)
    have hg' : AEStronglyMeasurable (fun z : (V × α) × V ↦ g z.2)
        ((volume.prod μ).prod volume) := hg.aestronglyMeasurable.comp_snd
    have hchar : Continuous (fun z : V × V ↦ (𝐞 ⟪z.1, z.2⟫ : ℂ)) := by fun_prop
    have he : StronglyMeasurable (fun z : (V × α) × V ↦ (𝐞 ⟪z.2, z.1.1⟫ : ℂ)) :=
      (hchar.measurable.comp (measurable_snd.prodMk measurable_fst.fst)).stronglyMeasurable
    simp only [Circle.smul_def]
    exact he.aestronglyMeasurable.smul
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hm'.aestronglyMeasurable.prodMk hg'))
  have hc (t : α) : Continuous (𝓕⁻ fun ξ ↦ m t ξ (g ξ)) := by
    have hmt : IsFourierSymbol volume (m t) := isFourierSymbol_iff.mpr
      ⟨⟨B t, .of_forall fun ξ ↦ hb t ξ⟩, fun x ↦
        (ContinuousLinearMap.apply ℂ Y x).continuous.comp_aestronglyMeasurable
          (hm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable⟩
    exact (hmt.integrable_apply hg).continuous_fourierInv
  have heq : 𝓕⁻ (fun ξ ↦ (∫ t, m t ξ ∂μ) (g ξ)) =
      fun x ↦ ∫ t, 𝓕⁻ (fun ξ ↦ m t ξ (g ξ)) x ∂μ :=
    funext (fourierInv_integral_symbol_apply hm hB hb hg)
  rw [heq]
  refine (eLpNorm_integral_le_lintegral_eLpNorm hmeas hc hp).trans ?_
  calc
    _ ≤ ∫⁻ t, (C t : ℝ≥0∞) * eLpNorm (𝓕⁻ g) p volume ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hC] with t ht
      exact (ht.memLp_and_eLpNorm_le hg hgp).2
    _ = (∫⁻ t, (C t : ℝ≥0∞) ∂μ) * eLpNorm (𝓕⁻ g) p volume :=
      lintegral_mul_const' _ _ hgp.eLpNorm_lt_top.ne
    _ ≤ _ := by gcongr

end TauCeti
