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

/-- Each slice of a jointly operator-norm strongly measurable family with a uniform
frequency bound is a Fourier symbol. -/
theorem isFourierSymbol_of_uncurry {ν : Measure V} {t : α} {b : ℝ}
    (hm : StronglyMeasurable (Function.uncurry m)) (hb : ∀ ξ, ‖m t ξ‖ ≤ b) :
    IsFourierSymbol ν (m t) := by
  refine isFourierSymbol_iff.mpr ⟨⟨b, .of_forall hb⟩, fun x ↦ ?_⟩
  exact (ContinuousLinearMap.apply ℂ Y x).continuous.comp_aestronglyMeasurable
    hm.of_uncurry_left.aestronglyMeasurable

omit [SFinite μ] in
/-- Applying a jointly operator-norm strongly measurable symbol family to a.e. strongly
measurable frequency data gives a jointly a.e. strongly measurable function. -/
theorem aestronglyMeasurable_uncurry_symbol_apply {ν : Measure V}
    (hm : StronglyMeasurable (Function.uncurry m)) {g : V → X}
    (hg : AEStronglyMeasurable g ν) :
    AEStronglyMeasurable (fun z : α × V ↦ m z.1 z.2 (g z.2)) (μ.prod ν) :=
  (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
    (hm.aestronglyMeasurable.prodMk hg.comp_snd)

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

omit [SFinite μ] in
/-- The inverse Fourier transforms of a jointly operator-norm strongly measurable symbol
family applied to a.e. strongly measurable data are jointly a.e. strongly measurable in
the spatial variable and the parameter. -/
theorem aestronglyMeasurable_uncurry_fourierInv_symbol_apply
    (hm : StronglyMeasurable (Function.uncurry m)) {g : V → X}
    (hg : AEStronglyMeasurable g) :
    AEStronglyMeasurable
      (fun z : V × α ↦ 𝓕⁻ (fun ξ ↦ m z.2 ξ (g ξ)) z.1) (volume.prod μ) := by
  simp only [Real.fourierInv_eq]
  apply AEStronglyMeasurable.integral_prod_right'
    (f := fun z : (V × α) × V ↦ 𝐞 ⟪z.2, z.1.1⟫ • m z.1.2 z.2 (g z.2))
  have hm' : StronglyMeasurable (fun z : (V × α) × V ↦ m z.1.2 z.2) :=
    hm.comp_measurable (measurable_fst.snd.prodMk measurable_snd)
  have hchar : Continuous (fun z : V × V ↦ (𝐞 ⟪z.1, z.2⟫ : ℂ)) := by fun_prop
  have he : StronglyMeasurable (fun z : (V × α) × V ↦ (𝐞 ⟪z.2, z.1.1⟫ : ℂ)) :=
    (hchar.measurable.comp (measurable_snd.prodMk measurable_fst.fst)).stronglyMeasurable
  simp only [Circle.smul_def]
  exact he.aestronglyMeasurable.smul
    (aestronglyMeasurable_uncurry_symbol_apply (μ := volume.prod μ)
      (m := fun z ξ ↦ m z.2 ξ) hm' hg)

/-- Inverse Fourier transformation commutes with integration of a dominated family of
operator-valued symbols applied to integrable frequency data. -/
theorem fourierInv_integral_symbol_apply
    (hm : StronglyMeasurable (Function.uncurry m)) (hB : Integrable B μ)
    (hb : ∀ t ξ, ‖m t ξ‖ ≤ B t) {g : V → X} (hg : Integrable g) (x : V) :
    𝓕⁻ (fun ξ ↦ (∫ t, m t ξ ∂μ) (g ξ)) x =
      ∫ t, 𝓕⁻ (fun ξ ↦ m t ξ (g ξ)) x ∂μ := by
  have hmi (ξ : V) : Integrable (fun t ↦ m t ξ) μ :=
    hB.mono' hm.of_uncurry_right.aestronglyMeasurable (.of_forall fun t ↦ hb t ξ)
  have hi : Integrable (fun z : α × V ↦ m z.1 z.2 (g z.2)) (μ.prod volume) := by
    refine (hB.mul_prod hg.norm).mono'
      (aestronglyMeasurable_uncurry_symbol_apply hm hg.aestronglyMeasurable) ?_
    exact .of_forall fun z ↦ (m z.1 z.2).le_of_opNorm_le (hb z.1 z.2) _
  have hswap : Integrable
      (fun z : V × α ↦ (𝐞 ⟪z.1, x⟫ : ℂ) • m z.2 z.1 (g z.1)) (volume.prod μ) := by
    simpa only [Circle.smul_def, Function.comp_def, Prod.fst_swap, Prod.snd_swap] using
      (hi.fourierChar_smul (φ := fun z : α × V ↦ ⟪z.2, x⟫) (by fun_prop)).swap
  simp only [Real.fourierInv_eq, Circle.smul_def]
  simp_rw [ContinuousLinearMap.integral_apply (hmi _)]
  simp_rw [← integral_smul]
  exact integral_integral_swap hswap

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
  have hmeas := aestronglyMeasurable_uncurry_fourierInv_symbol_apply
    (μ := μ) hm hg.aestronglyMeasurable
  have hc (t : α) : Continuous (𝓕⁻ fun ξ ↦ m t ξ (g ξ)) := by
    have hmt : IsFourierSymbol volume (m t) := isFourierSymbol_of_uncurry hm (hb t)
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
