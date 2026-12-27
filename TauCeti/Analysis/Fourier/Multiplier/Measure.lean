/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TauCeti.Analysis.Fourier.ComplexMeasure.Basic
public import TauCeti.Analysis.Fourier.Continuous
public import TauCeti.Analysis.Fourier.Multiplier.ScalarL1
import TauCeti.Analysis.Fourier.Multiplier.Duality
import TauCeti.Analysis.Distribution.SchwartzSpace.Lp
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.ZeroAtInfty
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
public import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Fourier–Stieltjes multipliers

Convolution with an integrable complex density against a positive measure acts on the inverse
Fourier image of integrable frequency data by its Fourier–Stieltjes symbol. For `1 ≤ p ≤ ∞`,
the `Lᵖ` seminorm of the inverse transform of the symbol times the datum is bounded by the
integral of the absolute value of the density times the `Lᵖ` seminorm of the inverse transform
of the datum. Taking the polar density of a finite complex measure gives its total variation
as the bound. At exponent one this bound is sharp on every nonzero complex Banach
fibre: the multiplier norm is exactly total variation. The lower bound tests the adjoint on
Schwartz functions and uses their uniform density in C₀ and the Riesz representation norm.

For a finite positive measure `μ`, averaging the translates `𝓕⁻ v (x + y)` over `y` multiplies the
frequency datum by the characteristic function of `μ` at `2πξ`
(`MeasureTheory.Integrable.integral_fourierInv_add_eq`). For the law `μ` of a random variable `Y`
this is the formula for `x ↦ E f (x + Y)` in terms of `v`, for `f = 𝓕⁻ v` with `v` integrable.

The Fourier character is `exp(-2πi⟪y, ξ⟫)`. No spatial integrability assumption is needed on the
inverse Fourier input. The convolution identity uses Mathlib’s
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

omit [CompleteSpace F] in
/-- **Averaging over translates.** For a finite measure `μ`, the average over `y` of the translates
`𝓕⁻ v (x + y)` of the inverse transform of integrable frequency data is the inverse transform of
`ξ ↦ charFun μ (2πξ) • v ξ`. If the space of values is not complete, all these integrals are `0` by
convention. -/
theorem _root_.MeasureTheory.Integrable.integral_fourierInv_add_eq (hv : Integrable v)
    (μ : Measure V) [IsFiniteMeasure μ] (x : V) :
    ∫ y, 𝓕⁻ v (x + y) ∂μ = 𝓕⁻ (fun ξ ↦ charFun μ ((2 * Real.pi) • ξ) • v ξ) x := by
  by_cases hF : CompleteSpace F
  swap
  · simp [Real.fourierInv_eq, integral_of_not_completeSpace hF]
  -- Reflecting the frequency reflects the inverse transform and turns `x + y` into `-x - y`.
  have hneg (w : V → F) (z : V) : 𝓕⁻ w z = 𝓕⁻ (fun ξ ↦ w (-ξ)) (-z) := by
    rw [Real.fourierInv_eq_fourier_neg (fun ξ ↦ w (-ξ)), neg_neg,
      Real.fourierInv_eq_fourier_comp_neg]
  have hsymbol (ξ : V) : ∫ y, 𝐞 (-⟪y, ξ⟫) • (1 : ℂ) ∂μ = charFun μ ((2 * Real.pi) • -ξ) := by
    simp only [charFun_apply, Circle.smul_def, smul_eq_mul, mul_one, Real.fourierChar_apply,
      inner_smul_right, inner_neg_right]
  have h := integral_smul_fourierInv_eq (integrable_const (μ := μ) (1 : ℂ)) hv.comp_neg (-x)
  simp only [hsymbol, one_smul] at h
  simp only [hneg v, hneg (fun ξ ↦ charFun μ ((2 * Real.pi) • ξ) • v ξ), neg_add', h]

/-- For integrable frequency data and `1 ≤ p ≤ ∞`, the `Lᵖ` seminorm of the inverse
transform of the density's Fourier–Stieltjes symbol times the datum is bounded by
`∫⁻ y, ‖k y‖ₑ ∂μ` times the `Lᵖ` seminorm of the inverse transform of the datum. -/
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
  refine (eLpNorm_integral_le_lintegral_eLpNorm (by simp [Measure.support_eq_univ]) hF
    (fun y ↦ continuous_const.smul
      (hv.continuous_fourierInv.comp (continuous_sub_right y))) hp).trans (le_of_eq ?_)
  calc
    _ = ∫⁻ y, ‖k y‖ₑ * eLpNorm (𝓕⁻ v) p volume ∂μ := by
      apply lintegral_congr
      intro y
      simp only [Pi.smul_apply', Function.comp_apply]
      rw [← Pi.smul_def, eLpNorm_const_smul, eLpNorm_comp_sub_right]
    _ = _ := lintegral_mul_const'' _ hk.aestronglyMeasurable.eNorm

end TauCeti

namespace MeasureTheory.ComplexMeasure

omit [CompleteSpace F] in
/-- The translate of the inverse Fourier transform of integrable frequency data is
integrable against every finite complex measure. -/
theorem integrable_fourierInv_comp_sub (η : ComplexMeasure V) (hv : Integrable v) (x : V) :
    η.Integrable (fun y ↦ 𝓕⁻ v (x - y)) := by
  refine Integrable.of_bound
    (hv.continuous_fourierInv.comp (by fun_prop)).aestronglyMeasurable (∫ ξ, ‖v ξ‖) ?_
  exact Filter.Eventually.of_forall fun y ↦ by
    rw [Real.fourierInv_eq_fourier_neg]
    exact Real.norm_fourier_le_integral_norm v (-(x - y))

/-- Convolution against a finite complex measure is multiplication by its Fourier–Stieltjes
symbol on inverse Fourier transforms of integrable frequency data. -/
theorem integral_fourierInv_eq (η : ComplexMeasure V) (hv : Integrable v) (x : V) :
    (∫ᵛ y, 𝓕⁻ v (x - y) ∂[(ContinuousLinearMap.lsmul ℝ ℂ).flip; η]) =
      𝓕⁻ (fun ξ ↦ η.fourier ξ • v ξ) x := by
  rw [VectorMeasure.integral_eq_integral_scalarRNDeriv η η.variation
    Measure.AbsolutelyContinuous.rfl _ (η.integrable_fourierInv_comp_sub hv x)]
  simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply,
    ComplexMeasure.fourier_eq_integral] using
    TauCeti.integral_smul_fourierInv_eq (VectorMeasure.integrable_scalarRNDeriv η η.variation) hv x

/-- For integrable frequency data and `1 ≤ p ≤ ∞`, multiplication by a finite complex
measure's Fourier–Stieltjes transform bounds the inverse transform's `Lᵖ` seminorm by total
variation times the input inverse transform's `Lᵖ` seminorm. -/
theorem eLpNorm_fourierInv_smul_le (η : ComplexMeasure V) (hv : Integrable v)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (𝓕⁻ (fun ξ ↦ η.fourier ξ • v ξ)) p volume ≤
      η.variation Set.univ * eLpNorm (𝓕⁻ v) p volume := by
  simpa only [ComplexMeasure.fourier_eq_integral,
    VectorMeasure.lintegral_enorm_scalarRNDeriv η η.variation
      Measure.AbsolutelyContinuous.rfl] using
    TauCeti.eLpNorm_fourierInv_integral_smul_le
      (VectorMeasure.integrable_scalarRNDeriv η η.variation) hv hp

end MeasureTheory.ComplexMeasure

noncomputable section

open ContinuousLinearMap Filter
open scoped NNReal SchwartzMap ZeroAtInfty Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private theorem norm_integral_schwartz_le (μ : ComplexMeasure V) {C : ℝ≥0}
    (h : FourierMultiplierBound 1 (fun ξ ↦ μ.fourier ξ • ContinuousLinearMap.id ℂ ℂ) C)
    (f : 𝓢(V, ℂ)) :
    ‖∫ᵛ y, f y ∂[mul ℝ ℂ; μ]‖ ≤ C * ‖f.toZeroAtInfty‖ := by
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.neg ℝ : V ≃L[ℝ] V) f
  have hg (x : V) : g x = f (-x) := by simp [g]
  have hgi : Integrable (𝓕 (g : V → ℂ)) := by
    simpa only [SchwartzMap.fourier_coe] using (𝓕 g).integrable
  have hi : Integrable (fun ξ ↦ μ.fourier ξ * 𝓕 (g : V → ℂ) ξ) := by
    simpa only [smul_eq_mul] using μ.integrable_fourier_smul hgi
  let u := 𝓕⁻ (fun ξ ↦ μ.fourier ξ * 𝓕 (g : V → ℂ) ξ)
  have hu : Continuous u := hi.continuous_fourierInv
  have hb := eLpNorm_fourierInv_comp_neg_mul_fourier_le
    (q := ∞) ENNReal.one_ne_top h.comp_neg g
  simp only [neg_neg] at hb
  have hs : eLpNorm (g : V → ℂ) ∞ volume ≤ ENNReal.ofReal ‖f.toZeroAtInfty‖ := by
    rw [eLpNorm_exponent_top g.continuous.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_bound
    exact .of_forall fun x ↦ by simpa only [hg, SchwartzMap.toZeroAtInfty_apply]
      using f.toZeroAtInfty.norm_coe_le_norm (-x)
  have hzero : ‖u 0‖ₑ ≤ C * ENNReal.ofReal ‖f.toZeroAtInfty‖ :=
    (hu.continuousAt.eNorm_le_eLpNorm_top (μ := volume)).trans (hb.trans (by gcongr))
  have heq : u 0 = ∫ᵛ y, f y ∂[mul ℝ ℂ; μ] := by
    have hinv : 𝓕⁻ (𝓕 (g : V → ℂ)) = (g : V → ℂ) := by
      rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
        FourierTransform.fourierInv_fourier_eq]
    have hmul : (lsmul ℝ ℂ).flip = mul ℝ ℂ := by
      ext a b
      simp [mul_comm]
    have heq := μ.integral_fourierInv_eq hgi 0
    rw [hmul, hinv] at heq
    simpa only [u, smul_eq_mul, zero_sub, hg, neg_neg] using heq.symm
  rw [heq, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg] at hzero
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hzero

end TauCeti

namespace MeasureTheory.ComplexMeasure

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Every scalar L¹ multiplier bound for a Fourier–Stieltjes transform bounds the total
variation of its measure. -/
theorem variation_le_of_fourierMultiplierBound_one (μ : ComplexMeasure V) {C : ℝ≥0}
    (h : TauCeti.FourierMultiplierBound 1 (fun ξ ↦ μ.fourier ξ • ContinuousLinearMap.id ℂ ℂ) C) :
    μ.variation Set.univ ≤ C := by
  have hnorm : ‖μ.integralZeroAtInfty‖ ≤ C := by
    apply μ.integralZeroAtInfty.opNorm_le_bound C.coe_nonneg
    intro f
    refine (SchwartzMap.denseRange_toZeroAtInftyCLM ℂ V ℂ).induction_on f
      (isClosed_le (μ.integralZeroAtInfty.continuous.norm)
        (continuous_const.mul continuous_norm)) ?_
    intro g
    have heq : SchwartzMap.toZeroAtInftyCLM ℂ V ℂ g = g.toZeroAtInfty := by
      ext x
      simp only [SchwartzMap.toZeroAtInftyCLM_apply, SchwartzMap.toZeroAtInfty_apply]
    rw [heq, VectorMeasure.integralZeroAtInfty_apply]
    exact TauCeti.norm_integral_schwartz_le μ h g
  rw [VectorMeasure.norm_integralZeroAtInfty] at hnorm
  simpa only [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ.variation Set.univ),
    ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hnorm

/-- The Fourier–Stieltjes symbol of a finite complex measure has multiplier bound its
mass of total variation, for every complex Banach fibre and every `1 ≤ p ≤ ∞`. -/
theorem fourierMultiplierBound_fourier (μ : ComplexMeasure V) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    TauCeti.FourierMultiplierBound p (fun ξ ↦ μ.fourier ξ • ContinuousLinearMap.id ℂ X)
      (μ.variation Set.univ).toNNReal := by
  have hm : TauCeti.IsFourierSymbol volume (fun ξ ↦ μ.fourier ξ • ContinuousLinearMap.id ℂ ℂ) := by
    refine TauCeti.isFourierSymbol_iff.mpr
      ⟨⟨μ.variation.real Set.univ, ?_⟩, fun x ↦ ?_⟩
    · exact .of_forall fun ξ ↦ by simpa [norm_smul] using μ.norm_fourier_le ξ
    · simpa only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply] using
        μ.continuous_fourier.aestronglyMeasurable.smul_const x
  refine TauCeti.FourierMultiplierBound.of_eLpNorm_le (zero_lt_one.trans_le hp).ne'
    hm.smul_id fun a ha _ ↦ ?_
  have hb := μ.eLpNorm_fourierInv_smul_le ha hp
  rw [← ENNReal.coe_toNNReal (measure_ne_top μ.variation Set.univ)] at hb
  simpa only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply] using hb

/-- The L¹ Fourier multiplier norm of a finite complex measure's Fourier–Stieltjes
transform is exactly its total variation, on every nonzero complex Banach fibre. -/
theorem fourierMultiplierNorm_fourier_one [Nontrivial X] (μ : ComplexMeasure V) :
    TauCeti.fourierMultiplierNorm 1 (fun ξ ↦ μ.fourier ξ • ContinuousLinearMap.id ℂ X) =
      μ.variation Set.univ := by
  apply le_antisymm
  · simpa only [ENNReal.coe_toNNReal (measure_ne_top μ.variation Set.univ)] using
      (μ.fourierMultiplierBound_fourier (X := X) le_rfl).norm_le
  · rw [TauCeti.fourierMultiplierNorm_one_scalar]
    exact TauCeti.le_fourierMultiplierNorm_iff.mpr fun C h ↦
      μ.variation_le_of_fourierMultiplierBound_one h

end MeasureTheory.ComplexMeasure
