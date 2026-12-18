/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Integral.Bochner.Lp

/-!
# Averages of dilated convolution kernels

For an integrable scalar kernel `k` on a finite-dimensional real space, write
`k_r(y) = r⁻ᵈ k(r⁻¹ • y)`. For `1 ≤ p < ∞`, the convolutions `k_r ⋆ f` depend
continuously on the positive scale in Bochner `Lᵖ`. They are Bochner integrable against
every finite measure on positive scales, with norm bounded by the mass of that measure
times `‖k‖₁ ‖f‖ₚ`. Their classical pointwise representatives are also integrable in the
scale at almost every spatial point, and pointwise averaging represents the `Lᵖ` integral.

In particular this justifies averaging Haar correlations and their convolutions against
an arbitrary probability measure on the dilation interval `[1, 2)`. No absolute continuity
of the scale measure, support or regularity of the kernel, or UMD assumption on the fibre
is needed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1.
-/

public section

noncomputable section

open MeasureTheory Filter Module
open scoped ENNReal Convolution Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} [μ.IsAddHaarMeasure]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Moving the translations in an integrable weighted average continuously in scale gives
a continuous `Lᵖ` curve, including at scale zero. -/
theorem continuous_integral_smul_translateLp_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 F] (hp : p ≠ ∞) {k : E → 𝕜}
    (hk : Integrable k μ) (f : Lp F p μ) :
    Continuous (fun r : ℝ ↦ ∫ y, k y • μ.translateLp p (-(r • y)) f ∂μ) := by
  have hτ (r : ℝ) : Continuous (fun y : E ↦ μ.translateLp p (-(r • y)) f) :=
    (Measure.continuous_translateLp hp f).comp (by fun_prop)
  refine continuous_of_dominated (bound := fun y ↦ ‖k y‖ * ‖f‖)
    (fun r ↦ hk.aestronglyMeasurable.smul (hτ r).aestronglyMeasurable)
    (fun r ↦ ae_of_all _ fun y ↦ ?_) (hk.norm.mul_const ‖f‖)
    (ae_of_all _ fun y ↦ ?_)
  · simp only [norm_smul, LinearIsometryEquiv.norm_map, le_refl]
  · have hmove : Continuous (fun r : ℝ ↦ -(r • y)) := by fun_prop
    exact (continuous_const : Continuous (fun _ : ℝ ↦ k y)).smul
      ((Measure.continuous_translateLp hp f).comp hmove)

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

/-- Convolution with the mass-preserving dilates of an integrable real or complex kernel
is strongly continuous on positive scales, for finite `p`. -/
theorem continuousOn_addConvolutionL_comp_inv_smul (hp : p ≠ ∞) {k : E → 𝕜}
    (hk : Integrable k μ) (f : Lp F p μ) :
    ContinuousOn (fun r : ℝ ↦ Lp.addConvolutionL μ p
      ((hk.inv_pow_finrank_smul_comp_inv_smul r).toL1 _) f) (Set.Ioi 0) := by
  refine (continuous_integral_smul_translateLp_smul hp hk f).continuousOn.congr ?_
  intro r hr
  dsimp only
  rw [addConvolutionL_toL1_eq_integral_smul_translateLp hp]
  exact integral_comp_inv_smul_smul hr k (fun y ↦ μ.translateLp p (-y) f)

end TauCeti

namespace MeasureTheory.Integrable

variable {E F 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
  [IsScalarTower ℝ 𝕜 F] {μ : Measure E} [μ.IsAddHaarMeasure]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : E → 𝕜} {ν : Measure ℝ}

/-- A finite measure on positive scales integrates the dilated convolutions in `Lᵖ`, for
`1 ≤ p < ∞`. This includes arbitrary probabilities on `[1, 2)`. -/
theorem integrable_addConvolutionL_comp_inv_smul [IsFiniteMeasure ν] (hk : Integrable k μ)
    (hp : p ≠ ∞) (hν : ∀ᵐ r ∂ν, 0 < r) (f : Lp F p μ) :
    Integrable (fun r : ℝ ↦ Lp.addConvolutionL μ p
      ((hk.inv_pow_finrank_smul_comp_inv_smul r).toL1 _) f) ν := by
  have hc := TauCeti.continuousOn_addConvolutionL_comp_inv_smul hp hk f
  have hm := hc.aestronglyMeasurable (μ := ν) measurableSet_Ioi
  rw [Measure.restrict_eq_self_of_ae_mem hν] at hm
  refine Integrable.of_bound
    hm
    ((∫ y, ‖k y‖ ∂μ) * ‖f‖) (ae_of_all _ fun r ↦
      hk.norm_addConvolutionL_comp_inv_smul_apply_le r f)

omit [IsScalarTower ℝ 𝕜 F] in
/-- Joint measurability of classical convolutions with dilated kernels against a measure
on positive scales. Neither the kernel nor the `Lᵖ` representative needs pointwise
measurability: almost-everywhere strong measurability suffices. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.convolution_inv_pow_finrank_smul_comp_inv_smul
    (hk : AEStronglyMeasurable k μ)
    (hν : ∀ᵐ r ∂ν, 0 < r) {f : E → F} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun z : ℝ × E ↦
      ((fun y ↦ (z.1 ^ finrank ℝ E)⁻¹ • k (z.1⁻¹ • y)) ⋆[.lsmul 𝕜 𝕜, μ] f) z.2)
      (ν.prod μ) := by
  have hscale : QuasiMeasurePreserving (fun z : (ℝ × E) × E ↦ z.1.1⁻¹ • z.2)
      ((ν.prod μ).prod μ) μ := by
    refine QuasiMeasurePreserving.prod_of_right (by fun_prop) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hν] with z hz
    exact Measure.quasiMeasurePreserving_smul μ (inv_ne_zero hz.ne')
  have hsub : QuasiMeasurePreserving (fun z : (ℝ × E) × E ↦ z.1.2 - z.2)
      ((ν.prod μ).prod μ) μ :=
    QuasiMeasurePreserving.prod_of_right (by fun_prop)
      (ae_of_all _ fun z ↦ (Measure.measurePreserving_sub_left μ z.2).quasiMeasurePreserving)
  have hm : AEStronglyMeasurable (fun z : (ℝ × E) × E ↦
      ((z.1.1 ^ finrank ℝ E)⁻¹ • k (z.1.1⁻¹ • z.2)) • f (z.1.2 - z.2))
      ((ν.prod μ).prod μ) := by
    exact (((measurable_fst.fst.pow_const _).inv.aestronglyMeasurable.smul
      (hk.comp_quasiMeasurePreserving hscale)).smul
        (hf.comp_quasiMeasurePreserving hsub))
  simpa only [convolution_def, ContinuousLinearMap.lsmul_apply] using hm.integral_prod_right'

variable [IsFiniteMeasure ν]

/-- For almost every spatial point, the classical dilated convolution is integrable in
scale against any finite measure on positive scales. -/
theorem ae_integrable_convolution_inv_pow_finrank_smul_comp_inv_smul (hk : Integrable k μ)
    (hp : p ≠ ∞)
    (hν : ∀ᵐ r ∂ν, 0 < r) {f : E → F} (hf : MemLp f p μ) :
    ∀ᵐ x ∂μ, Integrable (fun r : ℝ ↦
      ((fun y ↦ (r ^ finrank ℝ E)⁻¹ • k (r⁻¹ • y)) ⋆[.lsmul 𝕜 𝕜, μ] f) x) ν := by
  apply (hk.integrable_addConvolutionL_comp_inv_smul hp hν (hf.toLp f)).ae_integrable_of_ae_eq_Lp
    (X := fun r x ↦
      ((fun y ↦ (r ^ finrank ℝ E)⁻¹ • k (r⁻¹ • y)) ⋆[.lsmul 𝕜 𝕜, μ] f) x)
    (hk.aestronglyMeasurable.convolution_inv_pow_finrank_smul_comp_inv_smul
      hν hf.aestronglyMeasurable)
  exact ae_of_all _ fun r ↦ Lp.coeFn_addConvolutionL_toL1_toLp
    (hk.inv_pow_finrank_smul_comp_inv_smul r) hf

variable [CompleteSpace F]

/-- Averaging the classical dilated convolutions pointwise represents their Bochner
`Lᵖ` integral, for any finite measure on positive scales. -/
theorem coeFn_integral_addConvolutionL_comp_inv_smul (hk : Integrable k μ) (hp : p ≠ ∞)
    (hν : ∀ᵐ r ∂ν, 0 < r) {f : E → F} (hf : MemLp f p μ) :
    ⇑(∫ r : ℝ, Lp.addConvolutionL μ p
      ((hk.inv_pow_finrank_smul_comp_inv_smul r).toL1 _) (hf.toLp f) ∂ν) =ᵐ[μ]
      fun x ↦ ∫ r : ℝ,
        ((fun y ↦ (r ^ finrank ℝ E)⁻¹ • k (r⁻¹ • y)) ⋆[.lsmul 𝕜 𝕜, μ] f) x ∂ν := by
  apply (hk.integrable_addConvolutionL_comp_inv_smul hp hν (hf.toLp f)).coeFn_integral_Lp
    (X := fun r x ↦
      ((fun y ↦ (r ^ finrank ℝ E)⁻¹ • k (r⁻¹ • y)) ⋆[.lsmul 𝕜 𝕜, μ] f) x)
    (hk.aestronglyMeasurable.convolution_inv_pow_finrank_smul_comp_inv_smul
      hν hf.aestronglyMeasurable)
  exact ae_of_all _ fun r ↦ Lp.coeFn_addConvolutionL_toL1_toLp
    (hk.inv_pow_finrank_smul_comp_inv_smul r) hf

/-- Averaging dilated convolutions preserves `Lᵖ`. Its bound is the mass of the finite
scale measure times the `L¹` norm of the kernel and the `Lᵖ` norm of the input. In particular
averaging against any probability on `[1, 2)` costs no additional factor. -/
theorem memLp_and_eLpNorm_integral_convolution_inv_pow_finrank_smul_comp_inv_smul_le
    (hk : Integrable k μ) (hp : p ≠ ∞) (hν : ∀ᵐ r ∂ν, 0 < r) {f : E → F} (hf : MemLp f p μ) :
    MemLp (fun x ↦ ∫ r : ℝ,
      ((fun y ↦ (r ^ finrank ℝ E)⁻¹ • k (r⁻¹ • y)) ⋆[.lsmul 𝕜 𝕜, μ] f) x ∂ν) p μ ∧
    eLpNorm (fun x ↦ ∫ r : ℝ,
      ((fun y ↦ (r ^ finrank ℝ E)⁻¹ • k (r⁻¹ • y)) ⋆[.lsmul 𝕜 𝕜, μ] f) x ∂ν) p μ ≤
      ν Set.univ * eLpNorm k 1 μ * eLpNorm f p μ := by
  have heq := hk.coeFn_integral_addConvolutionL_comp_inv_smul hp hν hf
  refine ⟨(memLp_congr_ae heq).mp (Lp.memLp _), ?_⟩
  rw [← eLpNorm_congr_ae heq, ← Lp.eNorm_def]
  have hb (r : ℝ) :
      ‖Lp.addConvolutionL μ p ((hk.inv_pow_finrank_smul_comp_inv_smul r).toL1 _)
        (hf.toLp f)‖ₑ ≤ eLpNorm k 1 μ * eLpNorm f p μ := by
    simpa only [ENNReal.ofReal_mul (integral_nonneg fun _ ↦ norm_nonneg _),
      ofReal_integral_norm_eq_lintegral_eNorm hk,
      ← eLpNorm_one_eq_lintegral_eNorm hk.aestronglyMeasurable,
      ofReal_norm, Lp.eNorm_toLp] using
        ENNReal.ofReal_le_ofReal (hk.norm_addConvolutionL_comp_inv_smul_apply_le r (hf.toLp f))
  refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono hb).trans_eq ?_)
  simp [mul_comm, mul_assoc]

end MeasureTheory.Integrable
