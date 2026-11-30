/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.PaleyWiener.Space
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Basic
import TauCeti.Analysis.Fourier.PaleyWiener.Converse
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Measures determined by Paley–Wiener norms

Paley–Wiener norms determine a Poisson-finite measure. A Paley–Wiener kernel
evaluated at a nonreal point gives a positive density, and exponential
modulations identify the characteristic function of the resulting finite measure.
-/

public section

open Complex MeasureTheory Set
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace TauCeti

private noncomputable def spectralTestKernel : ℂ → ℂ := paleyWienerKernel 1 I

private theorem spectralTestKernel_formula (x : ℝ) :
    spectralTestKernel x = sin ((x : ℂ) + I) / (Real.pi * ((x : ℂ) + I)) := by
  have h : (x : ℂ) ≠ conj I := by
    intro he
    have he' := congrArg Complex.im he
    simp at he'
  simpa [spectralTestKernel] using paleyWienerKernel_eq 1 h

private theorem spectralTestKernel_ne_zero (x : ℝ) : spectralTestKernel x ≠ 0 := by
  rw [spectralTestKernel_formula]
  apply div_ne_zero
  · intro hs
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hs
    have him := congrArg Complex.im hk
    simp at him
  · apply mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    intro he
    have him := congrArg Complex.im he
    simp at him

private theorem norm_sq_spectralTestKernel_le (x : ℝ) :
    ‖spectralTestKernel x‖ ^ 2 ≤ (Real.exp 1 / Real.pi) ^ 2 / (1 + x ^ 2) := by
  have hd : ‖(x : ℂ) + I‖ ^ 2 = 1 + x ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [spectralTestKernel_formula, norm_div, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, div_pow, mul_pow, hd]
  have h := Complex.norm_sin_le_exp_abs_im ((x : ℂ) + I)
  simp only [add_im, ofReal_im, I_im, zero_add, abs_one] at h
  rw [div_pow, div_div]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) (by positivity)

private theorem differentiable_spectralTestKernel : Differentiable ℂ spectralTestKernel := by
  rw [spectralTestKernel, funext (paleyWienerKernel_def 1 I)]
  exact differentiable_paleyWienerFunction 1 _

private theorem memLp_spectralTestKernel {μ : Measure ℝ} (hμ : IsPoissonFinite μ) :
    MemLp (fun x : ℝ ↦ spectralTestKernel x) 2 μ := by
  have hc : Continuous (fun x : ℝ ↦ spectralTestKernel x) :=
    differentiable_spectralTestKernel.continuous.comp continuous_ofReal
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  have h := ((isPoissonFinite_iff μ).mp hμ).const_mul ((Real.exp 1 / Real.pi) ^ 2)
  refine h.mono' (hc.norm.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simpa only [div_eq_mul_inv] using norm_sq_spectralTestKernel_le x

private noncomputable def spectralModulation (a : ℝ) (z : ℂ) : ℂ :=
  cexp ((a : ℂ) * z * I) * spectralTestKernel z

private theorem norm_spectralModulation (a x : ℝ) :
    ‖spectralModulation a x‖ = ‖spectralTestKernel x‖ := by
  simp [spectralModulation, norm_exp, mul_re]

private theorem memLp_spectralModulation {μ : Measure ℝ} (hμ : IsPoissonFinite μ) (a : ℝ) :
    MemLp (fun x : ℝ ↦ spectralModulation a x) 2 μ := by
  refine (memLp_spectralTestKernel hμ).mono (Continuous.aestronglyMeasurable ?_) ?_
  · exact (by fun_prop : Continuous (fun x : ℝ ↦ cexp ((a : ℂ) * x * I))).mul
      (differentiable_spectralTestKernel.continuous.comp continuous_ofReal)
  · exact .of_forall fun x ↦ (norm_spectralModulation a x).le

private theorem spectralTestKernel_mem :
    spectralTestKernel ∈ paleyWienerSpace 1 zero_le_one :=
  (mem_paleyWienerSpace_iff zero_le_one).2
    ⟨_, memLp_paleyWienerKernel_density 1 I, (funext (paleyWienerKernel_def 1 I)).symm⟩

private theorem spectralModulation_mem (a : ℝ) (t : ℝ) (ht : 1 + |a| ≤ t) :
    spectralModulation a ∈ paleyWienerSpace t (by linarith [abs_nonneg a]) := by
  have ht₀ : 0 ≤ t := by linarith [abs_nonneg a]
  have hd : Differentiable ℂ (spectralModulation a) := by
    unfold spectralModulation
    exact (by fun_prop : Differentiable ℂ (fun z : ℂ ↦ cexp ((a : ℂ) * z * I))).mul
      differentiable_spectralTestKernel
  obtain ⟨φ, _, hK⟩ := (mem_paleyWienerSpace_iff zero_le_one).mp spectralTestKernel_mem
  refine (mem_paleyWienerSpace_iff ht₀).2 <|
    exists_paleyWienerFunction_of_exp_type ht₀ hd
      (memLp_spectralModulation isPoissonFinite_volume a) ?_
  intro ε hε
  refine ⟨∫ u in (-1 : ℝ)..1, ‖φ u‖, fun z ↦ ?_⟩
  rw [spectralModulation, norm_mul, ← hK, norm_exp]
  have hE : ((a : ℂ) * z * I).re ≤ |a| * |z.im| := by
    calc
      _ = -(a * z.im) := by simp [mul_re, mul_im]
      _ ≤ |a * z.im| := neg_le_abs _
      _ = _ := abs_mul _ _
  have hB := norm_paleyWienerFunction_le (t := 1) zero_le_one φ z
  calc
    _ ≤ Real.exp (|a| * |z.im|) * ((∫ u in (-1 : ℝ)..1, ‖φ u‖) * Real.exp (1 * |z.im|)) :=
      mul_le_mul (Real.exp_le_exp.mpr hE) hB (norm_nonneg _) (Real.exp_nonneg _)
    _ = (∫ u in (-1 : ℝ)..1, ‖φ u‖) * Real.exp ((1 + |a|) * |z.im|) := by
      rw [add_mul, Real.exp_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (intervalIntegral.integral_nonneg (by norm_num)
        (fun u _ ↦ norm_nonneg (φ u)))
      apply Real.exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z)
        (by positivity : 0 ≤ 1 + |a|)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z))

private theorem sq_norm_kernel_integrable {μ : Measure ℝ} (hμ : IsPoissonFinite μ) :
    Integrable (fun x : ℝ ↦ ‖spectralTestKernel x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm (memLp_spectralTestKernel hμ).aestronglyMeasurable).mp
    (memLp_spectralTestKernel hμ)

private noncomputable def spectralKernelWeight (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖spectralTestKernel x‖ ^ 2)

private theorem measurable_spectralKernelWeight : Measurable spectralKernelWeight := by
  have hc : Continuous (fun x : ℝ ↦ spectralTestKernel x) :=
    differentiable_spectralTestKernel.continuous.comp continuous_ofReal
  exact (hc.norm.pow 2).measurable.ennreal_ofReal

private theorem finite_weighted_spectral {μ : Measure ℝ} (hμ : IsPoissonFinite μ) :
    IsFiniteMeasure (μ.withDensity spectralKernelWeight) := by
  apply isFiniteMeasure_withDensity
  exact ((hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mp
    (sq_norm_kernel_integrable hμ).hasFiniteIntegral).ne

private theorem charFun_weighted_spectral {μ : Measure ℝ} (hμ : IsPoissonFinite μ) (a : ℝ) :
    charFun (μ.withDensity spectralKernelWeight) a =
      ⟪(memLp_spectralTestKernel hμ).toLp _, (memLp_spectralModulation hμ a).toLp _⟫_ℂ := by
  unfold spectralKernelWeight
  rw [charFun_apply_real, TauCeti.MeasureTheory.integral_withDensity_ofReal
    (sq_norm_kernel_integrable hμ).aemeasurable (.of_forall fun _ ↦ sq_nonneg _),
    L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(memLp_spectralTestKernel hμ).coeFn_toLp,
    (memLp_spectralModulation hμ a).coeFn_toLp] with x hk hm
  rw [hk, hm, spectralModulation, RCLike.inner_apply, Complex.real_smul]
  rw [mul_assoc (cexp _) (spectralTestKernel x), Complex.mul_conj, ← Complex.sq_norm, mul_comm]

private theorem weighted_spectral_inj {μ ν : Measure ℝ}
    (h : μ.withDensity spectralKernelWeight = ν.withDensity spectralKernelWeight) : μ = ν := by
  have hn (x : ℝ) : spectralKernelWeight x ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
      (spectralTestKernel_ne_zero x)))
  have hi (ρ : Measure ℝ) : (ρ.withDensity spectralKernelWeight).withDensity
      (fun x ↦ (spectralKernelWeight x)⁻¹) = ρ :=
    withDensity_inv_same measurable_spectralKernelWeight (.of_forall hn)
      (.of_forall fun _ ↦ ENNReal.ofReal_ne_top)
  rw [← hi μ, ← hi ν, h]

/-- Two Poisson-finite measures agreeing on all squared Paley–Wiener norms are equal. -/
theorem IsPoissonFinite.eq_of_paleyWiener_integral_norm_sq_eq {μ ν : Measure ℝ}
    (hμ : IsPoissonFinite μ) (hν : IsPoissonFinite ν)
    (h : ∀ (t : ℝ) (ht : 0 < t) (F : ℂ → ℂ), F ∈ paleyWienerSpace t ht.le →
      ∫ x : ℝ, ‖F x‖ ^ 2 ∂μ = ∫ x : ℝ, ‖F x‖ ^ 2 ∂ν) : μ = ν := by
  apply weighted_spectral_inj
  let := finite_weighted_spectral hμ
  let := finite_weighted_spectral hν
  apply Measure.ext_of_charFun
  funext a
  rw [charFun_weighted_spectral hμ, charFun_weighted_spectral hν]
  let t : ℝ := 1 + |a|
  have ht : 0 < t := by dsimp [t]; positivity
  have hK : spectralTestKernel ∈ paleyWienerSpace t ht.le :=
    paleyWienerSpace_mono zero_le_one ht.le (by dsimp [t]; linarith [abs_nonneg a])
      spectralTestKernel_mem
  have hM : spectralModulation a ∈ paleyWienerSpace t ht.le :=
    spectralModulation_mem a t le_rfl
  have norm_eq {F : ℂ → ℂ} (hF : F ∈ paleyWienerSpace t ht.le)
      (hFμ : MemLp (fun x : ℝ ↦ F x) 2 μ) (hFν : MemLp (fun x : ℝ ↦ F x) 2 ν) :
      ‖hFμ.toLp _‖ = ‖hFν.toLp _‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hFμ.norm_toLp_sq, hFν.norm_toLp_sq]
    exact h t ht F hF
  have polar {G : ℂ → ℂ} (hG : G ∈ paleyWienerSpace t ht.le)
      (hGμ : MemLp (fun x : ℝ ↦ G x) 2 μ) (hGν : MemLp (fun x : ℝ ↦ G x) 2 ν) :
      ‖(memLp_spectralTestKernel hμ).toLp _ + hGμ.toLp _‖ =
        ‖(memLp_spectralTestKernel hν).toLp _ + hGν.toLp _‖ ∧
      ‖(memLp_spectralTestKernel hμ).toLp _ - hGμ.toLp _‖ =
        ‖(memLp_spectralTestKernel hν).toLp _ - hGν.toLp _‖ := by
    constructor
    · rw [← MemLp.toLp_add, ← MemLp.toLp_add]
      exact norm_eq (Submodule.add_mem _ hK hG) ((memLp_spectralTestKernel hμ).add hGμ)
        ((memLp_spectralTestKernel hν).add hGν)
    · rw [← MemLp.toLp_sub, ← MemLp.toLp_sub]
      exact norm_eq (Submodule.sub_mem _ hK hG) ((memLp_spectralTestKernel hμ).sub hGμ)
        ((memLp_spectralTestKernel hν).sub hGν)
  obtain ⟨hadd, hsub⟩ := polar hM (memLp_spectralModulation hμ a) (memLp_spectralModulation hν a)
  obtain ⟨hiadd, hisub⟩ := polar (Submodule.smul_mem _ I hM)
    ((memLp_spectralModulation hμ a).const_smul I) ((memLp_spectralModulation hν a).const_smul I)
  have hsmul (ρ : Measure ℝ) (hρ : IsPoissonFinite ρ) :
      ((memLp_spectralModulation hρ a).const_smul I).toLp
          (fun x : ℝ ↦ (I • spectralModulation a) x) =
        I • (memLp_spectralModulation hρ a).toLp _ :=
    MemLp.toLp_const_smul I (memLp_spectralModulation hρ a)
  rw [hsmul μ hμ, hsmul ν hν] at hiadd hisub
  rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four]
  simp only [RCLike.I_to_complex, hadd, hsub, hiadd, hisub]

end TauCeti
