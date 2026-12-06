/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.PaleyWiener.Space
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Basic
import TauCeti.Analysis.Fourier.PaleyWiener.Converse
import TauCeti.MeasureTheory.Function.Lp.Modulation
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

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, for the uniqueness of the spectral measure.
* R. Romanov, *Canonical systems and de Branges spaces*, arXiv:1408.6022, §8, Theorem 16.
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
    simp only [add_re, add_im, ofReal_re, ofReal_im, I_re, I_im]
    ring
  have h := Complex.norm_sin_le_exp_abs_im ((x : ℂ) + I)
  simp only [add_im, ofReal_im, I_im, zero_add, abs_one] at h
  calc ‖spectralTestKernel x‖ ^ 2 = ‖sin ((x : ℂ) + I)‖ ^ 2 / (Real.pi ^ 2 * (1 + x ^ 2)) := by
        rw [spectralTestKernel_formula]
        simp [div_pow, mul_pow, hd]
    _ ≤ Real.exp 1 ^ 2 / (Real.pi ^ 2 * (1 + x ^ 2)) := by gcongr
    _ = (Real.exp 1 / Real.pi) ^ 2 / (1 + x ^ 2) := by rw [div_pow, div_div]

private theorem spectralTestKernel_mem :
    spectralTestKernel ∈ paleyWienerSpace 1 zero_le_one :=
  paleyWienerKernel_mem_paleyWienerSpace zero_le_one I

private theorem differentiable_spectralTestKernel : Differentiable ℂ spectralTestKernel :=
  differentiable_of_mem_paleyWienerSpace zero_le_one spectralTestKernel_mem

private theorem continuous_spectralTestKernel_ofReal :
    Continuous (fun x : ℝ ↦ spectralTestKernel x) :=
  differentiable_spectralTestKernel.continuous.comp continuous_ofReal

private theorem memLp_spectralTestKernel {μ : Measure ℝ} (hμ : IsPoissonFinite μ) :
    MemLp (fun x : ℝ ↦ spectralTestKernel x) 2 μ := by
  have hc := continuous_spectralTestKernel_ofReal
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  have h := ((isPoissonFinite_iff μ).mp hμ).const_mul ((Real.exp 1 / Real.pi) ^ 2)
  refine h.mono' (hc.norm.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simpa only [div_eq_mul_inv] using norm_sq_spectralTestKernel_le x

private noncomputable def spectralModulation (a : ℝ) (z : ℂ) : ℂ :=
  cexp (I * a * z) * spectralTestKernel z

private theorem memLp_spectralModulation {μ : Measure ℝ} (hμ : IsPoissonFinite μ) (a : ℝ) :
    MemLp (fun x : ℝ ↦ spectralModulation a x) 2 μ :=
  (memLp_spectralTestKernel hμ).cexp_I_mul_ofReal_mul a

private theorem sq_norm_kernel_integrable {μ : Measure ℝ} (hμ : IsPoissonFinite μ) :
    Integrable (fun x : ℝ ↦ ‖spectralTestKernel x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm (memLp_spectralTestKernel hμ).aestronglyMeasurable).mp
    (memLp_spectralTestKernel hμ)

private noncomputable def spectralKernelWeight (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖spectralTestKernel x‖ ^ 2)

private theorem measurable_spectralKernelWeight : Measurable spectralKernelWeight :=
  (continuous_spectralTestKernel_ofReal.norm.pow 2).measurable.ennreal_ofReal

private theorem finite_weighted_spectral {μ : Measure ℝ} (hμ : IsPoissonFinite μ) :
    IsFiniteMeasure (μ.withDensity spectralKernelWeight) :=
  isFiniteMeasure_withDensity_ofReal (sq_norm_kernel_integrable hμ).hasFiniteIntegral

private theorem sq_norm_smul_cexp_eq_inner (a x : ℝ) :
    ‖spectralTestKernel x‖ ^ 2 • cexp (a * x * I) =
      ⟪spectralTestKernel x, spectralModulation a x⟫_ℂ := by
  rw [RCLike.inner_apply, spectralModulation, Complex.real_smul, ofReal_pow,
    ← Complex.mul_conj', show I * a * x = a * x * I by ring]
  ring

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
  rw [hk, hm, sq_norm_smul_cexp_eq_inner]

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

private theorem memLp_I_smul_spectralModulation {μ : Measure ℝ} (hμ : IsPoissonFinite μ)
    (a : ℝ) : MemLp (fun x : ℝ ↦ (I • spectralModulation a) x) 2 μ :=
  ((memLp_spectralModulation hμ a).const_smul I).ae_eq
    (.of_forall fun x ↦ by simp only [Pi.smul_apply])

private theorem toLp_I_smul_spectralModulation {μ : Measure ℝ} (hμ : IsPoissonFinite μ)
    (a : ℝ) : (memLp_I_smul_spectralModulation hμ a).toLp _ =
      I • (memLp_spectralModulation hμ a).toLp _ := by
  rw [← MemLp.toLp_const_smul]
  exact MemLp.toLp_congr _ _ (.of_forall fun x ↦ by simp only [Pi.smul_apply])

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
    cexp_mul_mem_paleyWienerSpace zero_le_one spectralTestKernel_mem a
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
    (memLp_I_smul_spectralModulation hμ a) (memLp_I_smul_spectralModulation hν a)
  rw [toLp_I_smul_spectralModulation hμ, toLp_I_smul_spectralModulation hν] at hiadd hisub
  rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four]
  simp only [RCLike.I_to_complex, hadd, hsub, hiadd, hisub]

end TauCeti
