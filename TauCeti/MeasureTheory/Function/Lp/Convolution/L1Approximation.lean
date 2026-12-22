/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Integral.PeakFunction

/-!
# Approximating translation-invariant L¹ operators by convolution

Let `T` be a bounded translation-invariant operator on scalar `L¹` over a finite-dimensional
real normed space. For an integrable scalar kernel `k` of integral one, write
`k_ε(x) = ε⁻ᵈ k(ε⁻¹ x)`. Convolution by `T k_ε` converges strongly to `T` as `ε → 0⁺`.
If the integral of `‖k‖` is one, these kernels have norm at most `‖T‖`, and their norms
converge to `‖T‖`.

This is the approximation step in representing translation-invariant L¹ operators by finite
measures: apply the operator to a contractive approximate identity before taking a weak-star
limit. The statements concern L¹ classes and do not assume the existence of a representing
measure. Scalars may be real or complex.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Springer, 2016, Sections 5.2–5.3.
-/

public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Convolution Topology

namespace ContinuousLinearMap

variable {E 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

section NormedField

variable [NontriviallyNormedField 𝕜]

/-- Applying a bounded L¹ operator to dilations of a kernel with L¹ norm at most one produces
kernels of norm at most the operator norm, at every scale. -/
theorem norm_apply_comp_inv_smul_toL1_le {V Y : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedSpace 𝕜 V] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] (T : Lp V 1 μ →L[𝕜] Y) {k : E → V} (hk : Integrable k μ)
    (hknorm : ∫ x, ‖k x‖ ∂μ ≤ 1) (ε : ℝ) :
    ‖T ((hk.inv_pow_finrank_smul_comp_inv_smul ε).toL1 _)‖ ≤ ‖T‖ := by
  apply T.unit_le_opNorm
  rw [L1.norm_of_fun_eq_integral_norm]
  exact (TauCeti.integral_norm_inv_pow_finrank_smul_comp_inv_smul_le k ε).trans hknorm

variable [NormedSpace ℝ 𝕜] [SMulCommClass ℝ 𝕜 𝕜] [CompleteSpace 𝕜]
  (T : Lp 𝕜 1 μ →L[𝕜] Lp 𝕜 1 μ)
  (hT : ∀ a f, T (μ.translateLp 1 a f) = μ.translateLp 1 a (T f))

include hT

/-- For a translation-invariant scalar L¹ operator `T`, convolving with `T k` equals
applying `T` to the convolution with `k`: `(T k) ⋆ f = T (k ⋆ f)`. -/
theorem addConvolutionL_apply_eq_apply_addConvolutionL (k f : Lp 𝕜 1 μ) :
    Lp.addConvolutionL μ 1 (T k) f = T (Lp.addConvolutionL μ 1 k f) := by
  rw [Lp.addConvolutionL_comm, ← T.map_addConvolutionL hT ENNReal.one_ne_top
    ENNReal.one_ne_top, Lp.addConvolutionL_comm]

end NormedField

variable [RCLike 𝕜] (T : Lp 𝕜 1 μ →L[𝕜] Lp 𝕜 1 μ)
  (hT : ∀ a f, T (μ.translateLp 1 a f) = μ.translateLp 1 a (T f))

include hT

/-- Convolution with the image of a dilated mass-one kernel converges strongly to the
translation-invariant L¹ operator. The original kernel need not be nonnegative. -/
theorem tendsto_addConvolutionL_apply_comp_inv_smul {k : E → 𝕜} (hk : Integrable k μ)
    (hk1 : ∫ x, k x ∂μ = 1) (f : Lp 𝕜 1 μ) :
    Tendsto (fun ε : ℝ ↦ Lp.addConvolutionL μ 1
      (T ((hk.inv_pow_finrank_smul_comp_inv_smul ε).toL1 _)) f)
      (𝓝[>] 0) (𝓝 (T f)) := by
  have h := TauCeti.tendsto_addConvolutionL_comp_inv_smul ENNReal.one_ne_top hk f
  rw [hk1, one_smul] at h
  simpa only [Function.comp_def, T.addConvolutionL_apply_eq_apply_addConvolutionL hT] using
    (T.continuous.tendsto f).comp h

/-- A bound on the images of an approximate identity bounds a translation-invariant L¹
operator. It suffices that the kernel bound hold eventually as the scale tends to zero. -/
theorem opNorm_le_of_eventually_norm_apply_comp_inv_smul_toL1_le {k : E → 𝕜}
    (hk : Integrable k μ) (hk1 : ∫ x, k x ∂μ = 1) {C : ℝ}
    (hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ‖T ((hk.inv_pow_finrank_smul_comp_inv_smul ε).toL1 _)‖ ≤ C) :
    ‖T‖ ≤ C := by
  obtain ⟨ε, hε⟩ := hbound.exists
  refine T.opNorm_le_bound ((norm_nonneg _).trans hε) fun f ↦ ?_
  apply le_of_tendsto (T.tendsto_addConvolutionL_apply_comp_inv_smul hT hk hk1 f).norm
  filter_upwards [hbound] with ε hε
  exact (Lp.norm_addConvolutionL_apply_le _ f).trans
    (mul_le_mul_of_nonneg_right hε (norm_nonneg f))

/-- The norms of the images of a contractive approximate identity converge to the norm
of a translation-invariant L¹ operator. Thus the approximation retains its exact norm. -/
theorem tendsto_norm_apply_comp_inv_smul_toL1 {k : E → 𝕜} (hk : Integrable k μ)
    (hk1 : ∫ x, k x ∂μ = 1) (hknorm : ∫ x, ‖k x‖ ∂μ = 1) :
    Tendsto (fun ε : ℝ ↦ ‖T ((hk.inv_pow_finrank_smul_comp_inv_smul ε).toL1 _)‖)
      (𝓝[>] 0) (𝓝 ‖T‖) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · by_cases ha0 : a < 0
    · exact .of_forall fun ε ↦ ha0.trans_le (norm_nonneg _)
    obtain ⟨f, hf⟩ := T.exists_mul_lt_of_lt_opNorm (le_of_not_gt ha0) ha
    have hlim := T.tendsto_addConvolutionL_apply_comp_inv_smul hT hk hk1 f
    filter_upwards [hlim.norm.eventually (lt_mem_nhds hf)] with ε hε
    have hy := Lp.norm_addConvolutionL_apply_le
      (T ((hk.inv_pow_finrank_smul_comp_inv_smul ε).toL1 _)) f
    exact lt_of_mul_lt_mul_right (hε.trans_le hy) (norm_nonneg f)
  · exact .of_forall fun ε ↦ (T.norm_apply_comp_inv_smul_toL1_le hk hknorm.le ε).trans_lt hb

/-- Every translation-invariant scalar L¹ operator is a strong limit of convolution
operators with L¹ kernels bounded by its norm. The kernel norms converge to that norm. -/
theorem exists_addConvolutionL_approximation :
    ∃ k : ℝ → Lp 𝕜 1 μ, (∀ ε, ‖k ε‖ ≤ ‖T‖) ∧
      (∀ f, Tendsto (fun ε ↦ Lp.addConvolutionL μ 1 (k ε) f) (𝓝[>] 0) (𝓝 (T f))) ∧
      Tendsto (fun ε ↦ ‖k ε‖) (𝓝[>] 0) (𝓝 ‖T‖) := by
  obtain ⟨k, hk1, hknorm, -⟩ :=
    TauCeti.exists_integral_eq_one_norm_eq_one 𝕜 μ (x₀ := (0 : E)) univ_mem
  have hk := L1.integrable_coeFn k
  rw [L1.norm_eq_integral_norm] at hknorm
  exact ⟨fun ε ↦ T ((hk.inv_pow_finrank_smul_comp_inv_smul ε).toL1 _),
    T.norm_apply_comp_inv_smul_toL1_le hk hknorm.le,
    T.tendsto_addConvolutionL_apply_comp_inv_smul hT hk hk1,
    T.tendsto_norm_apply_comp_inv_smul_toL1 hT hk hk1 hknorm⟩

end ContinuousLinearMap
