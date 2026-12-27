/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
public import TauCeti.MeasureTheory.Function.Lp.Dilation
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Normed.Operator.Dense.Basic
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# Decay of convolution with broad dilations

On a nonzero finite-dimensional real space, convolution with the mass-preserving dilations
`k_R(x) = R⁻ᵈ k(R⁻¹ x)` of an integrable scalar kernel tends strongly to zero on Bochner `Lᵖ`
for `1 < p < ∞`, as `R → ∞`. The kernel may be real or complex and need not have integral zero.
This estimate allows a shrinking neighbourhood of zero to be removed from Fourier data:
the removed part corresponds to convolution with a broad kernel.

The general convergence criterion first treats kernels bounded in `L¹` whose `Lᵖ` seminorms
tend to zero. Young's inequality proves convergence on `L¹ ∩ Lᵖ`, and the uniform `Lᵖ` operator
bound extends it by density. A second density argument removes the `Lᵖ` condition on the
undilated kernel.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 2.4 (smooth cores and removal of zero frequency).
-/

public noncomputable section

open ContinuousLinearMap Filter MeasureTheory Module
open scoped Convolution ENNReal Topology

namespace MeasureTheory.Lp

variable {𝕜 G X ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedSpace 𝕜 X] [SMulCommClass ℝ 𝕜 X] [MeasurableSpace G] [AddCommGroup G]
  [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Convolution with uniformly `L¹`-bounded kernels whose `Lᵖ` seminorms tend to zero converges
strongly to zero on `Lᵖ`, for finite `p`. -/
theorem tendsto_addConvolutionL_of_tendsto_eLpNorm (hp : p ≠ ∞) {l : Filter ι}
    {k : ι → Lp 𝕜 1 μ} {C : ℝ} (hC : ∀ᶠ i in l, ‖k i‖ ≤ C)
    (hk : Tendsto (fun i ↦ eLpNorm (k i) p μ) l (𝓝 0)) (f : Lp X p μ) :
    Tendsto (fun i ↦ addConvolutionL μ p (k i) f) l (𝓝 0) := by
  have hbound : ∀ᶠ i in l, ‖addConvolutionL (X := X) μ p (k i)‖ ≤ C :=
    hC.mono fun i hi ↦ (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (k i))
      (fun g ↦ norm_addConvolutionL_apply_le (k i) g)).trans hi
  refine ContinuousLinearMap.tendsto_apply_of_dense (𝕜 := 𝕜) (𝕜₂ := 𝕜)
    (Lp.dense_setOf_memLp (μ := μ) (E := X) hp 1)
    (f := fun i ↦ addConvolutionL μ p (k i)) (g := 0) hbound ?_ f
  intro g hg
  apply tendsto_zero_iff_norm_tendsto_zero.2
  have hlim : Tendsto (fun i ↦ (eLpNorm (k i) p μ * eLpNorm g 1 μ).toReal) l (𝓝 0) := by
    have h := ENNReal.Tendsto.mul_const hk (Or.inr hg.eLpNorm_ne_top)
    simp only [zero_mul] at h
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [hk.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ∞ from ENNReal.zero_lt_top))]
    with i hi
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_addConvolutionL (k i) g)]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top hi.ne hg.eLpNorm_ne_top) ?_
  have h := eLpNorm_convolution_le_of_inv_add_inv_eq (lsmul 𝕜 𝕜 (E := X)) (p := p) (r := 1) (q := p)
    (Fact.out : 1 ≤ p) le_rfl (by simp [add_comm])
    (Lp.aestronglyMeasurable (k i)) (Lp.aestronglyMeasurable g)
  calc eLpNorm ((k i : G → 𝕜) ⋆[lsmul 𝕜 𝕜, μ] (g : G → X)) p μ
      ≤ ‖lsmul 𝕜 𝕜 (E := X)‖ₑ * eLpNorm (k i) p μ * eLpNorm g 1 μ := h
    _ ≤ 1 * eLpNorm (k i) p μ * eLpNorm g 1 μ := by
      gcongr
      exact opENorm_lsmul_le
    _ = _ := by simp

end MeasureTheory.Lp

namespace MeasureTheory.Lp

variable {𝕜 E X ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  {μ : Measure E} [μ.IsAddHaarMeasure] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedSpace 𝕜 X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Convolution with the mass-preserving dilations of any `L¹` kernel tends strongly to zero
on `Lᵖ`, for `1 < p < ∞`, when the positive dilation scales tend to infinity. -/
theorem tendsto_addConvolutionL_dilateLp_atTop (hp : 1 < p) (hp_top : p ≠ ∞)
    {l : Filter ι} {r : ι → ℝ} (hr : ∀ i, 0 < r i) (hlim : Tendsto r l atTop)
    (k : Lp 𝕜 1 μ) (f : Lp X p μ) :
    Tendsto (fun i ↦ addConvolutionL μ p (μ.dilateLp 𝕜 1 (r i) (hr i) k) f) l (𝓝 0) := by
  let A (i : ι) : Lp 𝕜 1 μ →L[𝕜] Lp X p μ :=
    ((addConvolutionL (𝕜 := 𝕜) (X := X) μ p).flip f).comp
      (μ.dilateLp (F := 𝕜) 𝕜 1 (r i) (hr i)).toContinuousLinearEquiv.toContinuousLinearMap
  have hbound : ∀ i, ‖A i‖ ≤ ‖f‖ := by
    intro i
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
    intro g
    simpa only [A, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.norm_map, mul_comm]
      using norm_addConvolutionL_apply_le (μ.dilateLp 𝕜 1 (r i) (hr i) g) f
  refine ContinuousLinearMap.tendsto_apply_of_dense (𝕜 := 𝕜) (𝕜₂ := 𝕜)
    (Lp.dense_setOf_memLp (μ := μ) (E := 𝕜) ENNReal.one_ne_top p)
    (f := A) (g := 0) (Eventually.of_forall hbound) ?_ k
  intro g hg
  apply tendsto_addConvolutionL_of_tendsto_eLpNorm hp_top
    (C := ‖g‖) (Eventually.of_forall fun i ↦ (LinearIsometryEquiv.norm_map _ g).le)
  have h := (hg.tendsto_eLpNorm_inv_pow_finrank_smul_comp_inv_smul_atTop hp hp_top).comp hlim
  apply h.congr
  intro i
  rw [eLpNorm_congr_ae (Measure.coeFn_dilateLp (𝕜 := 𝕜) (hr i) g)]
  simp only [Function.comp_apply, ENNReal.toReal_one, div_one,
    Real.rpow_neg (hr i).le, Real.rpow_natCast]

end MeasureTheory.Lp

namespace MeasureTheory.Integrable

variable {𝕜 E X : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  {μ : Measure E} [μ.IsAddHaarMeasure] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedSpace 𝕜 X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The mass-preserving broad dilations of an integrable real or complex kernel give
convolution operators converging strongly to zero on Bochner `Lᵖ`, for `1 < p < ∞`. -/
theorem tendsto_addConvolutionL_inv_pow_finrank_smul_comp_inv_smul_atTop
    {k : E → 𝕜} (hk : Integrable k μ)
    (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp X p μ) :
    Tendsto (fun r : ℝ ↦ Lp.addConvolutionL μ p
      ((hk.inv_pow_finrank_smul_comp_inv_smul r).toL1 _) f) atTop (𝓝 0) := by
  have h := Lp.tendsto_addConvolutionL_dilateLp_atTop hp hp_top
    (fun r : ℝ ↦ lt_max_of_lt_left (show (0 : ℝ) < 1 by norm_num))
    (tendsto_atTop_mono (fun _ ↦ le_max_right _ _) tendsto_id) (hk.toL1 k) f
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  apply congrArg (fun g : Lp 𝕜 1 μ ↦ Lp.addConvolutionL μ p g f)
  apply Lp.ext
  have hd := Measure.coeFn_dilateLp_of_ae_eq (𝕜 := 𝕜)
    (lt_max_of_lt_left (show (0 : ℝ) < 1 by norm_num) : 0 < max 1 r) hk.coeFn_toL1
  have heq : (fun x ↦ (max 1 r) ^ (-((finrank ℝ E : ℝ) / (1 : ℝ≥0∞).toReal)) •
      k ((max 1 r)⁻¹ • x)) = fun x ↦ (r ^ finrank ℝ E)⁻¹ • k (r⁻¹ • x) := by
    simp only [max_eq_right hr, ENNReal.toReal_one, div_one,
      Real.rpow_neg (by linarith : 0 ≤ r), Real.rpow_natCast]
  exact (hd.trans (Filter.EventuallyEq.of_eq heq)).trans
    (hk.inv_pow_finrank_smul_comp_inv_smul r).coeFn_toL1.symm

omit [Fact (1 ≤ p)] in
/-- Convolution with a broad dilation of any integrable scalar kernel tends to zero in the
`Lᵖ` seminorm for every Bochner `Lᵖ` function, when `1 < p < ∞`. -/
theorem tendsto_eLpNorm_convolution_inv_pow_finrank_smul_comp_inv_smul_atTop
    {k : E → 𝕜} (hk : Integrable k μ)
    (hp : 1 < p) (hp_top : p ≠ ∞) {f : E → X} (hf : MemLp f p μ) :
    Tendsto (fun r : ℝ ↦ eLpNorm
      ((fun y ↦ (r ^ finrank ℝ E)⁻¹ • k (r⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f) p μ)
      atTop (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  have h := (hk.tendsto_addConvolutionL_inv_pow_finrank_smul_comp_inv_smul_atTop
    hp hp_top (hf.toLp f)).eNorm
  simp only [eNorm_zero] at h
  apply h.congr
  intro r
  rw [Lp.eNorm_def, eLpNorm_congr_ae
    (Lp.coeFn_addConvolutionL_toL1_toLp (hk.inv_pow_finrank_smul_comp_inv_smul r) hf)]

omit [Fact (1 ≤ p)] in
/-- The broad kernels `εᵈ k(ε ·)` give convolutions tending to zero in `Lᵖ` as `ε → 0⁺`,
for `1 < p < ∞`. This is the scale convention for removing a shrinking frequency cutoff. -/
theorem tendsto_eLpNorm_convolution_pow_finrank_smul_comp_smul_nhdsGT_zero
    {k : E → 𝕜} (hk : Integrable k μ)
    (hp : 1 < p) (hp_top : p ≠ ∞) {f : E → X} (hf : MemLp f p μ) :
    Tendsto (fun ε : ℝ ↦ eLpNorm
      ((fun y ↦ ε ^ finrank ℝ E • k (ε • y)) ⋆[lsmul 𝕜 𝕜, μ] f) p μ)
      (𝓝[>] 0) (𝓝 0) := by
  have h := (hk.tendsto_eLpNorm_convolution_inv_pow_finrank_smul_comp_inv_smul_atTop
    hp hp_top hf).comp tendsto_inv_nhdsGT_zero
  simpa only [Function.comp_def, inv_pow, inv_inv] using h

end MeasureTheory.Integrable
