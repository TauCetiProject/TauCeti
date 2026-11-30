/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Riccati
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Function.Lp.Convolution
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# High-frequency asymptotics of the Dirac transmission coefficient

For a square-integrable potential `q` on `[0,t]` with `t ≥ 0`, the quantity
`y (a(t, i y) - 1)` tends to `(1/2) ∫₀ᵗ |q(r)|² dr` as `y → +∞`. This identifies the
first inverse-frequency correction to the transmission coefficient. The proof uses strong
`L²` convergence of the mass-normalized one-sided exponential kernels and Young's inequality
to control the error from replacing the backward transmission entry by one.
-/

public section

noncomputable section

open Complex ComplexConjugate Filter MeasureTheory Module Set ContinuousLinearMap
open scoped Convolution ENNReal InnerProductSpace Interval Topology

namespace TauCeti

private def backwardKernel : ℝ → ℝ := (Iio 0).indicator Real.exp

private theorem backwardKernel_integrable : Integrable backwardKernel :=
  (integrable_indicator_iff measurableSet_Iio).2
    ((integrableOn_Iic_iff_integrableOn_Iio (f := Real.exp) (b := 0)).mp (integrableOn_exp_Iic 0))

private theorem integral_backwardKernel : (∫ u, backwardKernel u) = 1 := by
  rw [backwardKernel, integral_indicator measurableSet_Iio, ← integral_Iic_eq_integral_Iio,
    integral_exp_Iic_zero]

private theorem backwardKernel_nonneg (u : ℝ) : 0 ≤ backwardKernel u := by
  simp only [backwardKernel, indicator_apply]
  split_ifs <;> positivity

private def backwardKernelDilated (y : ℝ) (u : ℝ) : ℝ :=
  ((2 * y)⁻¹ ^ finrank ℝ ℝ)⁻¹ • backwardKernel ((2 * y)⁻¹⁻¹ • u)

private theorem backwardKernelDilated_apply {y : ℝ} (hy : 0 < y) (u : ℝ) :
    backwardKernelDilated y u = if u < 0 then 2 * y * Real.exp (2 * y * u) else 0 := by
  have hy' : 0 < 2 * y := mul_pos two_pos hy
  have h : 2 * y * u < 0 ↔ u < 0 := by
    simpa only [mul_zero] using (mul_lt_mul_iff_of_pos_left hy' : 2 * y * u < 2 * y * 0 ↔ u < 0)
  simp only [backwardKernelDilated, finrank_self, pow_one, inv_inv, smul_eq_mul, backwardKernel,
    indicator_apply, mem_Iio, h]
  split_ifs <;> simp

private def backwardConvolution (y : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  convolutionLp (by simp) (backwardKernelDilated y) volume

private theorem backwardKernelDilated_integrable {y : ℝ} (hy : 0 < y) :
    Integrable (backwardKernelDilated y) := by
  have hy' : 2 * y ≠ 0 := (mul_pos two_pos hy).ne'
  unfold backwardKernelDilated
  simpa only [finrank_self, pow_one, inv_inv, smul_eq_mul] using
    (backwardKernel_integrable.comp_smul hy').const_mul (2 * y)

private theorem norm_backwardConvolution_le {y : ℝ} (hy : 0 < y) :
    ‖backwardConvolution y‖ ≤ 1 := by
  have h := norm_convolutionLp_comp_inv_smul_le (F := ℂ) (p := 2)
    (μ := (volume : Measure ℝ)) (by simp) backwardKernel (inv_pos.2 (mul_pos two_pos hy))
  unfold backwardConvolution backwardKernelDilated
  simpa only [Real.norm_of_nonneg (backwardKernel_nonneg _), integral_backwardKernel] using h

private theorem tendsto_backwardConvolution (g : Lp ℂ 2 (volume : Measure ℝ)) :
    Tendsto (fun y ↦ backwardConvolution y g) atTop (𝓝 g) := by
  have hy : Tendsto (fun y : ℝ ↦ (2 * y)⁻¹) atTop (𝓝[>] 0) :=
    (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_id.const_mul_atTop two_pos))
  have h := (tendsto_convolutionLp_comp_inv_smul (p := 2) (by simp)
    backwardKernel_integrable g).comp hy
  unfold backwardConvolution backwardKernelDilated
  rw [integral_backwardKernel, one_smul] at h
  exact h


variable {q : ℝ → ℂ} {t y : ℝ}

private def volterraInput (q : ℝ → ℂ) (t y : ℝ) : ℝ → ℂ :=
  (Icc 0 t).indicator fun r ↦ q r * diracScatteringBackwardA q (y * I) t r

private theorem memLp_volterraInput (hq : MemLp q 2 (volume.restrict (Icc 0 t)))
    (ht : 0 ≤ t) (hy : 0 ≤ y) : MemLp (volterraInput q t y) 2 volume := by
  have hi := hq.integrableOn_of_subset one_le_two subset_rfl isCompact_Icc.measure_lt_top.ne
  have hmc := (continuousOn_diracScatteringBackward (z := y * I) hi ht).1
  let C := Real.cosh (∫ r in (0 : ℝ)..t, ‖q r‖)
  rw [volterraInput, memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
  refine (hq.const_mul (C : ℂ)).of_le
    (hq.aestronglyMeasurable.mul (hmc.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le, C]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    (norm_diracScatteringBackwardA_le (z := y * I) hi ht (by simpa using hy) hr) (norm_nonneg (q r))

private theorem backwardConvolution_apply_ae (hq : IntegrableOn q (Icc 0 t))
    (ht : 0 ≤ t) (hy : 0 < y) (hQ : MemLp (volterraInput q t y) 2 volume) :
    ∀ᵐ s ∂volume, s ∈ Icc 0 t →
      backwardConvolution y (hQ.toLp _) s = (2 * y) • diracScatteringBackwardB q (y * I) t s := by
  filter_upwards [convolutionLp_ae_eq_convolution (F := ℂ) (p := 2) (by simp)
    (backwardKernelDilated_integrable hy) hQ] with s hconv hs
  rw [backwardConvolution, hconv, ← convolution_flip, convolution_def,
    (diracScatteringBackward_eq hq ht hs).2, intervalIntegral.integral_of_le hs.2,
    ← integral_smul, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  apply ae_of_all
  intro r
  simp only [flip_apply, lsmul_apply, backwardKernelDilated_apply hy]
  by_cases hr : r ∈ Ioc s t
  · have hr' : r ∈ Icc 0 t := ⟨hs.1.trans hr.1.le, hr.2⟩
    rw [indicator_of_mem hr, ite_eq_left (sub_neg.mpr hr.1), volterraInput, indicator_of_mem hr']
    have hexp : exp (2 * I * ((r - s) * (y * I))) =
        Complex.ofReal (Real.exp (2 * y * (s - r))) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      linear_combination (2 * y * (r - s) : ℂ) * I_sq
    rw [hexp, mul_smul]
    simp only [Complex.real_smul]
    ring
  · rw [indicator_of_notMem hr]
    by_cases hsr : s < r
    · have hr' : r ∉ Icc 0 t := fun hx ↦ hr ⟨hsr, hx.2⟩
      rw [volterraInput, indicator_of_notMem hr', smul_zero]
    · rw [ite_eq_right (mt sub_neg.mp hsr), zero_smul]


private theorem scaled_backward_sub_one_eq_setIntegral
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (hy : 0 < y)
    (h0 : MemLp ((Icc 0 t).indicator q) 2 volume)
    (hQ : MemLp (volterraInput q t y) 2 volume) {s : ℝ} (hs : s ∈ Icc 0 t) :
    (2 * y) • (diracScatteringBackwardA q (y * I) t s - 1) =
      ∫ r in Ioc s t, ⟪h0.toLp _ r, backwardConvolution y (hQ.toLp _) r⟫_ℂ := by
  rw [(diracScatteringBackward_eq hq ht hs).1, add_sub_cancel_left,
    intervalIntegral.integral_of_le hs.2, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae h0.coeFn_toLp,
    ae_restrict_of_ae (backwardConvolution_apply_ae hq ht hy hQ),
    ae_restrict_mem measurableSet_Ioc] with r hr0 hrW hr
  have hr' : r ∈ Icc 0 t := ⟨hs.1.trans hr.1.le, hr.2⟩
  rw [RCLike.inner_apply', hr0, indicator_of_mem hr', hrW hr', mul_smul_comm]

private theorem norm_backward_sub_one_le
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (hy : 0 < y)
    (h0 : MemLp ((Icc 0 t).indicator q) 2 volume)
    (hQ : MemLp (volterraInput q t y) 2 volume) {s : ℝ} (hs : s ∈ Icc 0 t) :
    ‖diracScatteringBackwardA q (y * I) t s - 1‖ ≤
      ‖h0.toLp _‖ * ‖hQ.toLp _‖ / (2 * y) := by
  let Q := h0.toLp _
  let W := backwardConvolution y (hQ.toLp _)
  have hi := L2.integrable_inner (𝕜 := ℂ) Q W
  have hn : Integrable (fun r ↦ ‖Q r‖ * ‖W r‖) :=
    (Lp.memLp Q).norm.integrable_mul (Lp.memLp W).norm
  apply (le_div_iff₀' (mul_pos two_pos hy)).mpr
  rw [← Real.norm_of_nonneg (mul_pos two_pos hy).le, ← norm_smul,
    scaled_backward_sub_one_eq_setIntegral hq ht hy h0 hQ hs]
  calc
    _ ≤ ∫ r in Ioc s t, ‖⟪Q r, W r⟫_ℂ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ r in Ioc s t, ‖Q r‖ * ‖W r‖ :=
      integral_mono_ae hi.norm.restrict hn.restrict (ae_of_all _ fun _ ↦ norm_inner_le_norm _ _)
    _ ≤ ∫ r, ‖Q r‖ * ‖W r‖ :=
      setIntegral_le_integral hn (ae_of_all _ fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ ‖Q‖ * ‖W‖ := Lp.integral_norm_mul_norm_le Q W
    _ ≤ ‖Q‖ * ‖hQ.toLp _‖ := by
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact (le_opNorm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_backwardConvolution_le hy))

private theorem norm_volterraInput_toLp_le
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (hy : 0 ≤ y)
    (h0 : MemLp ((Icc 0 t).indicator q) 2 volume) (hQ : MemLp (volterraInput q t y) 2 volume) :
    ‖hQ.toLp _‖ ≤ Real.cosh (∫ r in (0 : ℝ)..t, ‖q r‖) * ‖h0.toLp _‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul (g := h0.toLp _)
  filter_upwards [h0.coeFn_toLp, hQ.coeFn_toLp] with r hr0 hrQ
  rw [hr0, hrQ, volterraInput]
  by_cases hr : r ∈ Icc 0 t
  · rw [indicator_of_mem hr, indicator_of_mem hr, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (norm_diracScatteringBackwardA_le (z := y * I) hq ht (by simpa using hy) hr)
      (norm_nonneg (q r))
  · rw [indicator_of_notMem hr, indicator_of_notMem hr, norm_zero, mul_zero]

private theorem norm_volterraInput_toLp_sub_le
    (h0 : MemLp ((Icc 0 t).indicator q) 2 volume) (hQ : MemLp (volterraInput q t y) 2 volume)
    {C : ℝ} (hC : ∀ r ∈ Icc 0 t, ‖diracScatteringBackwardA q (y * I) t r - 1‖ ≤ C) :
    ‖hQ.toLp _ - h0.toLp _‖ ≤ C * ‖h0.toLp _‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul (g := h0.toLp _)
  filter_upwards [Lp.coeFn_sub (hQ.toLp _) (h0.toLp _), h0.coeFn_toLp, hQ.coeFn_toLp]
    with r hsub hr0 hrQ
  rw [hsub, Pi.sub_apply, hr0, hrQ, volterraInput]
  by_cases hr : r ∈ Icc 0 t
  · rw [indicator_of_mem hr, indicator_of_mem hr]
    have h : q r * diracScatteringBackwardA q (y * I) t r - q r =
        q r * (diracScatteringBackwardA q (y * I) t r - 1) := by ring
    rw [h, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC r hr) (norm_nonneg (q r))
  · rw [indicator_of_notMem hr, indicator_of_notMem hr, sub_zero, norm_zero, mul_zero]

private theorem tendsto_backwardConvolution_volterraInput
    (hq : MemLp q 2 (volume.restrict (Icc 0 t))) (ht : 0 ≤ t)
    (h0 : MemLp ((Icc 0 t).indicator q) 2 volume) :
    Tendsto
      (fun y ↦ if hy : 0 ≤ y then
        backwardConvolution y ((memLp_volterraInput hq ht hy).toLp _) else h0.toLp _)
      atTop (𝓝 (h0.toLp _)) := by
  let g := h0.toLp _
  let C := Real.cosh (∫ r in (0 : ℝ)..t, ‖q r‖)
  let D : ℝ → Lp ℂ 2 (volume : Measure ℝ) := fun y ↦
    if hy : 0 ≤ y then backwardConvolution y ((memLp_volterraInput hq ht hy).toLp _ - g)
    else 0
  have hden : Tendsto (fun y : ℝ ↦ 2 * y) atTop atTop := tendsto_id.const_mul_atTop two_pos
  have hD : Tendsto D atTop (𝓝 0) := by
    have hlim : Tendsto (fun y ↦ ‖g‖ * (C * ‖g‖) * ‖g‖ / (2 * y)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    let hQ := memLp_volterraInput hq ht hy.le
    have hi := hq.integrableOn_of_subset one_le_two subset_rfl isCompact_Icc.measure_lt_top.ne
    have hQle : ‖hQ.toLp _‖ ≤ C * ‖g‖ := norm_volterraInput_toLp_le hi ht hy.le h0 hQ
    have hM (r : ℝ) (hr : r ∈ Icc 0 t) :
        ‖diracScatteringBackwardA q (y * I) t r - 1‖ ≤ ‖g‖ * (C * ‖g‖) / (2 * y) :=
      (norm_backward_sub_one_le hi ht hy h0 hQ hr).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQle (norm_nonneg _))
          (mul_nonneg two_pos.le hy.le))
    simp only [D, dite_eq_left hy.le]
    calc
      _ ≤ ‖hQ.toLp _ - g‖ := (le_opNorm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_backwardConvolution_le hy))
      _ ≤ _ := by
        simpa only [div_mul_eq_mul_div] using norm_volterraInput_toLp_sub_le h0 hQ hM
  have hadd := (tendsto_backwardConvolution g).add hD
  rw [add_zero] at hadd
  apply hadd.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
  simp only [D, dite_eq_left hy, map_sub, add_sub_cancel]

/-- For a complex square-integrable potential on `[0,t]`, the first inverse-frequency
correction to the transmission coefficient on the positive imaginary axis converges to
half the squared `L²` mass of the potential. -/
theorem tendsto_ofReal_mul_diracScatteringA_sub_one_mul_I
    (hq : MemLp q 2 (volume.restrict (Icc 0 t))) (ht : 0 ≤ t) :
    Tendsto (fun y : ℝ ↦ (y : ℂ) * (diracScatteringA q t (y * I) - 1))
      atTop (𝓝 (Complex.ofReal ((1 / 2) * ∫ r in (0 : ℝ)..t, ‖q r‖ ^ 2))) := by
  have h0 := (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).2 hq
  let g := h0.toLp _
  have h := (continuous_const.inner continuous_id : Continuous fun W : Lp ℂ 2 volume ↦
      ⟪g, W⟫_ℂ).continuousAt.tendsto.comp (tendsto_backwardConvolution_volterraInput hq ht h0)
  have hhalf := h.const_smul ((1 / 2) : ℝ)
  rw [h0.inner_toLp_indicator_self measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht, Complex.real_smul] at hhalf
  -- Use the complex embedding for both real factors in the limit.
  change Tendsto _ atTop (𝓝 (Complex.ofReal (1 / 2) *
    Complex.ofReal (∫ r in (0 : ℝ)..t, ‖q r‖ ^ 2))) at hhalf
  rw [← Complex.ofReal_mul] at hhalf
  apply hhalf.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  let hQ := memLp_volterraInput hq ht hy.le
  let W := backwardConvolution y (hQ.toLp _)
  have hint :
      (∫ r in Ioc 0 t, ⟪g r, W r⟫_ℂ) = ∫ r, ⟪g r, W r⟫_ℂ := by
    rw [← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards [h0.coeFn_toLp] with r hr0
    by_cases hr : r ∈ Icc 0 t
    · exact indicator_of_mem hr _
    · rw [indicator_of_notMem hr, hr0, indicator_of_notMem hr, RCLike.inner_apply',
        map_zero, zero_mul]
  have he := scaled_backward_sub_one_eq_setIntegral
    (hq.integrableOn_of_subset one_le_two subset_rfl isCompact_Icc.measure_lt_top.ne)
    ht hy h0 hQ (s := 0) ⟨le_rfl, ht⟩
  rw [Function.comp_apply, dite_eq_left hy.le, L2.inner_def, ← hint, ← he,
    (diracScatteringBackward_zero q t (y * I)).1, smul_smul]
  rw [Complex.real_smul]
  congr 1
  push_cast
  ring

/-- At high imaginary frequency the scaled finite Riccati primitive tends to half
the quadratic potential energy on the finite cutoff interval. -/
theorem tendsto_ofReal_mul_intervalIntegral_mul_diracScatteringRiccati_mul_I
    (hq : MemLp q 2 (volume.restrict (Icc 0 t))) (ht : 0 ≤ t) :
    Tendsto (fun y : ℝ ↦ (y : ℂ) *
      ∫ s in (0 : ℝ)..t, q s * diracScatteringRiccati q s (y * I))
      atTop (𝓝 (Complex.ofReal ((1 / 2) * ∫ s in (0 : ℝ)..t, ‖q s‖ ^ 2))) := by
  let P (y : ℝ) := ∫ s in (0 : ℝ)..t, q s * diracScatteringRiccati q s (y * I)
  let m := lpNorm q 2 (volume.restrict (Icc 0 t))
  have hzero : Tendsto (fun y : ℝ ↦ m ^ 2 / y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlog := Complex.tendsto_mul_log_one_add_of_tendsto
    (tendsto_ofReal_mul_diracScatteringA_sub_one_mul_I hq ht)
  simp only [add_sub_cancel] at hlog
  apply hlog.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), hzero.eventually_lt_const Real.pi_pos]
    with y hy hsmall
  have hP : ‖P y‖ ≤ m ^ 2 / y := by
    simpa only [P, Complex.mul_I_im, ofReal_re] using
      norm_intervalIntegral_mul_diracScatteringRiccati_le (z := y * I) hq ht (by simpa using hy)
  have him : |(P y).im| < Real.pi := (abs_im_le_norm _).trans_lt (hP.trans_lt hsmall)
  rw [diracScatteringA_eq_exp_integral_mul_riccati (z := y * I) (hq.integrable (by norm_num)) ht
    (by simpa using hy.le), Complex.log_exp (abs_lt.mp him).1 (abs_lt.mp him).2.le]

end TauCeti
