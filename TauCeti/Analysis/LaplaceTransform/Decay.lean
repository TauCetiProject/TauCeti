/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.LaplaceTransform.Basic
import TauCeti.Analysis.Normed.Lp.SmoothApprox
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Exp.Complex
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Decay of the Fourier–Laplace integral

The Laplace integral of an integrable function on the positive real half-line tends to zero
as the spectral parameter escapes to infinity in the closed right half-plane. Integration
by parts gives uniform decay for smooth compactly supported functions, and the Laplace
kernel is uniformly bounded by one on the half-plane. Smooth approximation in `L¹` extends
the limit to arbitrary integrable functions.
-/

public section

open Complex Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Interval Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private theorem norm_laplaceKernel_le_one {z : ℂ} (hz : 0 ≤ z.re) {s : ℝ} (hs : 0 ≤ s) :
    ‖exp (-z * s)‖ ≤ 1 := by
  rw [norm_exp, re_mul_ofReal, neg_re]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hs)

omit [CompleteSpace E] in
private theorem norm_integral_Ici_smul_laplace_le {g : ℝ → E} (hg : IntegrableOn g (Ici 0))
    {z : ℂ} (hz : 0 ≤ z.re) :
    ‖∫ s : ℝ in Ici 0, exp (-z * s) • g s‖ ≤ ∫ s : ℝ in Ici 0, ‖g s‖ := by
  apply norm_integral_le_of_norm_le hg.norm
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_laplaceKernel_le_one hz hs)

omit [CompleteSpace E] in
private theorem integral_Ici_smul_laplace_sub {f g : ℝ → E}
    (hf : IntegrableOn f (Ici 0)) (hg : IntegrableOn g (Ici 0)) {z : ℂ} (hz : 0 ≤ z.re) :
    (∫ s : ℝ in Ici 0, exp (-z * s) • f s) - (∫ s : ℝ in Ici 0, exp (-z * s) • g s) =
      ∫ s : ℝ in Ici 0, exp (-z * s) • (f s - g s) := by
  have hi {h : ℝ → E} (hh : IntegrableOn h (Ici 0)) :
      IntegrableOn (fun s : ℝ ↦ exp (-z * s) • h s) (Ici 0) := by
    have hh' : Integrable h (volume.restrict (Ici 0)) := hh
    have h0 : Integrable (fun s : ℝ ↦ exp (-(0 : ℂ) * s) • h s)
        (volume.restrict (Ici 0)) := by
      simpa only [neg_zero, zero_mul, exp_zero, one_smul] using hh'
    exact integrable_cexp_neg_mul_smul_of_re_le h0 (ae_restrict_mem measurableSet_Ici)
      (by simpa only [zero_re] using hz)
  simp only [smul_sub, integral_sub (hi hf) (hi hg)]

private theorem norm_intervalIntegral_laplace_le {g : ℝ → E} (hg : ContDiff ℝ 1 g)
    {T : ℝ} (hT : 0 ≤ T) (hgT : g T = 0) {z : ℂ} (hz : 0 ≤ z.re) (hz₀ : z ≠ 0) :
    ‖∫ s in (0 : ℝ)..T, exp (-z * s) • g s‖ ≤
      (‖g 0‖ + ∫ s in (0 : ℝ)..T, ‖deriv g s‖) / ‖z‖ := by
  have hgd := hg.continuous_deriv le_rfl
  have hprim (s : ℝ) (_ : s ∈ Icc 0 T) : g s = g 0 + ∫ u in (0 : ℝ)..s, deriv g u := by
    rw [intervalIntegral.integral_deriv_eq_sub
      (fun u _ ↦ hg.differentiable one_ne_zero u) (hgd.intervalIntegrable _ _),
      add_sub_cancel]
  have hparts := intervalIntegral_cexp_neg_mul_smul_of_eq_add_intervalIntegral z hT
    (hgd.intervalIntegrable _ _) hprim
  have heq : z • (∫ s in (0 : ℝ)..T, exp (-z * s) • g s) =
      (∫ s in (0 : ℝ)..T, exp (-z * s) • deriv g s) + g 0 := by
    simp only [hgT, smul_zero, zero_sub] at hparts
    rw [hparts]
    abel
  apply (le_div_iff₀ (norm_pos_iff.mpr hz₀)).mpr
  rw [mul_comm, ← norm_smul, heq]
  calc
    _ ≤ ‖g 0‖ + ‖∫ s in (0 : ℝ)..T, exp (-z * s) • deriv g s‖ := by
      rw [add_comm]
      exact norm_add_le _ _
    _ ≤ _ := by
      gcongr
      refine intervalIntegral.norm_integral_le_of_norm_le hT (ae_of_all _ fun s hs ↦ ?_)
        (hgd.norm.intervalIntegrable _ _)
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_laplaceKernel_le_one hz hs.1.le)

private theorem tendsto_laplace_of_hasCompactSupport {g : ℝ → E} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) :
    Tendsto (fun z : ℂ ↦ ∫ s : ℝ in Ici 0, exp (-z * s) • g s)
      (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.re}) (𝓝 0) := by
  obtain ⟨B, hB⟩ := hgc.bddAbove
  let T := max B 0 + 1
  have hT : 0 ≤ T := (le_max_right B 0).trans (le_add_of_nonneg_right zero_le_one)
  have hgT (s : ℝ) (hs : T ≤ s) : g s = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
    (lt_of_lt_of_le (lt_of_le_of_lt (le_max_left B 0) (lt_add_one _)) hs).not_ge (hB hm)
  have hnorm : Tendsto (fun z : ℂ ↦
      (‖g 0‖ + ∫ s in (0 : ℝ)..T, ‖deriv g s‖) / ‖z‖)
      (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.re}) (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_norm_cocompact_atTop).mono_left inf_le_left
  refine squeeze_zero_norm' ?_ hnorm
  refine eventually_inf_principal.mpr ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (0 : ℝ)] with z hz hre
  rw [TauCeti.intervalIntegral.integral_Ici_eq_intervalIntegral_of_forall_eq_zero hT
    (fun s hs ↦ by rw [hgT s hs, smul_zero])]
  exact norm_intervalIntegral_laplace_le hg hT (hgT T le_rfl) hre (norm_pos_iff.mp hz)

/-- The Laplace integral of a function integrable on the positive real half-line tends to zero
as the parameter tends to infinity on the closed right half-plane. -/
theorem tendsto_integral_Ici_smul_cexp_neg_mul_cocompact {f : ℝ → E}
    (hf : IntegrableOn f (Ici 0)) :
    Tendsto (fun z : ℂ ↦ ∫ s : ℝ in Ici 0, exp (-z * s) • f s)
      (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.re}) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨g, hgd, hgc, hfg⟩ :=
    hf.exists_contDiff_hasCompactSupport_integral_norm_sub_lt (half_pos hε)
  have hg : IntegrableOn g (Ici 0) :=
    (hgd.continuous.integrable_of_hasCompactSupport hgc).integrableOn
  have hl := tendsto_laplace_of_hasCompactSupport (hgd.of_le (by simp)) hgc
  have hhalfPlane : ∀ᶠ z : ℂ in cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.re}, 0 ≤ z.re :=
    mem_inf_of_right (by simp)
  filter_upwards [(Metric.tendsto_nhds.mp hl) (ε / 2) (half_pos hε), hhalfPlane] with z hz hre
  rw [dist_zero_right] at hz ⊢
  have hdiff := norm_integral_Ici_smul_laplace_le (hf.sub hg) hre
  simp only [Pi.sub_apply] at hdiff
  rw [← integral_Ici_smul_laplace_sub hf hg hre] at hdiff
  have htri := norm_le_norm_sub_add (∫ s : ℝ in Ici 0, exp (-z * s) • f s)
    (∫ s : ℝ in Ici 0, exp (-z * s) • g s)
  linarith

/-- A finite-interval Laplace integral has the same decay in the closed right half-plane. -/
theorem tendsto_intervalIntegral_smul_cexp_neg_mul_cocompact {f : ℝ → E} {t : ℝ}
    (ht : 0 ≤ t) (hf : IntegrableOn f (Ioc 0 t)) :
    Tendsto (fun z : ℂ ↦ ∫ s in (0 : ℝ)..t, exp (-z * s) • f s)
      (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.re}) (𝓝 0) := by
  have hi : IntegrableOn ((Ioc 0 t).indicator f) (Ici 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr hf).integrableOn
  refine (tendsto_integral_Ici_smul_cexp_neg_mul_cocompact hi).congr ?_
  intro z
  rw [intervalIntegral.integral_of_le ht, ← integral_indicator measurableSet_Ici,
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  exact ae_of_all _ fun s ↦ by
    by_cases hs : s ∈ Ioc 0 t
    · have h0 : s ∈ Ici (0 : ℝ) := hs.1.le
      rw [indicator_of_mem hs, indicator_of_mem h0, indicator_of_mem hs]
    · rw [indicator_of_notMem hs]
      by_cases h0 : s ∈ Ici 0
      · rw [indicator_of_mem h0, indicator_of_notMem hs, smul_zero]
      · rw [indicator_of_notMem h0]

end TauCeti
