/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.LaplaceTransform.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Lp.SmoothApprox
import TauCeti.Analysis.SpecialFunctions.Exp.Decay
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

The same decay holds in the closed half-plane `x ≤ Re s` for a function `f` whose Laplace integral
converges absolutely on the line `Re s = x`, and in every closed half-plane for the integral over a
bounded interval, by translating the parameter.

## Main results

* `TauCeti.tendsto_integral_Ici_smul_cexp_neg_mul_cocompact`,
  `TauCeti.tendsto_intervalIntegral_smul_cexp_neg_mul_cocompact`: decay in `0 ≤ Re z`, for
  integrable functions on `[0, ∞)` and on `(0, t]`.
* `TauCeti.HasLaplace.tendsto_integral_Ioi_cocompact`: decay of an absolutely convergent transform
  in the closed half-plane to the right of a point of convergence.
* `TauCeti.tendsto_intervalIntegral_cexp_neg_mul_smul_cocompact_of_le_re`: decay of the truncated
  transform in every closed half-plane `x ≤ Re s`.

## References

* G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*, Springer
  (1974), §23, Theorems 23.6 and 23.7, pp. 145–146.
-/

public section

open Complex Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Interval Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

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
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_exp_neg_mul_ofReal_le_one hz hs.1.le)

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
  have hdiff := norm_setIntegral_Ici_laplace_le (f := f - g) (μ := volume) hre (by
    simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul] using (hf.sub hg).norm)
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, Pi.sub_apply] at hdiff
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

/-! ### Decay in a translated half-plane -/

/-- Translation by `s₀` maps the filter at infinity of the closed half-plane `Re s₀ ≤ Re s` to that
of the closed right half-plane. -/
private theorem tendsto_sub_cocompact_inf_principal (s₀ : ℂ) :
    Tendsto (fun s : ℂ ↦ s - s₀) (cocompact ℂ ⊓ 𝓟 {s : ℂ | s₀.re ≤ s.re})
      (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.re}) :=
  ((Homeomorph.subRight s₀).isClosedEmbedding.tendsto_cocompact).inf
    (tendsto_principal_principal.mpr fun s (hs : s₀.re ≤ s.re) ↦ by simpa using hs)

omit [CompleteSpace E] in
/-- The Laplace integrand at `s` is the integrand at `s - s₀` of the damped function
`t ↦ e^{-s₀t} f(t)`. -/
private theorem cexp_neg_sub_mul_smul_cexp_neg_mul_smul (f : ℝ → E) (s s₀ : ℂ) (t : ℝ) :
    exp (-(s - s₀) * t) • exp (-s₀ * t) • f t = exp (-s * t) • f t := by
  rw [smul_smul, ← Complex.exp_add]
  ring_nf

/-- **Decay of an absolutely convergent Laplace transform** (Doetsch, Theorems 23.6 and 23.7). If
the Laplace integral of `f` converges absolutely at `s₀`, then `∫₀^∞ e^{-st} f(t) dt` tends to `0`
as `|s| → ∞` in the closed half-plane `Re s₀ ≤ Re s`. -/
theorem HasLaplace.tendsto_integral_Ioi_cocompact {f : ℝ → E} {s₀ : ℂ} {F : E}
    (h : HasLaplace f s₀ F) :
    Tendsto (fun s : ℂ ↦ ∫ t : ℝ in Ioi 0, exp (-s * t) • f t)
      (cocompact ℂ ⊓ 𝓟 {s : ℂ | s₀.re ≤ s.re}) (𝓝 0) := by
  refine ((tendsto_integral_Ici_smul_cexp_neg_mul_cocompact
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr h.integrable)).comp
    (tendsto_sub_cocompact_inf_principal s₀)).congr fun s ↦ ?_
  simp only [Function.comp_apply, cexp_neg_sub_mul_smul_cexp_neg_mul_smul,
    integral_Ici_eq_integral_Ioi]

/-- **Decay of a truncated Laplace transform.** If `f` is integrable on `(0, T]`, then
`∫₀^T e^{-st} f(t) dt` tends to `0` as `|s| → ∞` in every closed half-plane `x ≤ Re s`. -/
theorem tendsto_intervalIntegral_cexp_neg_mul_smul_cocompact_of_le_re {f : ℝ → E} {T : ℝ}
    (hT : 0 ≤ T) (hf : IntegrableOn f (Ioc 0 T)) (x : ℝ) :
    Tendsto (fun s : ℂ ↦ ∫ t in (0 : ℝ)..T, exp (-s * t) • f t)
      (cocompact ℂ ⊓ 𝓟 {s : ℂ | x ≤ s.re}) (𝓝 0) := by
  have hi : IntegrableOn (fun t : ℝ ↦ exp (-(x : ℂ) * t) • f t) (Ioc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
      ((intervalIntegrable_cexp_neg_mul_smul_iff (x : ℂ)).mpr
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hf))
  have hshift := tendsto_sub_cocompact_inf_principal (x : ℂ)
  rw [ofReal_re] at hshift
  refine ((tendsto_intervalIntegral_smul_cexp_neg_mul_cocompact hT hi).comp hshift).congr
    fun s ↦ ?_
  simp only [Function.comp_apply, cexp_neg_sub_mul_smul_cexp_neg_mul_smul]

end TauCeti
