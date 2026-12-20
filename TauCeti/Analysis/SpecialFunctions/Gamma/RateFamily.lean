/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate

/-!
# Gamma integrals over a family of rates

Let `r v` be a family of complex rates with `Re (r v) > 0`, integrated against a weight `g` with
respect to a measure `μ`. For `Re s > 0`, Fubini's theorem and
`∫₀^∞ x^{s−1} e^{−r x} dx = Γ(s) r^{−s}` give

`∫₀^∞ x^{s−1} (∫ g(v) e^{−r(v) x} dμ(v)) dx = Γ(s) ∫ g(v) r(v)^{−s} dμ(v)`.

The interchange is justified as soon as `‖g(v)‖ (Re r(v))^{−Re s}` is integrable; `μ` need not be
σ-finite, since `g` then vanishes almost everywhere off a set on which `μ` is σ-finite. The
weight `g` need not be measurable: if it is not a.e. strongly measurable, then both sides are `0`,
the value of the Bochner integral at a nonmeasurable function. With `r v = v` the left side is the
Mellin transform of a Laplace transform.

## Main results

* `Complex.integrableOn_cpow_mul_integral_mul_exp_neg_mul_Ioi`: the outer integrand on the left is
  integrable.
* `Complex.integral_cpow_mul_integral_mul_exp_neg_mul_Ioi`: the identity.
-/

public section

open Set MeasureTheory

namespace Complex

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {g r : α → ℂ} {s : ℂ}

/-- If `r` is a.e. strongly measurable and `g` is not, then neither is `v ↦ g(v) e^{−r(v) x}`, and
its Bochner integral is `0`. -/
private theorem integral_mul_exp_neg_mul_of_not_aestronglyMeasurable
    (hr : AEStronglyMeasurable r μ) (hg : ¬AEStronglyMeasurable g μ) (x : ℝ) :
    ∫ v, g v * cexp (-(r v * x)) ∂μ = 0 := by
  refine integral_non_aestronglyMeasurable fun h => hg ?_
  refine (h.mul (continuous_exp.comp_aestronglyMeasurable (hr.mul_const (x : ℂ)))).congr
    (ae_of_all _ fun v => ?_)
  simp only [Pi.mul_apply]
  rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

variable [SFinite μ]

/-- The two-variable integrand is integrable: for fixed `v`, the integral in `x` of its norm is
`Γ(Re s) ‖g v‖ (Re (r v))^{−Re s}`. -/
private theorem integrable_prod_cpow_mul_exp_neg_mul (hs : 0 < s.re)
    (hg : AEStronglyMeasurable g μ) (hr : AEStronglyMeasurable r μ) (hr0 : ∀ᵐ v ∂μ, 0 < (r v).re)
    (hint : Integrable (fun v => ‖g v‖ * (r v).re ^ (-s.re)) μ) :
    Integrable (fun p : ℝ × α => g p.2 * ((p.1 : ℂ) ^ (s - 1) * cexp (-(r p.2 * p.1))))
      ((volume.restrict (Ioi 0)).prod μ) := by
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × α => g p.2 * ((p.1 : ℂ) ^ (s - 1) * cexp (-(r p.2 * p.1))))
      ((volume.restrict (Ioi 0)).prod μ) := by
    have hpow : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (s - 1)) (volume.restrict (Ioi 0)) :=
      (measurable_ofReal.pow_const _).aestronglyMeasurable
    exact hg.comp_snd.mul (hpow.comp_fst.mul (continuous_exp.comp_aestronglyMeasurable
      (hr.comp_snd.mul (measurable_ofReal.comp measurable_fst).aestronglyMeasurable).neg))
  refine (integrable_prod_iff' hmeas).2 ⟨?_, (hint.const_mul (Real.Gamma s.re)).congr ?_⟩
  · filter_upwards [hr0] with v hv
    exact (integrableOn_cpow_mul_exp_neg_mul_Ioi hs hv).const_mul _
  · filter_upwards [hr0] with v hv
    simp only [norm_mul (g v), integral_const_mul]
    rw [TauCeti.integral_norm_cpow_mul_exp_neg_mul_Ioi hs hv, one_div, Real.inv_rpow hv.le,
      Real.rpow_neg hv.le]
    ring

/-- `integrableOn_cpow_mul_integral_mul_exp_neg_mul_Ioi` for an s-finite measure. -/
private theorem integrableOn_cpow_mul_integral_mul_exp_neg_mul_Ioi_of_sFinite (hs : 0 < s.re)
    (hr : AEStronglyMeasurable r μ) (hr0 : ∀ᵐ v ∂μ, 0 < (r v).re)
    (hint : Integrable (fun v => ‖g v‖ * (r v).re ^ (-s.re)) μ) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) * ∫ v, g v * cexp (-(r v * x)) ∂μ) (Ioi 0) := by
  by_cases hg : AEStronglyMeasurable g μ; swap
  · simp [integral_mul_exp_neg_mul_of_not_aestronglyMeasurable hr hg, IntegrableOn]
  refine (integrable_prod_cpow_mul_exp_neg_mul hs hg hr hr0 hint).integral_prod_left.congr
    (ae_of_all _ fun x => ?_)
  simp only [← integral_const_mul, mul_left_comm]

/-- `integral_cpow_mul_integral_mul_exp_neg_mul_Ioi` for an s-finite measure. -/
private theorem integral_cpow_mul_integral_mul_exp_neg_mul_Ioi_of_sFinite (hs : 0 < s.re)
    (hr : AEStronglyMeasurable r μ) (hr0 : ∀ᵐ v ∂μ, 0 < (r v).re)
    (hint : Integrable (fun v => ‖g v‖ * (r v).re ^ (-s.re)) μ) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * ∫ v, g v * cexp (-(r v * x)) ∂μ =
      Gamma s * ∫ v, g v * r v ^ (-s) ∂μ := by
  by_cases hg : AEStronglyMeasurable g μ; swap
  · have h : ¬AEStronglyMeasurable (fun v => g v * r v ^ (-s)) μ := fun h => hg <| by
      refine (h.mul (hr.aemeasurable.pow_const s).aestronglyMeasurable).congr ?_
      filter_upwards [hr0] with v hv
      have hv0 : r v ≠ 0 := ne_zero_of_re_pos hv
      rw [Pi.mul_apply, mul_assoc, ← cpow_add _ _ hv0, neg_add_cancel, cpow_zero, mul_one]
    simp [integral_mul_exp_neg_mul_of_not_aestronglyMeasurable hr hg,
      integral_non_aestronglyMeasurable h]
  calc ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * ∫ v, g v * cexp (-(r v * x)) ∂μ
      = ∫ x in Ioi (0 : ℝ), ∫ v, g v * ((x : ℂ) ^ (s - 1) * cexp (-(r v * x))) ∂μ := by
        simp only [← integral_const_mul, mul_left_comm]
    _ = ∫ v, (∫ x in Ioi (0 : ℝ), g v * ((x : ℂ) ^ (s - 1) * cexp (-(r v * x)))) ∂μ :=
        integral_integral_swap (integrable_prod_cpow_mul_exp_neg_mul hs hg hr hr0 hint)
    _ = ∫ v, Gamma s * (g v * r v ^ (-s)) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hr0] with v hv
        rw [integral_const_mul, integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hs hv]
        ring
    _ = Gamma s * ∫ v, g v * r v ^ (-s) ∂μ := integral_const_mul _ _

omit [SFinite μ]

/-- The integrability hypothesis makes `g` vanish almost everywhere off a set on which `μ` is
σ-finite. -/
private theorem exists_sigmaFinite_restrict (hr0 : ∀ᵐ v ∂μ, 0 < (r v).re)
    (hint : Integrable (fun v => ‖g v‖ * (r v).re ^ (-s.re)) μ) :
    ∃ t, SigmaFinite (μ.restrict t) ∧ ∀ᵐ v ∂μ, v ∉ t → g v = 0 := by
  have hf := hint.aefinStronglyMeasurable
  refine ⟨hf.sigmaFiniteSet, hf.sigmaFinite_restrict, ?_⟩
  have h0 := hf.ae_eq_zero_compl
  rw [Filter.EventuallyEq, ae_restrict_iff' hf.measurableSet.compl] at h0
  filter_upwards [h0, hr0] with v hv hv0 hvt
  simpa [(Real.rpow_pos_of_pos hv0 _).ne'] using hv hvt

/-- Let `0 < Re s`, let `0 < Re (r v)` for almost every `v`, and let `‖g v‖ (Re (r v))^{−Re s}` be
integrable. Then `x ↦ x^{s−1} ∫ g(v) e^{−r(v) x} dμ(v)` is integrable on `(0, ∞)`. -/
theorem integrableOn_cpow_mul_integral_mul_exp_neg_mul_Ioi (hs : 0 < s.re)
    (hr : AEStronglyMeasurable r μ) (hr0 : ∀ᵐ v ∂μ, 0 < (r v).re)
    (hint : Integrable (fun v => ‖g v‖ * (r v).re ^ (-s.re)) μ) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) * ∫ v, g v * cexp (-(r v * x)) ∂μ) (Ioi 0) := by
  -- pass to the σ-finite restriction of `μ` off which `g` vanishes
  obtain ⟨t, _, hgt⟩ := exists_sigmaFinite_restrict hr0 hint
  refine (integrableOn_cpow_mul_integral_mul_exp_neg_mul_Ioi_of_sFinite (μ := μ.restrict t) hs
    hr.restrict (ae_restrict_of_ae hr0) hint.restrict).congr_fun (fun x _ => ?_) measurableSet_Ioi
  dsimp only
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero (hgt.mono fun v hv hvt => by simp [hv hvt])]

/-- **Gamma integrals over a family of rates.** Let `0 < Re s`, let `0 < Re (r v)` for almost every
`v`, and let `‖g v‖ (Re (r v))^{−Re s}` be integrable. Then
`∫₀^∞ x^{s−1} (∫ g(v) e^{−r(v) x} dμ(v)) dx = Γ(s) ∫ g(v) r(v)^{−s} dμ(v)`, with principal
powers. -/
theorem integral_cpow_mul_integral_mul_exp_neg_mul_Ioi (hs : 0 < s.re)
    (hr : AEStronglyMeasurable r μ) (hr0 : ∀ᵐ v ∂μ, 0 < (r v).re)
    (hint : Integrable (fun v => ‖g v‖ * (r v).re ^ (-s.re)) μ) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * ∫ v, g v * cexp (-(r v * x)) ∂μ =
      Gamma s * ∫ v, g v * r v ^ (-s) ∂μ := by
  -- pass to the σ-finite restriction of `μ` off which `g` vanishes
  obtain ⟨t, _, hgt⟩ := exists_sigmaFinite_restrict hr0 hint
  have h := integral_cpow_mul_integral_mul_exp_neg_mul_Ioi_of_sFinite (μ := μ.restrict t) hs
    hr.restrict
    (ae_restrict_of_ae hr0) hint.restrict
  rwa [setIntegral_eq_integral_of_ae_compl_eq_zero (hgt.mono fun v hv hvt => by simp [hv hvt]),
    setIntegral_congr_fun measurableSet_Ioi fun x _ => by
      rw [setIntegral_eq_integral_of_ae_compl_eq_zero
        (hgt.mono fun v hv hvt => by simp [hv hvt])]] at h

end Complex
