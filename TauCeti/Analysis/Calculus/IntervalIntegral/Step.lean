/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Indicator

/-!
# Differentiable functions of one variable as superpositions of steps

A function `φ` with an integrable derivative on `[-R, R]` is, up to its value at `0`, a
superposition of steps with thresholds in `[-R, R]`: for `|z| ≤ R`,
`φ z - φ 0 = ∫ t in 0..R, (1[t ≤ z] φ' t - 1[z ≤ -t] φ' (-t))`.
For `z ≥ 0` only the first step contributes, and it cuts the integral at `z`; for `z ≤ 0` only the
second one does.

Integrating this identity against an integrable function `h` on a measure space, along a real
function `Z` with `|Z| ≤ R`, bounds the integral of `h x * (φ (Z x) - φ 0)` by the integrals of `h`
over the superlevel and sublevel sets of `Z`. If all of these are at most `S` in absolute value, and
`|φ'| ≤ L` on `[-R, R]`, then `|∫ x, h x * (φ (Z x) - φ 0)| ≤ 2 * R * L * S`: the superposition has
total mass at most `2 * R * L`.

## Main results

* `TauCeti.intervalIntegral.integral_indicator_sub_indicator_neg_eq_sub`: the superposition of
  steps.
* `TauCeti.abs_integral_mul_comp_sub_apply_zero_le`: the bound of `∫ x, h x * (φ (Z x) - φ 0)` by
  the integrals of `h` over superlevel and sublevel sets of `Z`.
-/

public section

open MeasureTheory Set

namespace TauCeti

namespace intervalIntegral

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {φ φ' : ℝ → F} {R z : ℝ}

/-- Cutting off the integral of the derivative of `φ` over `[0, R]` at a point `z` of `[0, R]`. -/
private theorem integral_indicator_Iic_eq_sub (hz₀ : 0 ≤ z) (hzR : z ≤ R)
    (hc : ContinuousOn φ (Icc 0 R)) (hφ : ∀ t ∈ Ioo 0 R, HasDerivAt φ (φ' t) t)
    (hφ' : IntervalIntegrable φ' volume 0 R) :
    ∫ t in (0 : ℝ)..R, (Iic z).indicator φ' t = φ z - φ 0 := by
  rw [← Iic_def, intervalIntegral.integral_indicator ⟨hz₀, hzR⟩]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz₀
    (hc.mono (Icc_subset_Icc_right hzR)) (fun t ht ↦ hφ t ⟨ht.1, ht.2.trans_le hzR⟩)
    (hφ'.mono_set ?_)
  rw [uIcc_of_le hz₀, uIcc_of_le (hz₀.trans hzR)]
  exact Icc_subset_Icc_right hzR

omit [CompleteSpace F] in
/-- The steps `1[t ≤ z]` with threshold `t > 0` do not contribute when `z ≤ 0`. -/
private theorem integral_indicator_Iic_eq_zero (hz : z ≤ 0) (hR : 0 ≤ R) (ψ : ℝ → F) :
    ∫ t in (0 : ℝ)..R, (Iic z).indicator ψ t = 0 := by
  rw [intervalIntegral.integral_of_le hR]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ indicator_of_notMem ?_ _
  exact fun h ↦ (ht.1.trans_le (mem_Iic.1 h)).not_ge hz

/-- **A differentiable function as a superposition of steps.** If `φ` is continuous on
`[-R, R]` with an integrable derivative `φ'` in the interior and `|z| ≤ R`, then `φ z - φ 0` is the
integral over the thresholds `t ∈ [0, R]` of the steps `1[t ≤ z]` with coefficient `φ' t` and
`1[z ≤ -t]` with coefficient `-φ' (-t)`. -/
theorem integral_indicator_sub_indicator_neg_eq_sub (hz : |z| ≤ R)
    (hc : ContinuousOn φ (Icc (-R) R)) (hφ : ∀ t ∈ Ioo (-R) R, HasDerivAt φ (φ' t) t)
    (hφ' : IntervalIntegrable φ' volume (-R) R) :
    ∫ t in (0 : ℝ)..R, ((Iic z).indicator φ' t - (Ici z).indicator φ' (-t)) = φ z - φ 0 := by
  have hR : 0 ≤ R := (abs_nonneg z).trans hz
  have hneg (t : ℝ) : (Ici z).indicator φ' (-t) = (Iic (-z)).indicator (fun s ↦ φ' (-s)) t := by
    simp only [indicator_apply, mem_Ici, mem_Iic, le_neg]
  have hpos : IntervalIntegrable φ' volume 0 R := hφ'.mono_set (by
    rw [uIcc_of_le hR, uIcc_of_le (by linarith)]
    exact Icc_subset_Icc_left (by linarith))
  have hneg' : IntervalIntegrable (fun s ↦ φ' (-s)) volume 0 R := by
    have h : IntervalIntegrable φ' volume (-0) (-R) := hφ'.mono_set (by
      rw [neg_zero, uIcc_of_ge (by linarith), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_right hR)
    simpa using (IntervalIntegrable.iff_comp_neg (by simp)).1 h
  simp_rw [hneg]
  rw [intervalIntegral.integral_sub
    (hpos.indicator measurableSet_Iic.nullMeasurableSet)
    (hneg'.indicator measurableSet_Iic.nullMeasurableSet)]
  rcases le_total 0 z with h0 | h0
  · rw [integral_indicator_Iic_eq_zero (neg_nonpos.2 h0) hR, sub_zero]
    exact integral_indicator_Iic_eq_sub h0 ((le_abs_self z).trans hz)
      (hc.mono (Icc_subset_Icc_left (by linarith)))
      (fun t ht ↦ hφ t ⟨by linarith [ht.1], ht.2⟩) hpos
  · -- For `z ≤ 0` use the previous case for `s ↦ φ (-s)`, whose derivative is `s ↦ -φ' (-s)`.
    have h := integral_indicator_Iic_eq_sub (φ := fun s ↦ φ (-s)) (φ' := fun s ↦ -φ' (-s))
      (neg_nonneg.2 h0) ((neg_le_abs z).trans hz)
      (hc.comp continuousOn_neg fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (fun t ht ↦ by
        simpa [Function.comp_def] using
          (hφ (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).scomp t (hasDerivAt_neg t))
      hneg'.neg
    rw [indicator_neg, intervalIntegral.integral_neg] at h
    rw [integral_indicator_Iic_eq_zero h0 hR, zero_sub, h, neg_neg, neg_zero]

end intervalIntegral

/-- Integrating the pair of steps with threshold `t` against `h`, along `Z`, gives a combination of
the integrals of `h` over a superlevel set and a sublevel set of `Z`. -/
private theorem integral_mul_step_sub_step {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {h Z : X → ℝ} (hh : Integrable h μ) (hZ : AEMeasurable Z μ) (ψ : ℝ → ℝ) (t : ℝ) :
    ∫ x, h x * ((Iic (Z x)).indicator ψ t - (Ici (Z x)).indicator ψ (-t)) ∂μ =
      ψ t * ∫ x in {x | t ≤ Z x}, h x ∂μ - ψ (-t) * ∫ x in {x | Z x ≤ -t}, h x ∂μ := by
  have h₁ : NullMeasurableSet {x | t ≤ Z x} μ := nullMeasurableSet_le aemeasurable_const hZ
  have h₂ : NullMeasurableSet {x | Z x ≤ -t} μ := nullMeasurableSet_le hZ aemeasurable_const
  rw [← integral_const_mul, ← integral_const_mul, ← integral_indicator₀ h₁,
    ← integral_indicator₀ h₂, ← integral_sub ((hh.const_mul _).indicator₀ h₁)
      ((hh.const_mul _).indicator₀ h₂)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [indicator_apply, mem_Iic, mem_Ici, mem_ofPred_eq]
  split_ifs <;> ring

/-- Let `φ` be continuous on `[-R, R]` and differentiable in the interior, with `|φ'| ≤ L`, let
`Z` be a real function with `|Z| ≤ R` almost everywhere, and let `h` be an integrable function whose
integrals over the superlevel sets `{t ≤ Z}` and the sublevel sets `{Z ≤ t}` are all at most `S` in
absolute value. Then the integral of `h x * (φ (Z x) - φ 0)` is at most `2 * R * L * S` in absolute
value. -/
theorem abs_integral_mul_comp_sub_apply_zero_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] {h Z : X → ℝ} {φ : ℝ → ℝ} {R L S : ℝ} (hh : Integrable h μ) (hZ : AEMeasurable Z μ)
    (hR : 0 ≤ R) (hZR : ∀ᵐ x ∂μ, |Z x| ≤ R) (hc : ContinuousOn φ (Icc (-R) R))
    (hφ : ∀ t ∈ Ioo (-R) R, DifferentiableAt ℝ φ t)
    (hL : ∀ t ∈ Icc (-R) R, |deriv φ t| ≤ L) (hS : ∀ t, |∫ x in {x | t ≤ Z x}, h x ∂μ| ≤ S)
    (hS' : ∀ t, |∫ x in {x | Z x ≤ t}, h x ∂μ| ≤ S) :
    |∫ x, h x * (φ (Z x) - φ 0) ∂μ| ≤ 2 * R * L * S := by
  have hL₀ : 0 ≤ L := (abs_nonneg _).trans (hL 0 ⟨by linarith, hR⟩)
  have hInt : IntervalIntegrable (deriv φ) volume (-R) R := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
    exact Measure.integrableOn_of_bounded (M := L) measure_Icc_lt_top.ne
      (measurable_deriv φ).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall hL))
  -- The superposition of steps, as a function of the threshold `t` and the point `x`.
  let K (t : ℝ) (x : X) : ℝ :=
    (Iic (Z x)).indicator (deriv φ) t - (Ici (Z x)).indicator (deriv φ) (-t)
  have hK : ∫ x, h x * (φ (Z x) - φ 0) ∂μ = ∫ x, (∫ t in (0 : ℝ)..R, h x * K t x) ∂μ := by
    refine integral_congr_ae (hZR.mono fun x hx ↦ ?_)
    simp only [K, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_indicator_sub_indicator_neg_eq_sub hx hc
      (fun t ht ↦ (hφ t ht).hasDerivAt) hInt]
  have : IsFiniteMeasure (volume.restrict (uIoc 0 R)) := by
    rw [uIoc_of_le hR]
    infer_instance
  -- The integrand is integrable on the product, being `h` times a bounded function.
  have hprod : Integrable (Function.uncurry fun t x ↦ h x * K t x)
      ((volume.restrict (uIoc 0 R)).prod μ) := by
    have hZ' : AEMeasurable (fun p : ℝ × X ↦ Z p.2) ((volume.restrict (uIoc 0 R)).prod μ) :=
      hZ.comp_snd
    refine (hh.comp_snd (volume.restrict (uIoc 0 R))).mul_bdd (c := L + L) ?_ ?_
    · refine .sub (((measurable_deriv φ).comp measurable_fst).aestronglyMeasurable.indicator₀
        (nullMeasurableSet_le measurable_fst.aemeasurable hZ')) (((measurable_deriv φ).comp
        measurable_fst.neg).aestronglyMeasurable.indicator₀
        (nullMeasurableSet_le hZ' measurable_fst.neg.aemeasurable))
    · have hmem : ∀ᵐ p ∂((volume.restrict (uIoc 0 R)).prod μ), p.1 ∈ uIoc 0 R :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_uIoc)
      filter_upwards [hmem] with p hp
      rw [uIoc_of_le hR] at hp
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;>
        refine (norm_indicator_le_norm_self _ _).trans (hL _ ?_)
      · exact ⟨by linarith [hp.1], hp.2⟩
      · exact ⟨by linarith [hp.2], by linarith [hp.1]⟩
  rw [hK, ← intervalIntegral_integral_swap hprod]
  have hbound : ∀ t ∈ uIoc 0 R, ‖∫ x, h x * K t x ∂μ‖ ≤ L * S + L * S := by
    intro t ht
    rw [uIoc_of_le hR] at ht
    rw [integral_mul_step_sub_step hh hZ]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
    · exact mul_le_mul (hL t ⟨by linarith [ht.1], ht.2⟩) (hS t) (abs_nonneg _) hL₀
    · exact mul_le_mul (hL (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩) (hS' (-t))
        (abs_nonneg _) hL₀
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans_eq ?_
  rw [sub_zero, abs_of_nonneg hR]
  ring

end TauCeti
