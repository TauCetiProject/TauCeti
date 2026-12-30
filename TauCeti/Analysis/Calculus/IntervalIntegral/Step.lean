/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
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

Integrating this identity against an integrable real function `h` on a measure space, along a real
function `Z` with `|Z| ≤ R`, bounds the integral of `h x • (φ (Z x) - φ 0)` by the integrals of `h`
over the superlevel and sublevel sets of `Z`. If these are at most `S` in absolute value, then
`‖∫ x, h x • (φ (Z x) - φ 0)‖ ≤ (∫ t in -R..R, ‖φ' t‖) * S`, where the integral on the right is the
total mass of the superposition.

## Main results

* `TauCeti.intervalIntegral.integral_indicator_sub_indicator_neg_eq_sub`: the superposition of
  steps.
* `TauCeti.norm_integral_smul_comp_sub_apply_zero_le`: the bound of
  `∫ x, h x • (φ (Z x) - φ 0)` by the integrals of `h` over superlevel and sublevel sets of `Z`.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {φ φ' : ℝ → F} {R z : ℝ}

namespace intervalIntegral

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- A function integrable on `[-R, R]` is integrable on `[0, R]`, and so is its reflection. -/
private theorem intervalIntegrable_and_comp_neg (hR : 0 ≤ R)
    (hφ' : IntervalIntegrable φ' volume (-R) R) :
    IntervalIntegrable φ' volume 0 R ∧ IntervalIntegrable (fun s ↦ φ' (-s)) volume 0 R := by
  refine ⟨hφ'.mono_set ?_, ?_⟩
  · rw [uIcc_of_le hR, uIcc_of_le (by linarith)]
    exact Icc_subset_Icc_left (by linarith)
  · have h : IntervalIntegrable φ' volume (-0) (-R) := hφ'.mono_set (by
      rw [neg_zero, uIcc_of_ge (by linarith), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_right hR)
    simpa using (IntervalIntegrable.iff_comp_neg (by simp)).1 h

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
  obtain ⟨hpos, hneg'⟩ := intervalIntegrable_and_comp_neg hR hφ'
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

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {h Z : X → ℝ}

/-- Integrating the pair of steps with threshold `t` against `h`, along `Z`, gives a combination of
the integrals of `h` over a superlevel set and a sublevel set of `Z`. -/
private theorem integral_smul_step_sub_step (hh : Integrable h μ) (hZ : AEMeasurable Z μ)
    (ψ : ℝ → F) (t : ℝ) :
    ∫ x, h x • ((Iic (Z x)).indicator ψ t - (Ici (Z x)).indicator ψ (-t)) ∂μ =
      (∫ x in {x | t ≤ Z x}, h x ∂μ) • ψ t - (∫ x in {x | Z x ≤ -t}, h x ∂μ) • ψ (-t) := by
  have h₁ : NullMeasurableSet {x | t ≤ Z x} μ := nullMeasurableSet_le aemeasurable_const hZ
  have h₂ : NullMeasurableSet {x | Z x ≤ -t} μ := nullMeasurableSet_le hZ aemeasurable_const
  rw [← integral_smul_const, ← integral_smul_const, ← integral_indicator₀ h₁,
    ← integral_indicator₀ h₂, ← integral_sub ((hh.smul_const _).indicator₀ h₁)
      ((hh.smul_const _).indicator₀ h₂)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [indicator_apply, mem_Iic, mem_Ici, mem_ofPred_eq]
  split_ifs <;> simp [smul_sub]

omit [CompleteSpace F] in
/-- The superposition of steps, multiplied by `h`, is integrable in the threshold and the point. -/
private theorem integrable_uncurry_smul_step_sub_step [SFinite μ] (hh : Integrable h μ)
    (hZ : AEMeasurable Z μ) (hR : 0 ≤ R) (hφ' : IntervalIntegrable φ' volume (-R) R) :
    Integrable (Function.uncurry fun t x ↦
      h x • ((Iic (Z x)).indicator φ' t - (Ici (Z x)).indicator φ' (-t)))
      ((volume.restrict (uIoc 0 R)).prod μ) := by
  obtain ⟨hpos, hneg⟩ := intervalIntegral.intervalIntegrable_and_comp_neg hR hφ'
  have hZ' : AEMeasurable (fun p : ℝ × X ↦ Z p.2) ((volume.restrict (uIoc 0 R)).prod μ) :=
    hZ.comp_snd
  -- Each of the two terms is a product of integrable functions, cut off at a measurable set.
  have hprod {ψ : ℝ → F} (hψ : IntervalIntegrable ψ volume 0 R) :
      Integrable (fun p : ℝ × X ↦ h p.2 • ψ p.1) ((volume.restrict (uIoc 0 R)).prod μ) :=
    (hh.smul_prod hψ.def').swap
  refine (((hprod hpos).indicator₀ (nullMeasurableSet_le measurable_fst.aemeasurable hZ')).sub
    ((hprod hneg).indicator₀ (nullMeasurableSet_le hZ' measurable_fst.neg.aemeasurable))).congr
    (.of_forall fun p ↦ ?_)
  simp only [Pi.sub_apply, Pi.neg_apply, Function.uncurry, indicator_apply, mem_Iic, mem_Ici,
    mem_ofPred_eq]
  split_ifs <;> simp [smul_sub]

/-- Let `φ` be continuous on `[-R, R]` with an integrable derivative `φ'` in the interior, let `Z`
be a real function with `|Z| ≤ R` almost everywhere, and let `h` be an integrable real function
whose integrals over the superlevel sets `{t ≤ Z}` with `0 < t ≤ R` and the sublevel sets `{Z ≤ t}`
with `-R ≤ t < 0` are at most `S` in absolute value. Then the integral of `h x • (φ (Z x) - φ 0)`
has norm at most `(∫ t in -R..R, ‖φ' t‖) * S`. -/
theorem norm_integral_smul_comp_sub_apply_zero_le [SFinite μ] {S : ℝ} (hh : Integrable h μ)
    (hZ : AEMeasurable Z μ) (hR : 0 ≤ R) (hZR : ∀ᵐ x ∂μ, |Z x| ≤ R)
    (hc : ContinuousOn φ (Icc (-R) R)) (hφ : ∀ t ∈ Ioo (-R) R, HasDerivAt φ (φ' t) t)
    (hφ' : IntervalIntegrable φ' volume (-R) R)
    (hS : ∀ t ∈ Ioc 0 R, |∫ x in {x | t ≤ Z x}, h x ∂μ| ≤ S)
    (hS' : ∀ t ∈ Ico (-R) 0, |∫ x in {x | Z x ≤ t}, h x ∂μ| ≤ S) :
    ‖∫ x, h x • (φ (Z x) - φ 0) ∂μ‖ ≤ (∫ t in (-R)..R, ‖φ' t‖) * S := by
  obtain ⟨hpos, hneg⟩ := intervalIntegral.intervalIntegrable_and_comp_neg hR hφ'
  have hK : ∫ x, h x • (φ (Z x) - φ 0) ∂μ = ∫ x, (∫ t in (0 : ℝ)..R,
      h x • ((Iic (Z x)).indicator φ' t - (Ici (Z x)).indicator φ' (-t))) ∂μ := by
    refine integral_congr_ae (hZR.mono fun x hx ↦ ?_)
    simp only [intervalIntegral.integral_smul]
    rw [intervalIntegral.integral_indicator_sub_indicator_neg_eq_sub hx hc hφ hφ']
  -- The two halves of the total mass.
  have hmass : ∫ t in (0 : ℝ)..R, (‖φ' t‖ * S + ‖φ' (-t)‖ * S) =
      (∫ t in (-R)..R, ‖φ' t‖) * S := by
    have hleft : IntervalIntegrable φ' volume (-R) 0 := by
      simpa using (IntervalIntegrable.iff_comp_neg (by simp)).1 hneg.symm
    rw [intervalIntegral.integral_add (hpos.norm.mul_const S) (hneg.norm.mul_const S),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_neg (fun t ↦ ‖φ' t‖), neg_zero, ← add_mul, add_comm,
      intervalIntegral.integral_add_adjacent_intervals hleft.norm hpos.norm]
  rw [hK, ← intervalIntegral_integral_swap
    (integrable_uncurry_smul_step_sub_step hh hZ hR hφ'), ← hmass]
  refine intervalIntegral.norm_integral_le_of_norm_le hR (.of_forall fun t ht ↦ ?_)
    ((hpos.norm.mul_const S).add (hneg.norm.mul_const S))
  rw [integral_smul_step_sub_step hh hZ]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, mul_comm]
  · exact mul_le_mul_of_nonneg_left (hS t ht) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_left (hS' (-t) ⟨neg_le_neg ht.2, neg_neg_of_pos ht.1⟩)
      (norm_nonneg _)

end TauCeti
