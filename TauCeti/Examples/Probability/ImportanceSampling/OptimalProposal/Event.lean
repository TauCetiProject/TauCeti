/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.ImportanceSampling.OptimalProposal.Divergence

/-!
# Importance sampling for an event probability

For an event of target probability μ, the optimal proposal for its centered indicator assigns
half its probability to the event regardless of μ ∈ (0, 1). Its weighted second moment is
the square of 2μ(1-μ), and every dominating proposal allocating a different mass is worse.
-/

public section

open MeasureTheory Measure
open scoped ENNReal

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {p : Measure α} [IsProbabilityMeasure p] {s : Set α}

/-- Absolute first moment of the centered indicator on the event itself. -/
private theorem centeredIndicator_lintegral_event (hs : MeasurableSet s) :
    (∫⁻ x in s, ‖s.indicator (fun _ ↦ (1 : ℝ)) x - p.real s‖ₑ ∂p) =
      ENNReal.ofReal ((1 - p.real s) * p.real s) := by
  have h := measureReal_le_one (μ := p) (s := s)
  have he : (∫⁻ x in s, ‖s.indicator (fun _ ↦ (1 : ℝ)) x - p.real s‖ₑ ∂p) =
      ∫⁻ _ in s, ‖1 - p.real s‖ₑ ∂p := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [Set.indicator_of_mem hx]
  rw [he, lintegral_const, Measure.restrict_apply_univ, Real.eNorm_eq_ofReal (sub_nonneg.mpr h),
    ENNReal.ofReal_mul (sub_nonneg.mpr h), measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem centeredIndicator_lintegral_compl (hs : MeasurableSet s) :
    (∫⁻ x in sᶜ, ‖s.indicator (fun _ ↦ (1 : ℝ)) x - p.real s‖ₑ ∂p) =
      ENNReal.ofReal ((1 - p.real s) * p.real s) := by
  have he : (∫⁻ x in sᶜ, ‖s.indicator (fun _ ↦ (1 : ℝ)) x - p.real s‖ₑ ∂p) =
      ∫⁻ _ in sᶜ, ‖-(p.real s)‖ₑ ∂p := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hs.compl] with x hx
    rw [Set.indicator_of_notMem hx, zero_sub]
  rw [he, lintegral_const, Measure.restrict_apply_univ, eNorm_neg,
    Real.eNorm_eq_ofReal measureReal_nonneg, mul_comm, ← ofReal_measureReal,
    measureReal_compl hs,
    show p.real Set.univ = 1 by rw [measureReal_def, measure_univ, ENNReal.toReal_one],
    ENNReal.ofReal_mul (sub_nonneg.mpr measureReal_le_one)]

/-- A nontrivial event and its complement receive exactly equal mass under the
optimal proposal for self-normalized estimation of the event probability. -/
theorem optimalProposal_centeredIndicator_apply (hs : MeasurableSet s)
    (hpos : 0 < p.real s) (hlt : p.real s < 1) :
    optimalProposal p (fun x ↦ s.indicator (fun _ ↦ (1 : ℝ)) x - p.real s) s = 1 / 2 := by
  rw [optimalProposal_apply _ _ hs, ← lintegral_add_compl _ hs,
    centeredIndicator_lintegral_event hs, centeredIndicator_lintegral_compl hs]
  let a := ENNReal.ofReal ((1 - p.real s) * p.real s)
  change (a + a)⁻¹ * a = 1 / 2
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos (sub_pos.mpr hlt) hpos)).ne'
  have ht : a ≠ ∞ := ENNReal.ofReal_ne_top
  rw [← two_mul, ENNReal.mul_inv (by norm_num) (by simp), mul_assoc,
    ENNReal.inv_mul_cancel ha ht, mul_one, one_div]

/-- For an event of probability μ, the optimal importance-weighted centered second moment
is the square of twice μ(1-μ), including the degenerate events. -/
theorem lintegral_centeredIndicator_mul_isWeight_optimalProposal_sq (hs : MeasurableSet s) :
    let g := fun x ↦ s.indicator (fun _ ↦ (1 : ℝ)) x - p.real s
    (∫⁻ x, ‖g x * isWeight p (optimalProposal p g) x‖ₑ ^ 2 ∂optimalProposal p g) =
      (2 * ENNReal.ofReal ((1 - p.real s) * p.real s)) ^ 2 := by
  intro g
  have hm : AEMeasurable g p := ((measurable_const.indicator hs).sub_const _).aemeasurable
  have hmass : (∫⁻ x, ‖g x‖ₑ ∂p) = 2 * ENNReal.ofReal ((1 - p.real s) * p.real s) := by
    rw [← lintegral_add_compl _ hs, two_mul]
    exact congrArg₂ (· + ·) (centeredIndicator_lintegral_event hs)
      (centeredIndicator_lintegral_compl hs)
  rw [lintegral_mul_isWeight_optimalProposal_sq hm (by rw [hmass]; finiteness), hmass]

/-- For a nontrivial event the optimal centered proposal covers the entire target. -/
theorem absolutelyContinuous_optimalProposal_centeredIndicator (hs : MeasurableSet s)
    (hpos : 0 < p.real s) (hlt : p.real s < 1) :
    p ≪ optimalProposal p (fun x ↦ s.indicator (fun _ ↦ (1 : ℝ)) x - p.real s) := by
  let g := fun x ↦ s.indicator (fun _ ↦ (1 : ℝ)) x - p.real s
  have hm : AEMeasurable g p := ((measurable_const.indicator hs).sub_const _).aemeasurable
  have hn : ∀ x, g x ≠ 0 := by
    intro x
    by_cases hx : x ∈ s
    · simpa only [g, Set.indicator_of_mem hx] using (sub_pos.mpr hlt).ne'
    · simpa only [g, Set.indicator_of_notMem hx, zero_sub, neg_ne_zero] using hpos.ne'
  have ht : (∫⁻ x, ‖g x‖ₑ ∂p) ≠ ∞ := by
    change (∫⁻ x, ‖s.indicator (fun _ ↦ (1 : ℝ)) x - p.real s‖ₑ ∂p) ≠ ∞
    rw [← lintegral_add_compl _ hs, centeredIndicator_lintegral_event hs,
      centeredIndicator_lintegral_compl hs]
    finiteness
  exact (withDensity_absolutelyContinuous' hm.eNorm
    (ae_of_all _ fun x ↦ by simpa using hn x)).trans
      (withDensity_absolutelyContinuous_optimalProposal ht)

/-- Allocating any mass other than one half to the event forces a strictly larger second
moment than the optimum, even if the sampler otherwise covers the whole target. -/
theorem lt_lintegral_centeredIndicator_mul_isWeight_sq {q : Measure α} [IsProbabilityMeasure q]
    (hs : MeasurableSet s) (hpos : 0 < p.real s) (hlt : p.real s < 1)
    (hpq : p ≪ q) (hq : q s ≠ 1 / 2) :
    let g := fun x ↦ s.indicator (fun _ ↦ (1 : ℝ)) x - p.real s
    (2 * ENNReal.ofReal ((1 - p.real s) * p.real s)) ^ 2 <
      ∫⁻ x, ‖g x * isWeight p q x‖ₑ ^ 2 ∂q := by
  intro g
  have hm : AEMeasurable g p := ((measurable_const.indicator hs).sub_const _).aemeasurable
  have hmass : (∫⁻ x, ‖g x‖ₑ ∂p) = 2 * ENNReal.ofReal ((1 - p.real s) * p.real s) := by
    rw [← lintegral_add_compl _ hs, two_mul]
    exact congrArg₂ (· + ·) (centeredIndicator_lintegral_event hs)
      (centeredIndicator_lintegral_compl hs)
  rw [← hmass]
  have hcover := (withDensity_absolutelyContinuous p (fun x ↦ ‖g x‖ₑ)).trans hpq
  refine lt_of_le_of_ne (sq_lintegral_le_lintegral_mul_isWeight_sq hcover) fun he ↦ hq ?_
  have h0 : (∫⁻ x, ‖g x‖ₑ ∂p) ≠ 0 := by
    rw [hmass]
    exact mul_ne_zero (by norm_num) (ENNReal.ofReal_pos.mpr (mul_pos (sub_pos.mpr hlt) hpos)).ne'
  have heq := (lintegral_mul_isWeight_sq_eq_iff hm hcover h0
    (by rw [hmass]; finiteness)).mp he.symm
  rw [← heq]
  exact optimalProposal_centeredIndicator_apply hs hpos hlt

end TauCeti
