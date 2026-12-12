/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.ImportanceSampling.OptimalProposal

/-!
# Importance sampling for an event probability

For an event of target probability μ, the optimal proposal for its centered indicator assigns
half its probability to the event regardless of μ ∈ (0, 1). Its weighted second moment is
the square of 2μ(1-μ), including when μ is zero or one.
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

private theorem centeredIndicator_lintegral (hs : MeasurableSet s) :
    (∫⁻ x, ‖s.indicator (fun _ ↦ (1 : ℝ)) x - p.real s‖ₑ ∂p) =
      2 * ENNReal.ofReal ((1 - p.real s) * p.real s) := by
  rw [← lintegral_add_compl _ hs, two_mul, centeredIndicator_lintegral_event hs,
    centeredIndicator_lintegral_compl hs]

/-- A nontrivial event and its complement receive exactly equal mass under the
optimal proposal for self-normalized estimation of the event probability. -/
theorem optimalProposal_centeredIndicator_apply (hs : MeasurableSet s)
    (hpos : 0 < p.real s) (hlt : p.real s < 1) :
    optimalProposal p (fun x ↦ s.indicator (fun _ ↦ (1 : ℝ)) x - p.real s) s = 1 / 2 := by
  rw [optimalProposal_apply _ _ hs, centeredIndicator_lintegral hs,
    centeredIndicator_lintegral_event hs]
  let a := ENNReal.ofReal ((1 - p.real s) * p.real s)
  change (2 * a)⁻¹ * a = 1 / 2
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos (sub_pos.mpr hlt) hpos)).ne'
  have ht : a ≠ ∞ := ENNReal.ofReal_ne_top
  rw [ENNReal.mul_inv (by norm_num) (by simp), mul_assoc,
    ENNReal.inv_mul_cancel ha ht, mul_one, one_div]

/-- For an event of probability μ, the optimal importance-weighted centered second moment
is the square of twice μ(1-μ), including the degenerate events. -/
theorem lintegral_centeredIndicator_mul_isWeight_optimalProposal_sq (hs : MeasurableSet s) :
    let g := fun x ↦ s.indicator (fun _ ↦ (1 : ℝ)) x - p.real s
    (∫⁻ x, ‖g x * isWeight p (optimalProposal p g) x‖ₑ ^ 2 ∂optimalProposal p g) =
      (2 * ENNReal.ofReal ((1 - p.real s) * p.real s)) ^ 2 := by
  intro g
  have hm : AEMeasurable g p := ((measurable_const.indicator hs).sub_const _).aemeasurable
  have hmass := centeredIndicator_lintegral (p := p) hs
  change (∫⁻ x, ‖g x‖ₑ ∂p) = _ at hmass
  rw [lintegral_mul_isWeight_optimalProposal_sq hm (by rw [hmass]; finiteness), hmass]

end TauCeti
