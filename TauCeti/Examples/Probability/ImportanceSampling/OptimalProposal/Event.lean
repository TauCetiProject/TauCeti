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

## References

* Art B. Owen, *Monte Carlo theory, methods and examples*, Chapter 9, Example 9.4, p. 10,
  after T. Hesterberg (1988).
-/

public section

open MeasureTheory Measure
open scoped ENNReal

namespace TauCeti.Examples

variable {α : Type*} [MeasurableSpace α] {p : Measure α} [IsProbabilityMeasure p] {s : Set α}

/-- Absolute first moment of the centered indicator on the event itself. -/
private theorem setLIntegral_enorm_indicator_sub_measureReal (hs : MeasurableSet s) :
    (∫⁻ x in s, ‖s.indicator (fun _ ↦ (1 : ℝ)) x - p.real s‖ₑ ∂p) =
      ENNReal.ofReal ((1 - p.real s) * p.real s) := by
  have h := measureReal_le_one (μ := p) (s := s)
  have he : (∫⁻ x in s, ‖s.indicator (fun _ ↦ (1 : ℝ)) x - p.real s‖ₑ ∂p) =
      ∫⁻ _ in s, ‖1 - p.real s‖ₑ ∂p := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [Set.indicator_of_mem hx]
  simp only [he, lintegral_const, Measure.restrict_apply_univ,
    Real.eNorm_eq_ofReal (sub_nonneg.mpr h), ENNReal.ofReal_mul (sub_nonneg.mpr h),
    ofReal_measureReal (measure_ne_top p s)]

private theorem setLIntegral_compl_enorm_indicator_sub_measureReal (hs : MeasurableSet s) :
    (∫⁻ x in sᶜ, ‖s.indicator (fun _ ↦ (1 : ℝ)) x - p.real s‖ₑ ∂p) =
      ENNReal.ofReal ((1 - p.real s) * p.real s) := by
  have he : (∫⁻ x in sᶜ, ‖s.indicator (fun _ ↦ (1 : ℝ)) x - p.real s‖ₑ ∂p) =
      ∫⁻ _ in sᶜ, ‖-(p.real s)‖ₑ ∂p := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hs.compl] with x hx
    rw [Set.indicator_of_notMem hx, zero_sub]
  have hcompl : p sᶜ = ENNReal.ofReal (1 - p.real s) := by
    rw [← probReal_compl_eq_one_sub hs, ofReal_measureReal]
  simp only [he, lintegral_const, Measure.restrict_apply_univ, eNorm_neg,
    Real.eNorm_eq_ofReal measureReal_nonneg, ENNReal.ofReal_mul (sub_nonneg.mpr measureReal_le_one),
    ofReal_measureReal (measure_ne_top p s), hcompl, mul_comm (G := ℝ≥0∞)]

private theorem lintegral_enorm_indicator_sub_measureReal (hs : MeasurableSet s) :
    (∫⁻ x, ‖s.indicator (fun _ ↦ (1 : ℝ)) x - p.real s‖ₑ ∂p) =
      2 * ENNReal.ofReal ((1 - p.real s) * p.real s) := by
  rw [← lintegral_add_compl _ hs, two_mul, setLIntegral_enorm_indicator_sub_measureReal hs,
    setLIntegral_compl_enorm_indicator_sub_measureReal hs]

/-- For a nontrivial event, the optimal proposal for self-normalized estimation of its
probability assigns the event mass `1/2`. -/
theorem optimalProposal_indicator_sub_measureReal_apply (hs : MeasurableSet s)
    (hpos : 0 < p.real s) (hlt : p.real s < 1) :
    optimalProposal p (fun x ↦ s.indicator (fun _ ↦ (1 : ℝ)) x - p.real s) s = 1 / 2 := by
  rw [optimalProposal_apply _ _ hs, lintegral_enorm_indicator_sub_measureReal hs,
    setLIntegral_enorm_indicator_sub_measureReal hs]
  set a := ENNReal.ofReal ((1 - p.real s) * p.real s)
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos (sub_pos.mpr hlt) hpos)).ne'
  have ht : a ≠ ∞ := ENNReal.ofReal_ne_top
  simp only [ENNReal.mul_inv (a := 2) (b := a) (Or.inr ht) (Or.inr ha), mul_assoc,
    ENNReal.inv_mul_cancel ha ht, mul_one, one_div]

/-- For an event of probability μ, the optimal importance-weighted centered second moment
is the square of twice μ(1-μ), including the degenerate events. -/
theorem lintegral_indicator_sub_measureReal_mul_isWeight_optimalProposal_sq (hs : MeasurableSet s) :
    let g := fun x ↦ s.indicator (fun _ ↦ (1 : ℝ)) x - p.real s
    (∫⁻ x, ‖g x * isWeight p (optimalProposal p g) x‖ₑ ^ 2 ∂optimalProposal p g) =
      (2 * ENNReal.ofReal ((1 - p.real s) * p.real s)) ^ 2 := by
  intro g
  have hm : AEMeasurable g p := ((measurable_const.indicator hs).sub_const _).aemeasurable
  have hmass := lintegral_enorm_indicator_sub_measureReal (p := p) hs
  simp only [g] at hm ⊢
  rw [lintegral_mul_isWeight_optimalProposal_sq hm (by rw [hmass]; finiteness), hmass]

end TauCeti.Examples
