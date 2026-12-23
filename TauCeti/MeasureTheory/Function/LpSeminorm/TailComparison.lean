/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Comparing `Lᵖ` seminorms through tails

If the tails of `f` are dominated by `C` times the tails of `g`, that is
`μ {t < ‖f‖} ≤ C ν {t < ‖g‖}` for every `t ≥ 0`, then `‖f‖ₚ ≤ C ^ (1 / p) ‖g‖ₚ` for every
exponent `p`, where `1 / p` is read as `p.toReal⁻¹`. For `0 < p < ∞` this integrates the tails
against `p tᵖ⁻¹` (the layer-cake formula `lintegral_rpow_eq_lintegral_meas_lt_mul`). For `p = ∞`
the factor is `1`, and the bound follows from the tail comparison at the essential supremum of
`g`. The two functions may live on different measure spaces and take values in different spaces.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {α β E F : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
  {ν : Measure β} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {f : α → E} {g : β → F}

/-- **Tail domination gives moment domination.** If `μ {t < ‖f‖} ≤ C ν {t < ‖g‖}` for every
`t ≥ 0`, then `‖f‖ₚ ≤ C ^ (1 / p) ‖g‖ₚ` for every exponent `p`, where `1 / p` is read as
`p.toReal⁻¹`, so that the factor is `1` for `p = ∞`. -/
theorem eLpNorm_le_rpow_inv_mul_of_measure_lt_le (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g ν) {C : ℝ≥0∞}
    (h : ∀ t : ℝ, 0 ≤ t → μ {x | t < ‖f x‖} ≤ C * ν {x | t < ‖g x‖}) (p : ℝ≥0∞) :
    eLpNorm f p μ ≤ C ^ p.toReal⁻¹ * eLpNorm g p ν := by
  rcases eq_or_ne p 0 with rfl | hp₀
  · simp [eLpNorm_exponent_zero hf, eLpNorm_exponent_zero hg]
  rcases eq_or_ne p ∞ with rfl | hp
  · -- The essential supremum `D` of `‖g‖` bounds `‖f‖` almost everywhere.
    rw [eLpNorm_exponent_top hf, eLpNorm_exponent_top hg, ENNReal.toReal_top, inv_zero,
      ENNReal.rpow_zero, one_mul]
    set D := eLpNormEssSup g ν
    rcases eq_or_ne D ∞ with hD | hD
    · exact hD ▸ le_top
    have hnull : ν {x | D.toReal < ‖g x‖} = 0 :=
      measure_eq_zero_iff_ae_notMem.2 <| ae_le_eLpNormEssSup.mono fun x hx ↦ by
        rwa [Set.mem_ofPred_eq, not_lt, ← ENNReal.ofReal_le_iff_le_toReal hD, ofReal_norm]
    have hnull' : μ {x | D.toReal < ‖f x‖} = 0 :=
      le_antisymm ((h _ ENNReal.toReal_nonneg).trans_eq (by rw [hnull, mul_zero])) zero_le
    refine eLpNormEssSup_le_of_ae_eNorm_bound <|
      (measure_eq_zero_iff_ae_notMem.1 hnull').mono fun x hx ↦ ?_
    rwa [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hD, ← not_lt]
  have hr := ENNReal.toReal_pos hp₀ hp
  have htail : Measurable fun t : ℝ ↦
      ν {x | t < ‖g x‖} * ENNReal.ofReal (t ^ (p.toReal - 1)) :=
    (Antitone.measurable fun s t hst ↦ measure_mono fun x hx ↦ hst.trans_lt hx).mul
      (measurable_id.pow_const _).ennreal_ofReal
  have hint : ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ ≤ C * ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂ν := by
    simp_rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le]
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul _ (Filter.Eventually.of_forall
        fun _ ↦ norm_nonneg _) hf.norm.aemeasurable hr,
      lintegral_rpow_eq_lintegral_meas_lt_mul _ (Filter.Eventually.of_forall
        fun _ ↦ norm_nonneg _) hg.norm.aemeasurable hr, mul_left_comm,
      ← lintegral_const_mul _ htail]
    refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
    rw [← mul_assoc]
    exact mul_le_mul' (h t ht.le) le_rfl
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hg, one_div,
    ← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr.le)]
  gcongr

end TauCeti
