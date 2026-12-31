/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.MeasureTheory.Integral.LayerCake.Threshold
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Comparing `Lᵖ` seminorms through tails

If the tails of `f` are dominated by `C` times the tails of `g`, that is
`μ {t < ‖f‖} ≤ C ν {t < ‖g‖}` for every `t ≥ 0`, then `‖f‖ₚ ≤ C ^ (1 / p) ‖g‖ₚ` for every
exponent `p`, where `1 / p` is read as `p.toReal⁻¹`. For `0 < p < ∞` this is the case `a = 0`,
`t₀ = 0` of `TauCeti.lintegral_rpow_le_add_of_measure_lt_le_rpow_mul`, which integrates the tails.
For `p = ∞` the factor is `1`, and the bound follows from the tail comparison at the essential
supremum of `g`. The two functions may live on different measure spaces and take values in different
spaces.

Under probability measures the tail comparison itself follows from the reverse comparison of the
probabilities of closed balls, by `AEMeasurable.measure_lt_norm_le_of_measure_norm_le_le`.
-/

public section

open MeasureTheory
open scoped ENNReal

variable {α β E F : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
  {ν : Measure β}

/-- **Small-ball domination gives tail domination.** Under probability measures, if `‖g‖ ≤ t` is
at most as likely as `‖f‖ ≤ t`, then `t < ‖f‖` is at most as likely as `t < ‖g‖`. No measurability
of `g` is needed, and only the norm of `f` needs to be a.e. measurable. -/
theorem AEMeasurable.measure_lt_norm_le_of_measure_norm_le_le [Norm E] [Norm F]
    {f : α → E} {g : β → F}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hf : AEMeasurable (fun x ↦ ‖f x‖) μ) {t : ℝ} (h : ν {x | ‖g x‖ ≤ t} ≤ μ {x | ‖f x‖ ≤ t}) :
    μ {x | t < ‖f x‖} ≤ ν {x | t < ‖g x‖} := by
  have hm : NullMeasurableSet {x | ‖f x‖ ≤ t} μ :=
    hf.nullMeasurableSet_preimage measurableSet_Iic
  have hle := (tsub_le_tsub_left h 1).trans (by
    simpa only [compl_compl] using Measure.one_sub_measure_compl_le ν {x | ‖g x‖ ≤ t}ᶜ)
  rw [← prob_compl_eq_one_sub₀ hm] at hle
  simpa only [Set.compl_ofPred, not_le] using hle

namespace TauCeti

variable [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {f : α → E} {g : β → F}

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
  have hint : ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ ≤ C * ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂ν := by
    have hmain := lintegral_rpow_le_add_of_measure_lt_le_rpow_mul (n := μ) (m := ν)
      (f := (‖f ·‖ₑ)) (g := (‖g ·‖ₑ)) hg.eNorm (a := 0) (δ := p.toReal) hr.le (by simpa using hr)
      (A := C) (c := 1) (t₀ := 0) fun t ht _ ↦ by
        simpa [ENNReal.rpow_zero, one_mul, ← ofReal_norm, ← ENNReal.coe_nnreal_eq t,
          ENNReal.ofReal_coe_nnreal] using h t (by positivity)
    simpa [ENNReal.zero_rpow_of_pos hr, div_self hr.ne', ENNReal.ofReal_one] using hmain
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hg, one_div,
    ← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr.le)]
  gcongr

end TauCeti
