/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.Analysis.Normed.Group.InvOneAdd
import TauCeti.MeasureTheory.Integral.Lebesgue.Div

/-!
# Almost everywhere equality from the integrals of two ratios

For positive real numbers `x` and `y`, `y / x + x / y` is at least `2`, with equality only for
`x = y`. So if, for a finite measure, the integral of `Y / X` is at most the measure of the set
where `X` is positive and finite, and the integral of `X / Y` is at most the measure of the set
where `Y` is positive and finite, then `X` and `Y` are equal almost everywhere.

## Main results

* `AEMeasurable.ae_eq_of_lintegral_div_le`: the almost everywhere equality, for functions with
  values in `[0, ∞]`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace AEMeasurable

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Let `X` and `Y` be almost everywhere measurable functions with values in `[0, ∞]`, for a finite
measure `μ`. If `∫⁻ Y / X ∂μ ≤ μ {X ≠ 0 ∧ X ≠ ∞}` and `∫⁻ X / Y ∂μ ≤ μ {Y ≠ 0 ∧ Y ≠ ∞}`, then `X`
and `Y` are equal almost everywhere. The first inequality is the condition for `X` to be a numeraire
for the logarithm, tested against `Y`. So a set of almost everywhere measurable functions has at
most one numeraire for the logarithm up to null sets. -/
theorem ae_eq_of_lintegral_div_le [IsFiniteMeasure μ] {X Y : Ω → ℝ≥0∞}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hXY : ∫⁻ ω, Y ω / X ω ∂μ ≤ μ {ω | X ω ≠ 0 ∧ X ω ≠ ∞})
    (hYX : ∫⁻ ω, X ω / Y ω ∂μ ≤ μ {ω | Y ω ≠ 0 ∧ Y ω ≠ ∞}) :
    X =ᵐ[μ] Y := by
  have h1 := hX.ae_eq_zero_imp_and_eq_top_imp_of_lintegral_div_mul_ne_top hY aemeasurable_const
    (by simpa using ne_top_of_le_ne_top (measure_ne_top _ _) hXY : ∫⁻ ω, Y ω / X ω * 1 ∂μ ≠ ∞)
  have h2 := hY.ae_eq_zero_imp_and_eq_top_imp_of_lintegral_div_mul_ne_top hX aemeasurable_const
    (by simpa using ne_top_of_le_ne_top (measure_ne_top _ _) hYX : ∫⁻ ω, X ω / Y ω * 1 ∂μ ≠ ∞)
  simp only [ne_eq, one_ne_zero, not_false_eq_true, forall_const] at h1 h2
  set T := {ω | X ω ≠ 0 ∧ X ω ≠ ∞} with hT_def
  have hT : NullMeasurableSet T μ :=
    (hX.nullMeasurable (measurableSet_singleton 0).compl).inter
      (hX.nullMeasurable (measurableSet_singleton ∞).compl)
  have hT_eq : μ {ω | Y ω ≠ 0 ∧ Y ω ≠ ∞} = μ T := by
    refine measure_congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [h1, h2] with ω h1 h2
    simp only [hT_def, mem_ofPred_eq]
    grind
  let d (ω : Ω) : ℝ≥0∞ := ‖(1 + X ω)⁻¹.toReal - (1 + Y ω)⁻¹.toReal‖ₑ ^ 2
  have h_dist : AEMeasurable d μ := by fun_prop
  have h_le : μ T + μ T + ∫⁻ ω, d ω ∂μ ≤ μ T + μ T := by
    calc μ T + μ T + ∫⁻ ω, d ω ∂μ
        = ∫⁻ ω, T.indicator 1 ω + T.indicator 1 ω + d ω ∂μ := by
          have hT_ind : AEMeasurable (T.indicator (1 : Ω → ℝ≥0∞)) μ :=
            aemeasurable_const.indicator₀ hT
          rw [lintegral_add_right' _ h_dist, lintegral_add_left' hT_ind,
            lintegral_indicator_one₀ hT]
      _ ≤ ∫⁻ ω, Y ω / X ω + X ω / Y ω ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [h1, h2] with ω h1 h2
          by_cases hω : X ω ≠ 0 ∧ X ω ≠ ∞
          · have := ENNReal.two_add_sq_eNorm_toReal_inv_one_add_sub_le hω.1 hω.2 (y := Y ω)
              (by grind) (by grind) 1 1
            simpa [d, hT_def, hω, one_add_one_eq_two] using this
          · have : X ω = Y ω := by grind
            have hωT : ω ∉ T := by simpa only [hT_def, mem_ofPred_eq] using hω
            simp [hωT, this, d]
      _ ≤ μ T + μ T := by
          refine (lintegral_add_left' (hY.div hX) _).trans_le ?_
          exact add_le_add hXY (hYX.trans_eq hT_eq)
  have h_zero : ∫⁻ ω, d ω ∂μ = 0 := by
    simpa using (ENNReal.add_le_add_iff_left (by finiteness)).1 (h_le.trans_eq (add_zero _).symm)
  filter_upwards [(lintegral_eq_zero_iff' h_dist).1 h_zero] with ω hω
  exact ENNReal.sq_eNorm_toReal_inv_one_add_sub_eq_zero.1 hω

end AEMeasurable
