/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import TauCeti.Analysis.Normed.Group.InvOneAdd
import TauCeti.MeasureTheory.Integral.Lebesgue.Div

/-!
# Almost everywhere equality from the integrals of two ratios

For positive real numbers `x` and `y`, `y / x + x / y` is at least `2`, with equality only for
`x = y`. So let `X` and `Y` be almost everywhere measurable functions with values in `[0, ∞]`, for a
finite measure. If the integral of `Y / X` is at most the measure of the set where `X` is positive
and finite, and the integral of `X / Y` is at most the measure of the set where `Y` is positive and
finite, then `X` and `Y` are equal almost everywhere.

## Main results

* `AEMeasurable.ae_eq_of_lintegral_div_le`: the almost everywhere equality, for almost everywhere
  measurable functions with values in `[0, ∞]` and a finite measure.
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
  have hXY_top := ne_top_of_le_ne_top (measure_ne_top _ _) hXY
  have hYX_top := ne_top_of_le_ne_top (measure_ne_top _ _) hYX
  set T := {ω | X ω ≠ 0 ∧ X ω ≠ ∞} with hT_def
  have hT : NullMeasurableSet T μ :=
    (hX.nullMeasurable (measurableSet_singleton 0).compl).inter
      (hX.nullMeasurable (measurableSet_singleton ∞).compl)
  -- `X` is positive and finite where `Y` is, and the two functions are equal elsewhere
  have h_ae : ∀ᵐ ω ∂μ, (ω ∈ T ↔ Y ω ≠ 0 ∧ Y ω ≠ ∞) ∧ (ω ∉ T → X ω = Y ω) := by
    filter_upwards [(hY.div hX).ae_eq_zero_imp_eq_zero_of_lintegral_div_ne_top hXY_top,
      (hY.div hX).ae_eq_top_imp_eq_top_of_lintegral_div_ne_top hXY_top,
      (hX.div hY).ae_eq_zero_imp_eq_zero_of_lintegral_div_ne_top hYX_top,
      (hX.div hY).ae_eq_top_imp_eq_top_of_lintegral_div_ne_top hYX_top] with ω h1 h2 h3 h4
    simp only [hT_def, mem_ofPred_eq]
    grind
  have hT_eq : μ {ω | Y ω ≠ 0 ∧ Y ω ≠ ∞} = μ T :=
    measure_congr <| eventuallyEqSet_iff.2 <| h_ae.mono fun ω hω ↦ hω.1.symm
  -- on `T`, the integral of the squared distance vanishes
  have h_zero : ∫⁻ ω in T, ‖(1 + X ω)⁻¹.toReal - (1 + Y ω)⁻¹.toReal‖ₑ ^ 2 ∂μ = 0 := by
    have h := lintegral_sq_eNorm_toReal_inv_one_add_sub_le
      (μ := μ.restrict T) (a := 1) (b := 1) hX.restrict hY.restrict aemeasurable_const
      aemeasurable_const (ae_restrict_mem₀ hT)
      (by simpa using (setLIntegral_le_lintegral T _).trans hXY)
      (by simpa using (setLIntegral_le_lintegral T _).trans (hYX.trans_eq hT_eq))
    simpa using h
  have h_dist : AEMeasurable
      (fun ω ↦ ‖(1 + X ω)⁻¹.toReal - (1 + Y ω)⁻¹.toReal‖ₑ ^ 2) (μ.restrict T) := by
    have := hX.restrict (s := T)
    have := hY.restrict (s := T)
    fun_prop
  filter_upwards [(ae_restrict_iff'₀ hT).1 ((lintegral_eq_zero_iff' h_dist).1 h_zero), h_ae]
    with ω h_zero h_ae
  by_cases hω : ω ∈ T
  · exact ENNReal.sq_eNorm_toReal_inv_one_add_sub_eq_zero.1 (h_zero hω)
  · exact h_ae.2 hω

end AEMeasurable
