/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Integration
public import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Coordinate products of Rademacher variables

`HasLaw.integrable_mul_of_hasLaw_rademacherMeasure` gives integrability without independence.
`HasLaw.integral_mul_self_eq_one_of_hasLaw_rademacherMeasure` computes the second moment,
and `HasLaw.integral_mul_eq_zero_of_hasLaw_rademacherMeasure` computes the independent mixed moment.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace ProbabilityTheory.HasLaw

/-- The product of two variables with law `rademacherMeasure` is integrable,
even when the two variables are dependent. -/
theorem integrable_mul_of_hasLaw_rademacherMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : Ω → ℝ}
    (hX : HasLaw X rademacherMeasure μ) (hY : HasLaw Y rademacherMeasure μ) :
    Integrable (fun ω ↦ X ω * Y ω) μ := by
  let : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  refine ⟨(hX.aemeasurable.mul hY.aemeasurable).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := 1) ?_⟩
  filter_upwards [ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hX.map_eq,
    ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hY.map_eq] with ω hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy]

/-- The second moment of a variable with law `rademacherMeasure` is one. -/
theorem integral_mul_self_eq_one_of_hasLaw_rademacherMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : HasLaw X rademacherMeasure μ) :
    (∫ ω, X ω * X ω ∂μ) = 1 := by
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) rademacherMeasure :=
    integrable_pow_rademacherMeasure 2
  have hone : (∫ x : ℝ, x ^ 2 ∂rademacherMeasure) = 1 := by
    rw [integral_pow_rademacherMeasure, ite_eq_left (by decide : Even (2 : ℕ))]
  simpa only [Function.comp_def, pow_two] using
    (hX.integral_comp hsq.aestronglyMeasurable).trans hone

/-- Independent variables with law `rademacherMeasure` have zero mixed moment. -/
theorem integral_mul_eq_zero_of_hasLaw_rademacherMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : Ω → ℝ} (hX : HasLaw X rademacherMeasure μ)
    (hY : HasLaw Y rademacherMeasure μ) (hXY : X ⟂ᵢ[μ] Y) :
    (∫ ω, X ω * Y ω ∂μ) = 0 := by
  rw [hXY.integral_fun_mul_eq_mul_integral hX.aemeasurable.aestronglyMeasurable
    hY.aemeasurable.aestronglyMeasurable, hX.integral_eq, integral_id_rademacherMeasure,
    zero_mul]

end ProbabilityTheory.HasLaw
