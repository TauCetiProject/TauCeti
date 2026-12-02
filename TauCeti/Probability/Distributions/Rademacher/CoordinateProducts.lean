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
`integral_mul_of_hasLaw_rademacherMeasure` computes the coordinate-product moments
of a pairwise independent family using the moments of `rademacherMeasure`.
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

end ProbabilityTheory.HasLaw

namespace TauCeti.Probability

/-- Products of pairwise independent coordinates with law `rademacherMeasure` have
integral one on the diagonal and zero off the diagonal. -/
theorem integral_mul_of_hasLaw_rademacherMeasure {Ω ι : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] {μ : Measure Ω} {z : Ω → ι → ℝ}
    (hz : ∀ i, HasLaw (fun ω ↦ z ω i) rademacherMeasure μ)
    (hindep : Pairwise fun i j ↦ (fun ω ↦ z ω i) ⟂ᵢ[μ] (fun ω ↦ z ω j))
    (i j : ι) : (∫ ω, z ω i * z ω j ∂μ) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    have hsq : Integrable (fun x : ℝ ↦ x ^ 2) rademacherMeasure :=
      integrable_pow_rademacherMeasure 2
    have hone : (∫ x : ℝ, x ^ 2 ∂rademacherMeasure) = 1 := by
      rw [integral_pow_rademacherMeasure, ite_eq_left (by decide : Even (2 : ℕ))]
    simpa only [Function.comp_def, pow_two, eq_self, ite_true] using
      ((hz i).integral_comp hsq.aestronglyMeasurable).trans hone
  · rw [(hindep hij).integral_fun_mul_eq_mul_integral
      (hz i).aemeasurable.aestronglyMeasurable (hz j).aemeasurable.aestronglyMeasurable,
      (hz i).integral_eq, integral_id_rademacherMeasure, zero_mul, ite_eq_right hij]

end TauCeti.Probability
