/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.GeneralizedPareto.Basic
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.GeneralizedPareto.Relations
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Exponential integrability of generalized Pareto laws

At positive scale `s`, the exact exponential-integrability domain is the nonpositive
half-line for positive shape, `Iio s⁻¹` for zero shape, and all of `ℝ` for negative shape.
Thus positive shape has no positive exponential moment, including when its mean exists;
negative shape has every exponential moment because its support is bounded.

The corresponding `ProbabilityTheory.HasLaw` declarations give the pointwise integrability
criterion and exact domain for arbitrary random variables with a generalized Pareto law.

## References

* S. Coles, *An Introduction to Statistical Modeling of Extreme Values*, Springer (2001),
  Chapter 4.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.Probability

/-- The exact domain of exponential integrability of a positive-scale generalized Pareto law.
The positive-shape boundary includes zero; the zero-shape exponential boundary is excluded. -/
@[simp]
theorem integrableExpSet_id_generalizedParetoMeasure {s ξ : ℝ} (hs : 0 < s) :
    integrableExpSet id (generalizedParetoMeasure s ξ) =
      if 0 < ξ then Iic 0 else if ξ = 0 then Iio s⁻¹ else univ := by
  let _ := isProbabilityMeasure_generalizedParetoMeasure hs ξ
  have hpos := ae_pos_and_one_add_mul_div_pos_generalizedParetoMeasure s ξ
  by_cases hξ : 0 < ξ
  · simp only [hξ, ↓reduceIte]
    simpa only [one_mul, map_add_generalizedParetoMeasure_eq_paretoMeasure hs hξ,
      integrableExpSet_id_paretoMeasure (div_pos hs hξ) (one_div_pos.mpr hξ),
      preimage_id'] using
        (integrableExpSet_id_map_affine
          (μ := generalizedParetoMeasure s ξ) (a := s / ξ) (b := 1)).symm
  · simp only [hξ, ↓reduceIte]
    by_cases hzero : ξ = 0
    · simp [hzero, generalizedParetoMeasure_zero,
        integrableExpSet_id_expMeasure (inv_pos.mpr hs)]
    · simp only [hzero, ↓reduceIte]
      have hneg : ξ < 0 := lt_of_le_of_ne (le_of_not_gt hξ) hzero
      apply Set.eq_univ_of_forall
      intro t
      apply integrable_exp_mul_of_mem_Icc (a := 0) (b := -s / ξ)
        measurable_id.aemeasurable
      filter_upwards [hpos] with x hx
      refine ⟨hx.1.le, ?_⟩
      apply (le_div_iff_of_neg hneg).2
      have hdiv : -1 < ξ * x / s := by linarith [hx.2]
      have hmul : -s < ξ * x := by
        have := (lt_div_iff₀ hs).1 hdiv
        linarith
      simpa only [id_eq, mul_comm] using hmul.le

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

open MeasureTheory TauCeti.Probability

variable {s ξ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- A positive-scale generalized Pareto random variable has an exponential moment at `t` exactly
when `t` belongs to the shape-dependent domain. -/
theorem integrable_exp_mul_generalizedParetoMeasure_iff
    (hX : HasLaw X (generalizedParetoMeasure s ξ) P) (hs : 0 < s) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) P ↔
      t ∈ if 0 < ξ then Set.Iic 0 else if ξ = 0 then Set.Iio s⁻¹ else Set.univ := by
  have hmem := Set.ext_iff.mp
    (TauCeti.Probability.integrableExpSet_id_generalizedParetoMeasure
      (s := s) (ξ := ξ) hs) t
  have hmeasure :
      Integrable (fun x : ℝ ↦ Real.exp (t * x)) (generalizedParetoMeasure s ξ) ↔
        t ∈ if 0 < ξ then Set.Iic 0 else if ξ = 0 then Set.Iio s⁻¹ else Set.univ := by
    simpa only [integrableExpSet, Set.mem_ofPred_eq, id_eq] using hmem
  simpa only [Function.comp_def] using
    (hX.integrable_comp_iff (f := fun x : ℝ ↦ Real.exp (t * x)) (by fun_prop)).trans hmeasure

/-- The exact exponential-integrability domain of a positive-scale generalized Pareto random
variable is the nonpositive half-line for positive shape, the interval below `s⁻¹` at zero
shape, and the whole line for negative shape. -/
theorem integrableExpSet_generalizedParetoMeasure
    (hX : HasLaw X (generalizedParetoMeasure s ξ) P) (hs : 0 < s) :
    integrableExpSet X P =
      if 0 < ξ then Set.Iic 0 else if ξ = 0 then Set.Iio s⁻¹ else Set.univ := by
  rw [hX.integrableExpSet_eq,
    TauCeti.Probability.integrableExpSet_id_generalizedParetoMeasure hs]

end ProbabilityTheory.HasLaw
