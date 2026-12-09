/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Integrals on finite state spaces

Under a finite measure `μ`, the integral of `F ∘ Y` for a random variable `Y` with values in a
finite type is the finite sum `∑ b, μ (Y = b) • F b`. No integrability hypothesis is needed:
every function on a finite type is integrable against a finite measure.

Singleton-mass domination also compares integrals of nonnegative functions on a finite
space. This comparison permits arbitrary measures when the reference integral is integrable,
and the domination coefficient can be any real number.

## Main results

* `MeasureTheory.integral_comp_eq_sum_measureReal_preimage_singleton`.
* `MeasureTheory.Measure.integral_le_mul_integral_of_measureReal_le`.

The first statement is adapted from the lean-CKSD project (<https://github.com/bjbraams/lean-CKSD>),
file `CKSD/Bayes/Basic.lean`.
-/

public section

open MeasureTheory

namespace MeasureTheory

/-- The integral of a function of a random variable with finitely many values is the sum of its
values weighted by their probabilities. -/
theorem integral_comp_eq_sum_measureReal_preimage_singleton {Ω β E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Y : Ω → β}
    (hY : AEMeasurable Y μ) (F : β → E) :
    ∫ ω, F (Y ω) ∂μ = ∑ b, μ.real (Y ⁻¹' {b}) • F b := by
  rw [← integral_map hY StronglyMeasurable.of_discrete.aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  simp_rw [measureReal_def, Measure.map_apply_of_aemeasurable hY (measurableSet_singleton _)]

end MeasureTheory

namespace MeasureTheory.Measure

/-- Under absolute continuity, a singleton mass is bounded by the largest singleton-mass ratio
times the reference mass. The reference measure is finite; the source measure is arbitrary. -/
theorem measureReal_singleton_le_iSup_div_mul {S : Type*} [Finite S] [MeasurableSpace S]
    (μ ν : Measure S) [IsFiniteMeasure ν] (hμν : μ ≪ ν) (x : S) :
    μ.real {x} ≤ (⨆ z, μ.real {z} / ν.real {z}) * ν.real {x} := by
  by_cases hx : ν {x} = 0
  · simp [measureReal_def, hx, hμν hx]
  · exact (div_le_iff₀ (ENNReal.toReal_pos hx (measure_ne_top _ _))).mp
      (le_ciSup (f := fun z => μ.real {z} / ν.real {z}) (Set.finite_range _).bddAbove x)

/-- Singleton-mass domination compares integrals on a finite space. Nonnegativity is only
required almost everywhere for the measure on the right, and no sign condition on the
domination coefficient is needed. -/
theorem integral_le_mul_integral_of_measureReal_le {S : Type*} [Finite S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (μ ν : Measure S) {f : S → ℝ}
    {c : ℝ} (hν : Integrable f ν) (hf : 0 ≤ᵐ[ν] f)
    (h : ∀ x, μ.real {x} ≤ c * ν.real {x}) :
    ∫ x, f x ∂μ ≤ c * ∫ x, f x ∂ν := by
  let := Fintype.ofFinite S
  have hf' := ae_iff_of_countable.mp hf
  by_cases hμ : Integrable f μ
  · simp only [integral_fintype hμ, integral_fintype hν, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : ν {x} = 0
    · have hzero : μ.real {x} = 0 :=
        le_antisymm (by simpa [measureReal_def, hx] using h x) measureReal_nonneg
      simp [hzero, measureReal_def, hx]
    · simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (h x) (hf' x hx)
  · rw [integral_undef hμ]
    rcases le_or_gt 0 c with hc | hc
    · exact mul_nonneg hc (integral_nonneg_of_ae hf)
    · have hνzero (x : S) : ν.real {x} = 0 := by
        by_contra hx
        have hneg := mul_neg_of_neg_of_pos hc (measureReal_nonneg.lt_of_ne' hx)
        exact (not_lt_of_ge measureReal_nonneg) ((h x).trans_lt hneg)
      rw [integral_fintype hν]
      simp [hνzero]

end MeasureTheory.Measure
