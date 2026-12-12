/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Capacity
public import TauCeti.Probability.Distributions.Arcsine.LogPotential

/-!
# The logarithmic capacity of an interval

The arcsine law is the equilibrium measure of `[0, 1]` in the sense of logarithmic capacity:
every probability measure carried by `[0, 1]` has logarithmic energy
`I(μ) = ∫∫ log (1 / |x - y|) dμ(x) dμ(y)` at least `log 4`, and the arcsine law is the only one
with energy exactly `log 4`. Consequently the unit interval has logarithmic capacity
`exp (-log 4) = 1 / 4`, and by scaling the interval `[a, b]` has capacity `(b - a) / 4`, so that
`[-2, 2]`, the support of the standard semicircle law, has capacity `1`.

The energy here is the extended-real `MeasureTheory.ProbabilityMeasure.logarithmicEnergy`. By
`TauCeti.MeasureTheory.Measure.LogarithmicPotential.Capacity`, a measure carried by `[0, 1]` with
finite energy is atomless and has integrable logarithmic kernel, and its energy is then
`-∫∫ log |x - y|`, so the extremal property of the arcsine law in
`TauCeti.Probability.Distributions.Arcsine.LogPotential` applies.

## Main results

* `MeasureTheory.ProbabilityMeasure.log_four_le_logarithmicEnergy`: every probability measure
  carried by `[0, 1]` has energy at least `log 4`.
* `MeasureTheory.ProbabilityMeasure.logarithmicEnergy_eq_log_four_iff`: among them, only the
  arcsine law has energy `log 4`.
* `TauCeti.logarithmicCapacity_Icc_zero_one`: the unit interval has capacity `1 / 4`.
* `TauCeti.logarithmicCapacity_Icc`: the interval `[a, b]` has capacity `(b - a) / 4`.
* `TauCeti.logarithmicCapacity_Icc_neg_two_two`: the interval `[-2, 2]` has capacity `1`.
* `ProbabilityMeasure.exp_neg_logarithmicEnergy_eq_logarithmicCapacity_Icc_zero_one_iff`: the
  arcsine law is the unique equilibrium measure of `[0, 1]`.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, §2.6,
  the definition of capacity before Lemma 2.6.2.
* T. Ransford, *Potential Theory in the Complex Plane*, Cambridge University Press, 1995, §5.3.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory.ProbabilityMeasure

open TauCeti.Probability

/-- **The logarithmic energy on the unit interval is at least `log 4`.** Every probability measure
carried by `[0, 1]` has `log 4 ≤ ∫∫ log (1 / |x - y|) dμ(x) dμ(y)`. -/
theorem log_four_le_logarithmicEnergy (μ : ProbabilityMeasure ℝ)
    (hμ : ∀ᵐ x ∂μ.toMeasure, x ∈ Icc (0 : ℝ) 1) :
    (Real.log 4 : EReal) ≤ μ.logarithmicEnergy := by
  rcases eq_or_ne μ.logarithmicEnergy ⊤ with h | h
  · rw [h]
    exact le_top
  have := μ.nullSingletonClass_of_logarithmicEnergy_ne_top h
  have hint : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.toMeasure.prod μ.toMeasure) := by
    simpa only [toMeasure_prod, Real.dist_eq] using
      μ.integrable_log_dist_of_logarithmicEnergy_ne_top (Metric.isBounded_Icc 0 1) hμ h
  rw [μ.logarithmicEnergy_eq_neg_integral_log_abs_sub hint, EReal.coe_le_coe_iff]
  linarith [integral_log_abs_sub_prod_le_neg_log_four hμ hint]

/-- **The arcsine law is the unique minimizer of the logarithmic energy on `[0, 1]`.** Among
probability measures carried by `[0, 1]`, the arcsine law is the only one with logarithmic energy
`log 4`. -/
theorem logarithmicEnergy_eq_log_four_iff (μ : ProbabilityMeasure ℝ)
    (hμ : ∀ᵐ x ∂μ.toMeasure, x ∈ Icc (0 : ℝ) 1) :
    μ.logarithmicEnergy = Real.log 4 ↔ μ.toMeasure = arcsineMeasure := by
  constructor
  · intro h
    have hne : μ.logarithmicEnergy ≠ ⊤ := h ▸ EReal.coe_ne_top _
    have := μ.nullSingletonClass_of_logarithmicEnergy_ne_top hne
    rw [μ.logarithmicEnergy_eq_neg_integral_log_abs_sub (by
        simpa only [toMeasure_prod, Real.dist_eq] using
          μ.integrable_log_dist_of_logarithmicEnergy_ne_top (Metric.isBounded_Icc 0 1) hμ hne),
      EReal.coe_eq_coe_iff, neg_eq_iff_eq_neg] at h
    exact (integral_log_abs_sub_prod_eq_neg_log_four_iff hμ).mp h
  · intro h
    have : NullSingletonClass μ.toMeasure := h ▸ inferInstance
    rw [μ.logarithmicEnergy_eq_neg_integral_log_abs_sub
      (h ▸ integrable_log_abs_sub_prod_arcsineMeasure ae_mem_Icc_arcsineMeasure), h,
      integral_log_abs_sub_prod_arcsineMeasure, neg_neg]

end MeasureTheory.ProbabilityMeasure

namespace TauCeti

open TauCeti.Probability

/-- `exp (-log 4) = 1 / 4` in `ℝ≥0∞`. -/
private theorem exp_neg_log_four : EReal.exp (-(Real.log 4 : EReal)) = 4⁻¹ := by
  rw [← EReal.coe_neg, EReal.exp_coe, Real.exp_neg, Real.exp_log (by norm_num),
    ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

/-- **The unit interval has logarithmic capacity `1 / 4`.** -/
theorem logarithmicCapacity_Icc_zero_one : logarithmicCapacity (Icc (0 : ℝ) 1) = 4⁻¹ := by
  refine le_antisymm (logarithmicCapacity_le_iff.mpr fun μ K hKE _ hμ ↦ ?_) ?_
  · have hμ' : ∀ᵐ x ∂μ.toMeasure, x ∈ Icc (0 : ℝ) 1 :=
      (measure_eq_zero_iff_ae_notMem.mp hμ).mono fun _ hx ↦ hKE (not_not.mp hx)
    rw [← exp_neg_log_four]
    exact EReal.exp_monotone (EReal.neg_le_neg_iff.mpr (μ.log_four_le_logarithmicEnergy hμ'))
  · obtain ⟨μ, hμ⟩ : ∃ μ : ProbabilityMeasure ℝ, μ.toMeasure = arcsineMeasure :=
      ⟨⟨arcsineMeasure, inferInstance⟩, rfl⟩
    have hμI : ∀ᵐ x ∂μ.toMeasure, x ∈ Icc (0 : ℝ) 1 := hμ ▸ ae_mem_Icc_arcsineMeasure
    have hcompl : μ.toMeasure (Icc (0 : ℝ) 1)ᶜ = 0 :=
      measure_eq_zero_iff_ae_notMem.mpr (hμI.mono fun _ ↦ notMem_compl_iff.mpr)
    refine le_of_eq_of_le ?_
      (exp_neg_logarithmicEnergy_le_logarithmicCapacity subset_rfl isCompact_Icc hcompl)
    rw [(μ.logarithmicEnergy_eq_log_four_iff hμI).mpr hμ, exp_neg_log_four]

/-- **The interval `[a, b]` has logarithmic capacity `(b - a) / 4`.** For `b ≤ a` both sides
vanish. -/
@[simp]
theorem logarithmicCapacity_Icc (a b : ℝ) :
    logarithmicCapacity (Icc a b) = ENNReal.ofReal ((b - a) / 4) := by
  rw [logarithmicCapacity_Icc_eq_mul, logarithmicCapacity_Icc_zero_one,
    ENNReal.ofReal_div_of_pos (by norm_num), div_eq_mul_inv, ENNReal.ofReal_ofNat]

/-- **The interval `[-2, 2]` has logarithmic capacity `1`.** It is the support of the standard
semicircle law. -/
theorem logarithmicCapacity_Icc_neg_two_two : logarithmicCapacity (Icc (-2 : ℝ) 2) = 1 := by
  rw [logarithmicCapacity_Icc]
  norm_num

end TauCeti

namespace MeasureTheory.ProbabilityMeasure

open TauCeti.Probability

/-- **The arcsine law is the equilibrium measure of `[0, 1]`.** Among probability measures carried
by `[0, 1]`, the arcsine law is the only one attaining the capacity: `exp (-I(μ)) = cap [0, 1]`
exactly when `μ` is the arcsine law. -/
theorem exp_neg_logarithmicEnergy_eq_logarithmicCapacity_Icc_zero_one_iff
    (μ : ProbabilityMeasure ℝ) (hμ : ∀ᵐ x ∂μ.toMeasure, x ∈ Icc (0 : ℝ) 1) :
    EReal.exp (-μ.logarithmicEnergy) = TauCeti.logarithmicCapacity (Icc (0 : ℝ) 1) ↔
      μ.toMeasure = arcsineMeasure := by
  rw [← μ.logarithmicEnergy_eq_log_four_iff hμ, TauCeti.logarithmicCapacity_Icc_zero_one,
    ← TauCeti.exp_neg_log_four, EReal.exp_strictMono.injective.eq_iff, neg_inj]

end MeasureTheory.ProbabilityMeasure
