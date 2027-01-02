/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Analysis.Normed.Module.RademacherSum.Kahane
public import TauCeti.Probability.Distributions.Rademacher.Realization
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Data.ENNReal.Mul
import TauCeti.Probability.Process.JohnNirenberg.UnitSum

/-!
# Changing the random moment of type and cotype constants

The moment transport of `Basic.lean` moves optimal type and cotype constants along a
uniform comparison of random moments, in opposite directions. For real signs, Kahane's
inequality therefore compares any two positive finite random moments, without changing the
sequence exponent. Finiteness of the uniform type or cotype constant is independent of that
moment. For any unit probability law, finiteness of the type constant at a nonzero moment,
even infinity, implies finiteness at every finite moment.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 54–56.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

/-- For a unit probability law, finiteness of the type constant at any nonzero moment
implies finiteness at every finite moment, with the same sequence exponent. -/
theorem tau_lt_top_of_isUnitLaw_of_tau_lt_top {𝕜 E : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {ν : Measure 𝕜}
    [IsProbabilityMeasure ν] {p s t : ℝ≥0∞} (hν : ν.IsUnitLaw) (hs : s ≠ 0)
    (ht : t ≠ ∞) (hT : tau E ν p s < ∞) : tau E ν p t < ∞ := by
  rcases le_or_gt t s with h | h
  · exact (tau_mono_moment h).trans_lt hT
  have hs' : s ≠ ∞ := (h.trans_le le_top).ne
  rw [← ENNReal.ofReal_toReal ht]
  refine (tau_le_mul_of_lawNorm_le fun _ x ↦
    hν.lawNorm_le_LpAddConst_mul_johnNirenbergFactor_mul
      (ENNReal.toReal_pos (pos_of_gt h).ne' ht) (ENNReal.toReal_pos hs hs') x).trans_lt ?_
  rw [ENNReal.ofReal_toReal hs']
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top _)
    ENNReal.ofReal_lt_top) hT

section Rademacher

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p q : ℝ≥0∞} {r s : ℝ} {n : ℕ}

/-- Kahane's multiplier bounds the cost of increasing or decreasing a positive finite
random moment in a fixed-length real-sign type constant. -/
theorem typeAt_rademacherMeasure_le_kahaneConst_mul (hr : 0 < r) (hs : 0 < s) :
    typeAt E rademacherMeasure p (.ofReal s) n ≤
      (kahaneConst r s : ℝ≥0∞) * typeAt E rademacherMeasure p (.ofReal r) n := by
  apply typeAt_le_mul_of_lawNorm_le
  intro x
  rw [lawNorm_rademacherMeasure hr, lawNorm_rademacherMeasure hs]
  exact (ENNReal.ofReal_le_coe_mul_ofReal_iff (rademacherMoment_nonneg _ _)).mpr
    (rademacherMoment_le_kahaneConst_mul hr hs x)

/-- Kahane's multiplier bounds the reverse cost of changing the positive finite
random moment in a fixed-length real-sign cotype constant. -/
theorem cotypeAt_rademacherMeasure_le_kahaneConst_mul (hr : 0 < r) (hs : 0 < s) :
    cotypeAt E rademacherMeasure q (.ofReal r) n ≤
      (kahaneConst r s : ℝ≥0∞) * cotypeAt E rademacherMeasure q (.ofReal s) n := by
  apply cotypeAt_le_mul_of_lawNorm_le
    (by exact_mod_cast kahaneConst_ne_zero r s) ENNReal.coe_ne_top
  intro x
  rw [lawNorm_rademacherMeasure hr, lawNorm_rademacherMeasure hs]
  exact (ENNReal.ofReal_le_coe_mul_ofReal_iff (rademacherMoment_nonneg _ _)).mpr
    (rademacherMoment_le_kahaneConst_mul hr hs x)

/-- Changing a positive finite random moment in the uniform real-sign type constant
costs at most Kahane's multiplier. The sequence exponent is unchanged. -/
theorem tau_rademacherMeasure_le_kahaneConst_mul (hr : 0 < r) (hs : 0 < s) :
    tau E rademacherMeasure p (.ofReal s) ≤
      (kahaneConst r s : ℝ≥0∞) * tau E rademacherMeasure p (.ofReal r) := by
  rw [tau_def]
  exact iSup_le fun n ↦ (typeAt_rademacherMeasure_le_kahaneConst_mul hr hs).trans
    (mul_le_mul' le_rfl (typeAt_le_tau n))

/-- Changing a positive finite random moment in the uniform real-sign cotype constant
costs at most the reverse Kahane multiplier. The sequence exponent is unchanged. -/
theorem cot_rademacherMeasure_le_kahaneConst_mul (hr : 0 < r) (hs : 0 < s) :
    cot E rademacherMeasure q (.ofReal r) ≤
      (kahaneConst r s : ℝ≥0∞) * cot E rademacherMeasure q (.ofReal s) := by
  rw [cot_def]
  exact iSup_le fun n ↦ (cotypeAt_rademacherMeasure_le_kahaneConst_mul hr hs).trans
    (mul_le_mul' le_rfl (cotypeAt_le_cot n))

/-- Finiteness of real-sign type at a fixed sequence exponent is independent of the
positive finite random moment, including random moments below one. -/
theorem tau_rademacherMeasure_lt_top_iff (hr : 0 < r) (hs : 0 < s) :
    tau E rademacherMeasure p (.ofReal r) < ∞ ↔
      tau E rademacherMeasure p (.ofReal s) < ∞ := by
  constructor <;> intro h
  · exact (tau_rademacherMeasure_le_kahaneConst_mul hr hs).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top h)
  · exact (tau_rademacherMeasure_le_kahaneConst_mul hs hr).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top h)

/-- Finiteness of real-sign cotype at a fixed sequence exponent is independent of the
positive finite random moment, including random moments below one. -/
theorem cot_rademacherMeasure_lt_top_iff (hr : 0 < r) (hs : 0 < s) :
    cot E rademacherMeasure q (.ofReal r) < ∞ ↔
      cot E rademacherMeasure q (.ofReal s) < ∞ := by
  constructor <;> intro h
  · exact (cot_rademacherMeasure_le_kahaneConst_mul hs hr).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top h)
  · exact (cot_rademacherMeasure_le_kahaneConst_mul hr hs).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top h)

end Rademacher

end TauCeti.TypeCotype
