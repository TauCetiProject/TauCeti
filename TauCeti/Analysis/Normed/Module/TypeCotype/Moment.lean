/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Analysis.Normed.Module.RademacherSum.Kahane
public import TauCeti.Probability.Distributions.Rademacher.Realization
import TauCeti.Data.ENNReal.Mul

/-!
# Changing the exponents of optimal type and cotype constants

At matching sequence and random exponents, decreasing the type exponent or increasing
the cotype exponent cannot increase the optimal constant. These comparisons hold for
every probability coefficient law, including infinite moments.

A uniform comparison of random moments transports optimal type and cotype constants
with the same multiplier, in opposite directions. For real signs, Kahane's inequality
therefore compares any two positive finite random moments, without changing the sequence
exponent. Finiteness of the uniform type or cotype constant is independent of that moment.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 54–56.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

section CoefficientLaw

variable {𝕜 E : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} {p q r s t K : ℝ≥0∞} {n : ℕ}

/-- Decreasing a positive matched exponent cannot increase a fixed-length type constant. -/
theorem typeAt_mono_matched_exponent [IsProbabilityMeasure ν] (hr : r ≠ 0) (hrp : r ≤ p) :
    typeAt E ν r r n ≤ typeAt E ν p p n :=
  (typeAt_mono_moment hrp).trans (typeAt_mono_sequence_exponent hr hrp)

/-- Increasing a positive matched exponent cannot increase a fixed-length cotype constant. -/
theorem cotypeAt_anti_matched_exponent [IsProbabilityMeasure ν] (hq : q ≠ 0) (hqr : q ≤ r) :
    cotypeAt E ν r r n ≤ cotypeAt E ν q q n :=
  (cotypeAt_anti_moment hqr).trans (cotypeAt_anti_sequence_exponent hq hqr)

/-- Decreasing a positive matched exponent cannot increase the uniform type constant. -/
theorem tau_mono_matched_exponent [IsProbabilityMeasure ν] (hr : r ≠ 0) (hrp : r ≤ p) :
    tau E ν r r ≤ tau E ν p p :=
  (tau_mono_moment hrp).trans (tau_mono_sequence_exponent hr hrp)

/-- Increasing a positive matched exponent cannot increase the uniform cotype constant. -/
theorem cot_anti_matched_exponent [IsProbabilityMeasure ν] (hq : q ≠ 0) (hqr : q ≤ r) :
    cot E ν r r ≤ cot E ν q q :=
  (cot_anti_moment hqr).trans (cot_anti_sequence_exponent hq hqr)

/-- A comparison of random moments transports a fixed-length optimal type constant
with the same multiplier. No finiteness of the moments or the multiplier is required. -/
theorem typeAt_le_mul_of_lawNorm_le
    (h : ∀ x : Fin n → E, lawNorm ν t x ≤ K * lawNorm ν s x) :
    typeAt E ν p t n ≤ K * typeAt E ν p s n := by
  rw [typeAt_def]
  refine iSup_le fun x ↦ ?_
  calc
    _ ≤ (K * lawNorm ν s x) / ENNReal.ofReal ‖WithLp.toLp p x‖ :=
      ENNReal.div_le_div_right (h x) _
    _ = K * (lawNorm ν s x / ENNReal.ofReal ‖WithLp.toLp p x‖) := mul_div_assoc _ _ _
    _ ≤ _ := mul_le_mul' le_rfl (div_le_typeAt x)

/-- A comparison of random moments transports a fixed-length optimal cotype constant
in the reverse direction, with the same finite positive multiplier. The random norms
themselves may be infinite. -/
theorem cotypeAt_le_mul_of_lawNorm_le (hK₀ : K ≠ 0) (hK : K ≠ ∞)
    (h : ∀ x : Fin n → E, lawNorm ν t x ≤ K * lawNorm ν s x) :
    cotypeAt E ν q s n ≤ K * cotypeAt E ν q t n := by
  rw [cotypeAt_def]
  refine iSup_le fun x ↦ ?_
  calc
    _ = (K * ENNReal.ofReal ‖WithLp.toLp q x‖) / (K * lawNorm ν s x) :=
      (ENNReal.mul_div_mul_left _ _ hK₀ hK).symm
    _ ≤ (K * ENNReal.ofReal ‖WithLp.toLp q x‖) / lawNorm ν t x :=
      ENNReal.div_le_div_left (h x) _
    _ = K * (ENNReal.ofReal ‖WithLp.toLp q x‖ / lawNorm ν t x) := mul_div_assoc _ _ _
    _ ≤ _ := mul_le_mul' le_rfl (div_le_cotypeAt x)

/-- A moment comparison uniform over finite families transports the uniform type constant. -/
theorem tau_le_mul_of_lawNorm_le
    (h : ∀ (n : ℕ) (x : Fin n → E), lawNorm ν t x ≤ K * lawNorm ν s x) :
    tau E ν p t ≤ K * tau E ν p s := by
  rw [tau_def]
  exact iSup_le fun n ↦ (typeAt_le_mul_of_lawNorm_le (h n)).trans
    (mul_le_mul' le_rfl (typeAt_le_tau n))

/-- A moment comparison uniform over finite families transports the uniform cotype constant
in the reverse direction, with the same finite positive multiplier. -/
theorem cot_le_mul_of_lawNorm_le (hK₀ : K ≠ 0) (hK : K ≠ ∞)
    (h : ∀ (n : ℕ) (x : Fin n → E), lawNorm ν t x ≤ K * lawNorm ν s x) :
    cot E ν q s ≤ K * cot E ν q t := by
  rw [cot_def]
  exact iSup_le fun n ↦ (cotypeAt_le_mul_of_lawNorm_le hK₀ hK (h n)).trans
    (mul_le_mul' le_rfl (cotypeAt_le_cot n))

end CoefficientLaw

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
