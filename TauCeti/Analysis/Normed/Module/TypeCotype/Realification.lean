/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.Norm.Realification

/-!
# Type and cotype under realification

On a complex normed space the optimal constants for independent phases are at most the
corresponding real-sign constants. The reverse bounds cost at most `π / 2` at every
moment from one to infinity. Both comparisons hold at each length, so the same bounds
apply to the uniform constants.

For the factor one, the real-sign test applies to every coordinatewise rotation of the
tuple, with the same sequence norm. The reverse direction uses complex contraction for
real signs (`ProbabilityTheory.iIndepFun.eLpNorm_sum_mul_smul_le_pi_div_two_mul`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §§6.1 and 7.1.
-/

public section

open MeasureTheory MeasureTheory.Measure
open TauCeti.Probability
open scoped ENNReal Real

namespace TauCeti.TypeCotype

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {p q s : ℝ≥0∞} {n : ℕ}

/-- At fixed length the phase type constant never exceeds the real-sign one. -/
theorem typeAt_phaseLaw_le_rademacherMeasure :
    typeAt E phaseLaw p s n ≤ typeAt E rademacherMeasure p s n := by
  refine typeAt_le_iff.mpr fun x ↦ isUnitLaw_phaseLaw.lawNorm_le_of_forall_rotation x
    fun z hz ↦ ?_
  have heq : ‖WithLp.toLp p (fun i ↦ z i • x i)‖ = ‖WithLp.toLp p x‖ :=
    PiLp.norm_eq_of_forall_norm_eq fun i ↦ by simp [norm_smul, hz]
  rw [← heq]
  exact lawNorm_le_typeAt_mul _

/-- At fixed length the phase cotype constant never exceeds the real-sign one. -/
theorem cotypeAt_phaseLaw_le_rademacherMeasure :
    cotypeAt E phaseLaw q s n ≤ cotypeAt E rademacherMeasure q s n := by
  by_cases hC : cotypeAt E rademacherMeasure q s n = ∞
  · exact le_top.trans_eq hC.symm
  rw [cotypeAt_def]
  refine iSup_le fun x ↦ ENNReal.div_le_of_le_mul
    (isUnitLaw_phaseLaw.le_mul_lawNorm_of_forall_rotation x fun z hz ↦ ?_)
  have heq : ‖WithLp.toLp q (fun i ↦ z i • x i)‖ = ‖WithLp.toLp q x‖ :=
    PiLp.norm_eq_of_forall_norm_eq fun i ↦ by simp [norm_smul, hz]
  rw [← heq]
  exact (isUnitLaw_rademacherMeasure.memLp_id s).ofReal_norm_toLp_le_cotypeAt_mul hC _

/-- Realification increases the fixed-length type constant by at most a factor `π / 2`. -/
theorem typeAt_rademacherMeasure_le_pi_div_two_mul_phaseLaw (hs : 1 ≤ s) :
    typeAt E rademacherMeasure p s n ≤ ENNReal.ofReal (π / 2) * typeAt E phaseLaw p s n :=
  typeAt_le_mul_of_lawNorm_le
    (lawNorm_rademacherMeasure_le_pi_div_two_mul_phaseLaw hs)

/-- Realification increases the fixed-length cotype constant by at most a factor `π / 2`. -/
theorem cotypeAt_rademacherMeasure_le_pi_div_two_mul_phaseLaw (hs : 1 ≤ s) :
    cotypeAt E rademacherMeasure q s n ≤ ENNReal.ofReal (π / 2) * cotypeAt E phaseLaw q s n :=
  cotypeAt_le_mul_of_lawNorm_le (by positivity) ENNReal.ofReal_ne_top
    (lawNorm_phaseLaw_le_pi_div_two_mul_rademacherMeasure hs)

/-- The optimal phase type constant is bounded by the real-sign type constant. -/
theorem tau_phaseLaw_le_rademacherMeasure :
    tau E phaseLaw p s ≤ tau E rademacherMeasure p s := by
  rw [tau_def, tau_def]
  exact iSup_mono fun _ ↦ typeAt_phaseLaw_le_rademacherMeasure

/-- The optimal phase cotype constant is bounded by the real-sign cotype constant. -/
theorem cot_phaseLaw_le_rademacherMeasure :
    cot E phaseLaw q s ≤ cot E rademacherMeasure q s := by
  rw [cot_def, cot_def]
  exact iSup_mono fun _ ↦ cotypeAt_phaseLaw_le_rademacherMeasure

/-- Realification increases the optimal type constant by at most a factor `π / 2`. -/
theorem tau_rademacherMeasure_le_pi_div_two_mul_phaseLaw (hs : 1 ≤ s) :
    tau E rademacherMeasure p s ≤ ENNReal.ofReal (π / 2) * tau E phaseLaw p s :=
  tau_le_mul_of_lawNorm_le
    (fun _ ↦ lawNorm_rademacherMeasure_le_pi_div_two_mul_phaseLaw hs)

/-- Realification increases the optimal cotype constant by at most a factor `π / 2`. -/
theorem cot_rademacherMeasure_le_pi_div_two_mul_phaseLaw (hs : 1 ≤ s) :
    cot E rademacherMeasure q s ≤ ENNReal.ofReal (π / 2) * cot E phaseLaw q s :=
  cot_le_mul_of_lawNorm_le (by positivity) ENNReal.ofReal_ne_top
    (fun _ ↦ lawNorm_phaseLaw_le_pi_div_two_mul_rademacherMeasure hs)

end TauCeti.TypeCotype
