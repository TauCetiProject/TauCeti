/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Probability.RandomSums.UnitRandomization
import TauCeti.Probability.Distributions.Rademacher.ComplexContraction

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

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open TauCeti.Probability
open scoped ENNReal Real

namespace TauCeti.TypeCotype

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {p q s A C : ℝ≥0∞} {n : ℕ}

-- Randomize a phase tuple by real signs, embedded in the circle.
private theorem phase_eq_iterated (x : Fin n → E) :
    lawNorm phaseLaw s x =
      eLpNorm (fun z : Fin n → ℂ ↦ lawNorm rademacherMeasure s (fun i ↦ z i • x i)) s
        (Measure.pi fun _ ↦ phaseLaw) := by
  have hm : Measurable (Complex.ofReal : ℝ → ℂ) := by fun_prop
  have : IsProbabilityMeasure (rademacherMeasure.map Complex.ofReal) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hu : ∀ᵐ c ∂rademacherMeasure.map Complex.ofReal, ‖c‖ = 1 := by
    apply ae_map_iff hm.aemeasurable (measurableSet_eq_fun measurable_norm measurable_const) |>.2
    simpa only [Complex.norm_real] using isUnitLaw_rademacherMeasure.ae_norm_eq_one
  rw [lawNorm_eq_eLpNorm_lawNorm_smul isUnitLaw_phaseLaw.symmetricLaw hu]
  apply congrArg (fun f ↦ eLpNorm f s (Measure.pi fun _ : Fin n ↦ phaseLaw))
  funext z
  have hsum : Continuous (fun a : Fin n → ℂ ↦ ∑ i, a i • z i • x i) := by fun_prop
  have hcast : Measurable (fun a : Fin n → ℝ ↦ fun i ↦ (a i : ℂ)) := by fun_prop
  rw [lawNorm_def, lawNorm_def, ← Measure.pi_map_pi (fun _ : Fin n ↦ hm.aemeasurable),
    eLpNorm_map_measure hsum.aestronglyMeasurable hcast.aemeasurable]
  simp only [Function.comp_def, RCLike.real_smul_eq_coe_smul (K := ℂ), Complex.coe_algebraMap]

private theorem ae_phase_norm_eq_one :
    ∀ᵐ z ∂Measure.pi (fun _ : Fin n ↦ phaseLaw), ∀ i, ‖z i‖ = 1 :=
  ae_all_iff.2 fun i ↦
    (tendsto_eval_ae_ae (μ := fun _ : Fin n ↦ phaseLaw) (i := i)).eventually
      ae_norm_eq_one_phaseLaw

-- Transfer upper and lower tests on the orbit separately. The multiplier on the lower
-- test can be zero, so avoid dividing by it.
private theorem phase_le_of_forall_rotation (x : Fin n → E)
    (h : ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ = 1) →
      lawNorm rademacherMeasure s (fun i ↦ z i • x i) ≤ C) :
    lawNorm phaseLaw s x ≤ C := by
  have hm : AEStronglyMeasurable
      (fun w : (Fin n → ℂ) × (Fin n → ℝ) ↦ ∑ i, w.2 i • w.1 i • x i)
      ((Measure.pi fun _ ↦ phaseLaw).prod (Measure.pi fun _ ↦ rademacherMeasure)) := by
    fun_prop
  rw [phase_eq_iterated]
  simp_rw [lawNorm_def]
  refine (eLpNorm_le_of_ae_eNorm_bound (C := C) hm.eLpNorm_prod_right ?_).trans_eq (by simp)
  filter_upwards [ae_phase_norm_eq_one] with z hz
  simpa only [lawNorm_def, eNorm_eq_self] using h z hz

private theorem le_mul_phase_of_forall_rotation (x : Fin n → E)
    (h : ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ = 1) →
      A ≤ C * lawNorm rademacherMeasure s (fun i ↦ z i • x i)) :
    A ≤ C * lawNorm phaseLaw s x := by
  by_cases hs : s = 0
  · subst s
    have h₀ := h (fun _ ↦ 1) (fun _ ↦ norm_one)
    simp only [one_smul, lawNorm_def] at h₀
    rw [eLpNorm_exponent_zero (Continuous.aestronglyMeasurable (by fun_prop)), mul_zero] at h₀
    exact h₀.trans bot_le
  rw [phase_eq_iterated]
  calc
    A = eLpNorm (fun _ : Fin n → ℂ ↦ A) s (Measure.pi fun _ ↦ phaseLaw) := by
      simp [eLpNorm_const _ hs (IsProbabilityMeasure.ne_zero _)]
    _ ≤ _ := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' s aestronglyMeasurable_const
      filter_upwards [ae_phase_norm_eq_one] with z hz
      simpa only [eNorm_eq_self] using h z hz

private theorem sign_rotation_le (hs : 1 ≤ s) (x : Fin n → E)
    {z : Fin n → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) :
    lawNorm rademacherMeasure s (fun i ↦ z i • x i) ≤
      ENNReal.ofReal (π / 2) * lawNorm rademacherMeasure s x := by
  have hi : iIndepFun (fun i (a : Fin n → ℝ) ↦ a i)
      (Measure.pi fun _ ↦ rademacherMeasure) :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hsymm (i : Fin n) :
      ((Measure.pi fun _ : Fin n ↦ rademacherMeasure).map (fun a ↦ a i)).IsNegInvariant := by
    rw [(measurePreserving_eval (fun _ ↦ rademacherMeasure) i).map_eq]
    infer_instance
  simpa only [lawNorm_def, RCLike.real_smul_eq_coe_smul (K := ℂ), Complex.coe_algebraMap,
    mul_smul, smul_comm (z _) (_ : ℂ)] using hi.eLpNorm_sum_mul_smul_le_pi_div_two_mul
      (fun i ↦ (measurable_pi_apply i).aemeasurable) hsymm x hz hs

/-- At fixed length the phase type constant never exceeds the real-sign one. -/
theorem typeAt_phaseLaw_le_rademacherMeasure :
    typeAt E phaseLaw p s n ≤ typeAt E rademacherMeasure p s n := by
  refine typeAt_le_iff.mpr fun x ↦ phase_le_of_forall_rotation x fun z hz ↦ ?_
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
    (le_mul_phase_of_forall_rotation x fun z hz ↦ ?_)
  have heq : ‖WithLp.toLp q (fun i ↦ z i • x i)‖ = ‖WithLp.toLp q x‖ :=
    PiLp.norm_eq_of_forall_norm_eq fun i ↦ by simp [norm_smul, hz]
  rw [← heq]
  exact (isUnitLaw_rademacherMeasure.memLp_id s).ofReal_norm_toLp_le_cotypeAt_mul hC _

/-- Realification increases the fixed-length type constant by at most a factor `π / 2`. -/
theorem typeAt_rademacherMeasure_le_pi_div_two_mul_phaseLaw (hs : 1 ≤ s) :
    typeAt E rademacherMeasure p s n ≤ ENNReal.ofReal (π / 2) * typeAt E phaseLaw p s n := by
  refine typeAt_le_iff.mpr fun x ↦ ?_
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul' le_rfl (lawNorm_le_typeAt_mul x))
  refine le_mul_phase_of_forall_rotation x fun z hz ↦ ?_
  have hne (i : Fin n) : z i ≠ 0 := norm_ne_zero_iff.mp (by simp [hz])
  simpa only [inv_smul_smul₀ (hne _)] using
    sign_rotation_le hs (fun i ↦ z i • x i) (z := fun i ↦ (z i)⁻¹)
      (fun i ↦ by simp [norm_inv, hz])

/-- Realification increases the fixed-length cotype constant by at most a factor `π / 2`. -/
theorem cotypeAt_rademacherMeasure_le_pi_div_two_mul_phaseLaw (hs : 1 ≤ s) :
    cotypeAt E rademacherMeasure q s n ≤ ENNReal.ofReal (π / 2) * cotypeAt E phaseLaw q s n := by
  by_cases hC : cotypeAt E phaseLaw q s n = ∞
  · simp [hC, ENNReal.mul_top (by positivity : ENNReal.ofReal (π / 2) ≠ 0)]
  rw [cotypeAt_def]
  refine iSup_le fun x ↦ ENNReal.div_le_of_le_mul ?_
  rw [mul_comm _ (cotypeAt E phaseLaw q s n), mul_assoc]
  refine ((isUnitLaw_phaseLaw.memLp_id s).ofReal_norm_toLp_le_cotypeAt_mul hC x).trans
    (mul_le_mul' le_rfl ?_)
  exact phase_le_of_forall_rotation x fun z hz ↦ sign_rotation_le hs x fun i ↦ (hz i).le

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
    tau E rademacherMeasure p s ≤ ENNReal.ofReal (π / 2) * tau E phaseLaw p s := by
  rw [tau_def, tau_def, ENNReal.mul_iSup]
  exact iSup_mono fun _ ↦ typeAt_rademacherMeasure_le_pi_div_two_mul_phaseLaw hs

/-- Realification increases the optimal cotype constant by at most a factor `π / 2`. -/
theorem cot_rademacherMeasure_le_pi_div_two_mul_phaseLaw (hs : 1 ≤ s) :
    cot E rademacherMeasure q s ≤ ENNReal.ofReal (π / 2) * cot E phaseLaw q s := by
  rw [cot_def, cot_def, ENNReal.mul_iSup]
  exact iSup_mono fun _ ↦ cotypeAt_rademacherMeasure_le_pi_div_two_mul_phaseLaw hs

end TauCeti.TypeCotype
