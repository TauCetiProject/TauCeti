/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.RandomSums.UnitRandomization
import TauCeti.Probability.Distributions.Rademacher.ComplexContraction

/-!
# Comparing real signs and complex phases

On a complex normed space, the random norms with real signs and with uniform phases
bound each other up to a factor of `π / 2` at every moment from one to infinity.
The comparison uses complex contraction for signs
(`ProbabilityTheory.iIndepFun.eLpNorm_sum_mul_smul_le_pi_div_two_mul`).

At any moment, upper and lower bounds for the sign norm of every coordinatewise
rotation pass to the phase norm. These estimates also transfer type and cotype tests
without a loss in the constant.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 12–14.
-/

public section

open MeasureTheory ProbabilityTheory
open TauCeti.Probability
open scoped ENNReal Real

namespace MeasureTheory.Measure

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι]
  {s A C : ℝ≥0∞}

/-- Pushing a real coefficient law into `ℂ` does not change the random norm of a tuple in a
complex normed space. -/
@[simp]
theorem lawNorm_map_ofReal (μ : Measure ℝ) [SigmaFinite μ] (x : ι → E) :
    (μ.map Complex.ofReal).lawNorm s x = μ.lawNorm s x := by
  have hm : Measurable (Complex.ofReal : ℝ → ℂ) := by fun_prop
  have : SigmaFinite (μ.map Complex.ofReal) :=
    Complex.isometry_ofReal.isClosedEmbedding.measurableEmbedding.sigmaFinite_map
  have hsum : Continuous (fun z : ι → ℂ ↦ ∑ i, z i • x i) := by fun_prop
  have hcast : Measurable (fun z : ι → ℝ ↦ fun i ↦ (z i : ℂ)) := by fun_prop
  rw [lawNorm_def, lawNorm_def, ← Measure.pi_map_pi (fun _ : ι ↦ hm.aemeasurable),
    eLpNorm_map_measure hsum.aestronglyMeasurable hcast.aemeasurable]
  simp only [Function.comp_def, Complex.coe_smul]

/-- Real signs, viewed as complex scalars, have modulus one almost surely. -/
theorem ae_norm_eq_one_map_ofReal_rademacherMeasure :
    ∀ᵐ c ∂rademacherMeasure.map Complex.ofReal, ‖c‖ = 1 := by
  apply (ae_map_iff (by fun_prop) (measurableSet_eq_fun measurable_norm measurable_const)).2
  simpa only [Complex.norm_real] using isUnitLaw_rademacherMeasure.ae_norm_eq_one

-- Randomize a phase tuple by real signs, embedded in the circle.
private theorem phase_eq_iterated (x : ι → E) :
    lawNorm phaseLaw s x =
      eLpNorm (fun z : ι → ℂ ↦ lawNorm rademacherMeasure s (fun i ↦ z i • x i)) s
        (Measure.pi fun _ ↦ phaseLaw) := by
  simpa only [lawNorm_map_ofReal] using lawNorm_eq_eLpNorm_lawNorm_smul
    isUnitLaw_phaseLaw.symmetricLaw ae_norm_eq_one_map_ofReal_rademacherMeasure x

/-- A common upper bound on the sign norms of all coordinatewise rotations bounds
the phase norm. -/
theorem lawNorm_phaseLaw_le_of_forall_rotation (x : ι → E)
    (h : ∀ z : ι → ℂ, (∀ i, ‖z i‖ = 1) →
      lawNorm rademacherMeasure s (fun i ↦ z i • x i) ≤ C) :
    lawNorm phaseLaw s x ≤ C := by
  have hm : AEStronglyMeasurable
      (fun w : (ι → ℂ) × (ι → ℝ) ↦ ∑ i, w.2 i • w.1 i • x i)
      ((Measure.pi fun _ ↦ phaseLaw).prod (Measure.pi fun _ ↦ rademacherMeasure)) := by
    fun_prop
  rw [phase_eq_iterated]
  simp_rw [lawNorm_def]
  refine (eLpNorm_le_of_ae_eNorm_bound (C := C) hm.eLpNorm_prod_right ?_).trans_eq (by simp)
  filter_upwards [Measure.ae_pi_of_ae (p := fun _ z ↦ ‖z‖ = 1)
    fun _ ↦ ae_norm_eq_one_phaseLaw] with z hz
  simpa only [lawNorm_def, eNorm_eq_self] using h z hz

/-- A common lower bound on a multiple of the sign norm of every coordinatewise
rotation bounds the same multiple of the phase norm from below, even for a zero multiplier. -/
theorem le_mul_lawNorm_phaseLaw_of_forall_rotation (x : ι → E)
    (h : ∀ z : ι → ℂ, (∀ i, ‖z i‖ = 1) →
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
    A = eLpNorm (fun _ : ι → ℂ ↦ A) s (Measure.pi fun _ ↦ phaseLaw) := by
      simp [eLpNorm_const _ hs (IsProbabilityMeasure.ne_zero _)]
    _ ≤ _ := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' s aestronglyMeasurable_const
      filter_upwards [Measure.ae_pi_of_ae (p := fun _ z ↦ ‖z‖ = 1)
        fun _ ↦ ae_norm_eq_one_phaseLaw] with z hz
      simpa only [eNorm_eq_self] using h z hz

/-- Multiplying the vectors by complex scalars in the closed unit disc increases
the real-sign random norm by at most a factor of `π / 2` for moments at least one. -/
theorem lawNorm_rademacherMeasure_smul_le_pi_div_two_mul (hs : 1 ≤ s) (x : ι → E)
    {z : ι → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) :
    lawNorm rademacherMeasure s (fun i ↦ z i • x i) ≤
      ENNReal.ofReal (π / 2) * lawNorm rademacherMeasure s x := by
  have hi : iIndepFun (fun i (a : ι → ℝ) ↦ a i)
      (Measure.pi fun _ ↦ rademacherMeasure) :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hsymm (i : ι) :
      ((Measure.pi fun _ : ι ↦ rademacherMeasure).map (fun a ↦ a i)).IsNegInvariant := by
    rw [(measurePreserving_eval (fun _ ↦ rademacherMeasure) i).map_eq]
    infer_instance
  simpa only [lawNorm_def, RCLike.real_smul_eq_coe_smul (K := ℂ), Complex.coe_algebraMap,
    mul_smul, smul_comm (z _) (_ : ℂ)] using hi.eLpNorm_sum_mul_smul_le_pi_div_two_mul
      (fun i ↦ (measurable_pi_apply i).aemeasurable) hsymm x hz hs

/-- The phase norm is at most `π / 2` times the real-sign norm for moments at least one. -/
theorem lawNorm_phaseLaw_le_pi_div_two_mul_rademacherMeasure (hs : 1 ≤ s) (x : ι → E) :
    lawNorm phaseLaw s x ≤ ENNReal.ofReal (π / 2) * lawNorm rademacherMeasure s x :=
  lawNorm_phaseLaw_le_of_forall_rotation x fun _ hz ↦
    lawNorm_rademacherMeasure_smul_le_pi_div_two_mul hs x fun i ↦ (hz i).le

/-- The real-sign norm is at most `π / 2` times the phase norm for moments at least one. -/
theorem lawNorm_rademacherMeasure_le_pi_div_two_mul_phaseLaw (hs : 1 ≤ s) (x : ι → E) :
    lawNorm rademacherMeasure s x ≤ ENNReal.ofReal (π / 2) * lawNorm phaseLaw s x := by
  refine le_mul_lawNorm_phaseLaw_of_forall_rotation x fun z hz ↦ ?_
  have hne (i : ι) : z i ≠ 0 := norm_ne_zero_iff.mp (by simp [hz])
  simpa only [inv_smul_smul₀ (hne _)] using
    lawNorm_rademacherMeasure_smul_le_pi_div_two_mul hs (fun i ↦ z i • x i)
      (z := fun i ↦ (z i)⁻¹) (fun i ↦ by simp [norm_inv, hz])

end MeasureTheory.Measure
