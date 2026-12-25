/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.GaussianSum.RandomizedSynthesis
public import TauCeti.Analysis.Normed.Module.TypeCotype.SecondMoment
import TauCeti.MeasureTheory.Function.LpSeminorm.Const
import TauCeti.Probability.Distributions.Gaussian.Excess
import TauCeti.Probability.RandomSums.Norm.Symmetric

/-!
# Logarithmic Gaussian comparison at cotype two

In a real normed space with Gaussian cotype two constant `C`, Gaussian second moments are
bounded by `4 * √(log (2 * C))` times Rademacher second moments. Consequently its Rademacher
cotype two constant is at most `4 * C * √(log (2 * C))`. Completeness is not required, and the
zero space is included.

Splitting each Gaussian modulus at a threshold `t` gives a bounded part, controlled by
Rademacher contraction, and an excess. Randomized scalar synthesis bounds the excess by
`C * exp (-t² / 4)` times the original Gaussian norm. Choosing `t = 2 * √(log (2 * C))`
allows this term to be absorbed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 71–73.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C : ℝ≥0}

private theorem lawNorm_gaussianReal_le_add_excess (x : ι → E) {t : ℝ} (ht : 0 ≤ t) :
    Measure.lawNorm (gaussianReal 0 1) 2 x ≤
      ENNReal.ofReal t * Measure.lawNorm rademacherMeasure 2 x +
        eLpNorm (fun z : ι → ℝ ↦ Measure.lawNorm rademacherMeasure 2
          (fun i ↦ max (|z i| - t) 0 • x i)) 2 (Measure.pi fun _ ↦ gaussianReal 0 1) := by
  let u : Measure.IsUnitLaw (rademacherMeasure : Measure ℝ) :=
    Measure.isUnitLaw_rademacherMeasure
  rw [Measure.lawNorm_eq_eLpNorm_lawNorm_smul
    Measure.isStandardGaussianLaw_gaussianReal.symmetricLaw u.ae_norm_eq_one]
  have hsplit (z : ι → ℝ) :
      Measure.lawNorm rademacherMeasure 2 (fun i ↦ z i • x i) ≤
        ENNReal.ofReal t * Measure.lawNorm rademacherMeasure 2 x +
          Measure.lawNorm rademacherMeasure 2 (fun i ↦ max (|z i| - t) 0 • x i) := by
    have hmod := Measure.lawNorm_ofReal_norm_smul (s := 2) u.symmetricLaw z x
    simp only [Pi.smul_def', RCLike.ofReal_real_eq_id, id_eq] at hmod
    rw [← hmod]
    have heq : (fun i ↦ ‖z i‖ • x i) =
        (fun i ↦ min (|z i|) t • x i) + (fun i ↦ max (|z i| - t) 0 • x i) := by
      funext i
      rw [Pi.add_apply, ← add_smul, Real.norm_eq_abs]
      congr 1
      grind
    rw [heq]
    refine (Measure.lawNorm_add_le one_le_two _ _).trans (add_le_add ?_ le_rfl)
    simpa only [← ENNReal.ofReal_coe_nnreal, NNReal.coe_mk, Pi.smul_def'] using
      Measure.lawNorm_smul_le_of_forall_norm_le u.symmetricLaw one_le_two
        (a := fun i ↦ min (|z i|) t) (M := NNReal.mk t ht) (fun i ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) ht)]
          exact min_le_right _ _) x
  calc
    _ ≤ eLpNorm (fun z : ι → ℝ ↦ ENNReal.ofReal t *
          Measure.lawNorm rademacherMeasure 2 x + Measure.lawNorm rademacherMeasure 2
            (fun i ↦ max (|z i| - t) 0 • x i)) 2
            (Measure.pi fun _ ↦ gaussianReal 0 1) :=
      eLpNorm_mono_eNorm (Measure.measurable_lawNorm_smul x).aestronglyMeasurable
        (fun z ↦ by simpa only [eNorm_eq_self] using hsplit z)
    _ ≤ _ := by
      simpa only [Pi.add_def, eLpNorm_const_of_isProbabilityMeasure _ two_ne_zero,
        eNorm_eq_self] using
        eLpNorm_add_le (μ := Measure.pi fun _ : ι ↦ gaussianReal 0 1) one_le_two
          (f := fun _ ↦ ENNReal.ofReal t * Measure.lawNorm rademacherMeasure 2 x)
          (g := fun z ↦ Measure.lawNorm rademacherMeasure 2
            (fun i ↦ max (|z i| - t) 0 • x i))

/-- **Gaussian comparison with an excess threshold.** If the Gaussian cotype-two constant
times `exp (-t² / 4)` is at most one half, the Gaussian second moment is at most `2 * t`
times the Rademacher second moment. -/
theorem HasGaussianCotype.gaussianSecondMoment_le_of_excess
    [DecidableEq ι] (hE : HasGaussianCotype E 2 C) {t : ℝ} (ht : 0 ≤ t)
    (hCt : (C : ℝ) * Real.exp (-t ^ 2 / 4) ≤ 1 / 2) (x : ι → E) :
    gaussianSecondMoment x ≤ 2 * t * rademacherSecondMoment x := by
  let A : ℝ≥0 := NNReal.mk (Real.exp (-t ^ 2 / 4)) (Real.exp_pos _).le
  have hA (i : ι) : eLpNorm (fun z : ι → ℝ ↦ max (|z i| - t) 0) 2
      (Measure.pi fun _ ↦ gaussianReal 0 1) ≤ A := by
    calc
      _ = eLpNorm (fun r : ℝ ↦ max (|r| - t) 0) 2 (gaussianReal 0 1) :=
        eLpNorm_comp_measurePreserving (by fun_prop)
          (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i)
      _ ≤ _ := (Probability.eLpNorm_excess_gaussianReal_two_le ht).trans_eq
        (ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le)
  have hexcess := hE.eLpNorm_lawNorm_smul_le
    (Measure.isUnitLaw_rademacherMeasure.memLp_id 2)
    Probability.integral_id_rademacherMeasure hA x
  rw [Measure.isUnitLaw_rademacherMeasure.eLpNorm_id two_ne_zero, mul_one] at hexcess
  have h := (lawNorm_gaussianReal_le_add_excess x ht).trans (add_le_add le_rfl hexcess)
  rw [Measure.lawNorm_gaussianReal_two, Measure.lawNorm_rademacherMeasure_two] at h
  have hr := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at hr
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (gaussianSecondMoment_nonneg x), ENNReal.toReal_ofReal ht,
    ENNReal.toReal_ofReal (rademacherSecondMoment_nonneg x), ENNReal.coe_toReal] at hr
  have hsmall := mul_le_mul_of_nonneg_right hCt (gaussianSecondMoment_nonneg x)
  simp only [A, NNReal.coe_mk] at hr
  nlinarith

/-- **Logarithmic Gaussian comparison.** A real space of Gaussian cotype two with constant
`C` satisfies `G₂(x) ≤ 4 * √(log (2 * C)) * R₂(x)` for every finite tuple. This also applies
to the underlying real space of a complex normed space. -/
theorem HasGaussianCotype.gaussianSecondMoment_le_sqrt_log
    [DecidableEq ι] (hE : HasGaussianCotype E 2 C) (x : ι → E) :
    gaussianSecondMoment x ≤
      4 * Real.sqrt (Real.log (2 * C)) * rademacherSecondMoment x := by
  by_cases hC : C < 1
  · have := hE.subsingleton_of_lt_one hC
    simp [Subsingleton.elim x 0]
  have hC₁ : (1 : ℝ) ≤ C := by exact_mod_cast le_of_not_gt hC
  have hpos : 0 < 2 * (C : ℝ) := by positivity
  have hlog : 0 ≤ Real.log (2 * C) := Real.log_nonneg (by linarith)
  have heq : Real.exp (-(2 * Real.sqrt (Real.log (2 * C))) ^ 2 / 4) =
      (2 * (C : ℝ))⁻¹ := by
    have hsq : (2 * Real.sqrt (Real.log (2 * C))) ^ 2 / 4 = Real.log (2 * C) := by
      rw [mul_pow, Real.sq_sqrt hlog]
      ring
    rw [neg_div, hsq, Real.exp_neg, Real.exp_log hpos]
  have hhalf : (C : ℝ) * Real.exp (-(2 * Real.sqrt (Real.log (2 * C))) ^ 2 / 4) ≤ 1 / 2 := by
    rw [heq]
    have : (C : ℝ) ≠ 0 := by positivity
    field_simp
    norm_num
  exact (hE.gaussianSecondMoment_le_of_excess (by positivity) hhalf x).trans_eq (by ring)

namespace TypeCotype

/-- A bound `C` for the optimal Gaussian cotype-two constant gives the bound
`4 * C * √(log (2 * C))` for the optimal real-sign cotype-two constant. The Gaussian
constant can itself be substituted for `C` whenever it is finite. -/
theorem cot_rademacherMeasure_two_le_sqrt_log
    (hC : cot E (gaussianReal 0 1) 2 2 ≤ C) :
    cot E rademacherMeasure 2 2 ≤
      ENNReal.ofReal (4 * C * Real.sqrt (Real.log (2 * C))) := by
  have hE := cot_gaussianReal_two_le_iff_hasGaussianCotype.mp hC
  let D : ℝ≥0 := NNReal.mk (4 * C * Real.sqrt (Real.log (2 * C))) (by positivity)
  have hD : ENNReal.ofReal (4 * C * Real.sqrt (Real.log (2 * C))) = (D : ℝ≥0∞) :=
    ENNReal.ofReal_eq_coe_nnreal (by positivity)
  rw [hD]
  apply cot_rademacherMeasure_two_le_iff_hasCotype.mpr
  rw [hasCotype_iff]
  intro n x
  calc
    ‖WithLp.toLp 2 x‖ ≤ C * gaussianSecondMoment x := hE.norm_toLp_le x
    _ ≤ C * (4 * Real.sqrt (Real.log (2 * C)) * rademacherSecondMoment x) := by
      gcongr
      exact hE.gaussianSecondMoment_le_sqrt_log x
    _ = D * rademacherSecondMoment x := by simp only [D, NNReal.coe_mk]; ring

end TypeCotype

end TauCeti
