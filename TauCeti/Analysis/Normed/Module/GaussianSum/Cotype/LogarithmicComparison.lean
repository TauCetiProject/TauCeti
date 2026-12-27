/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.GaussianSum.RandomizedSynthesis
public import TauCeti.Analysis.Normed.Module.TypeCotype.SecondMoment
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.SpecialFunctions.Log.MulExpLtOne
import TauCeti.Probability.RandomSums.Gaussian.Moments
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

/-- **Gaussian comparison with an excess threshold.** If the Gaussian cotype-two constant
times the `L²` norm of `max (|g| - t) 0` is at most one half, the Gaussian second moment
is at most `2 * t` times the Rademacher second moment. -/
theorem HasGaussianCotype.gaussianSecondMoment_le_of_excess
    [DecidableEq ι] (hE : HasGaussianCotype E 2 C) {t : ℝ} (ht : 0 ≤ t)
    (hCt : (C : ℝ≥0∞) *
      eLpNorm (fun r : ℝ ↦ max (|r| - t) 0) 2 (gaussianReal 0 1) ≤ 1 / 2) (x : ι → E) :
    gaussianSecondMoment x ≤ 2 * t * rademacherSecondMoment x := by
  let A := (eLpNorm (fun r : ℝ ↦ max (|r| - t) 0) 2 (gaussianReal 0 1)).toNNReal
  have hfin : eLpNorm (fun r : ℝ ↦ max (|r| - t) 0) 2 (gaussianReal 0 1) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by
      simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs, mul_one,
        Measure.isStandardGaussianLaw_gaussianReal.eLpNorm_id_two] using
          Measure.isStandardGaussianLaw_gaussianReal.eLpNorm_excess_le two_pos ht)
  have hA (i : ι) : eLpNorm (fun z : ι → ℝ ↦ max (|z i| - t) 0) 2
      (Measure.pi fun _ ↦ gaussianReal 0 1) ≤ A := by
    rw [ENNReal.coe_toNNReal hfin]
    exact (eLpNorm_comp_measurePreserving
      (g := fun r : ℝ ↦ max (|r| - t) 0) (by fun_prop)
      (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i)).le
  have hexcess := hE.eLpNorm_rademacherSecondMoment_smul_le hA x
  simp only [← Measure.lawNorm_rademacherMeasure_two] at hexcess
  have hsplit : Measure.lawNorm (gaussianReal 0 1) 2 x ≤
      ENNReal.ofReal t * Measure.lawNorm rademacherMeasure 2 x +
        eLpNorm (fun z : ι → ℝ ↦ Measure.lawNorm rademacherMeasure 2
          (fun i ↦ max (|z i| - t) 0 • x i)) 2 (Measure.pi fun _ ↦ gaussianReal 0 1) := by
    simpa only [Real.norm_eq_abs, RCLike.ofReal_real_eq_id, id_eq] using
      Measure.lawNorm_le_add_excess Measure.isUnitLaw_rademacherMeasure
        Measure.isStandardGaussianLaw_gaussianReal.symmetricLaw one_le_two x ht
  have h := hsplit.trans (add_le_add le_rfl hexcess)
  rw [Measure.lawNorm_gaussianReal_two, Measure.lawNorm_rademacherMeasure_two] at h
  have hr := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at hr
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (gaussianSecondMoment_nonneg x), ENNReal.toReal_ofReal ht,
    ENNReal.toReal_ofReal (rademacherSecondMoment_nonneg x), ENNReal.coe_toReal] at hr
  have hCt' : (C : ℝ) * (A : ℝ) ≤ 1 / 2 := by
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_ofNat, A, ENNReal.coe_toNNReal_eq_toReal] using
      ENNReal.toReal_mono (by finiteness) hCt
  simpa only [mul_assoc] using le_two_mul_of_le_add_mul (gaussianSecondMoment_nonneg x) hCt' hr

/-- **Logarithmic Gaussian comparison.** A real space of Gaussian cotype two with constant
`C` satisfies `G₂(x) ≤ 4 * √(log (2 * C)) * R₂(x)` for every finite tuple. This also applies
to the underlying real space of a complex normed space. -/
theorem HasGaussianCotype.gaussianSecondMoment_le_sqrt_log
    [DecidableEq ι] (hE : HasGaussianCotype E 2 C) (x : ι → E) :
    gaussianSecondMoment x ≤
      4 * Real.sqrt (Real.log (2 * C)) * rademacherSecondMoment x := by
  have hhalf : (C : ℝ) * Real.exp (-(2 * Real.sqrt (Real.log (2 * C))) ^ 2 / 4) ≤ 1 / 2 := by
    rw [le_div_iff₀' (by norm_num : (0 : ℝ) < 2), ← mul_assoc,
      show ∀ y : ℝ, -(2 * y) ^ 2 / 4 = -y * y from fun y ↦ by ring]
    exact Real.mul_exp_neg_mul_sqrt_log_le_one (Real.sqrt_nonneg _) (by
      rw [Real.sq_sqrt']
      exact le_max_left _ _)
  have hexcess : (C : ℝ≥0∞) * eLpNorm
      (fun r : ℝ ↦ max (|r| - 2 * Real.sqrt (Real.log (2 * C))) 0) 2
        (gaussianReal 0 1) ≤ 1 / 2 := by
    calc
      _ ≤ C * ENNReal.ofReal
          (Real.exp (-(2 * Real.sqrt (Real.log (2 * C))) ^ 2 / 4)) :=
        mul_le_mul' le_rfl (by
          simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs, mul_one,
            Measure.isStandardGaussianLaw_gaussianReal.eLpNorm_id_two,
            show (2 : ℝ) * 2 = 4 by norm_num] using
              Measure.isStandardGaussianLaw_gaussianReal.eLpNorm_excess_le two_pos
                (t := 2 * Real.sqrt (Real.log (2 * C))) (by positivity))
      _ ≤ _ := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
        simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
          ENNReal.ofReal_one, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hhalf
  exact (hE.gaussianSecondMoment_le_of_excess (by positivity) hexcess x).trans_eq (by ring)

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
