/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.GaussianSum.Cotype.LogarithmicComparison

import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian-to-Rademacher comparison in cotype-2 spaces

In a real normed space `Y` of Gaussian cotype `2` with constant `C`, the Gaussian second moment of
every finite family `y` in `Y` is dominated by its Rademacher second moment. The excess
`max (|g| - t) 0` is bounded by the unshifted tail `|g| 1_{|g| > t}`, so the excess-threshold
comparison `HasGaussianCotype.gaussianSecondMoment_le_of_excess` gives
`G₂(y) ≤ 2 * t * R₂(y)` under Pisier's tail-moment condition
`C * (𝔼[g² 1_{|g| > t}])^(1/2) ≤ 1 / 2` (Lemma 3.8). We also record the tail threshold
certificate `TauCeti.mul_sqrt_setIntegral_sq_tail_gaussianReal_le` derived from
`TauCeti.Probability.sqrt_setIntegral_sq_tail_gaussianReal_le`.

## Main declarations

* `TauCeti.mul_sqrt_setIntegral_sq_tail_gaussianReal_le`:
  `C * √(∫_{|r| > t} r² dγ₁) ≤ 1 / 2` whenever `0 < t` and `C * √3 / t ≤ 1 / 2`.
* `TauCeti.gaussianSecondMoment_le_two_mul_rademacherSecondMoment`:
  `G₂(y) ≤ 2 * t * R₂(y)` when `C * √(∫_{|r| > t} r² dγ₁) ≤ 1 / 2`.

## References

* G. Pisier, *Factorization of Linear Operators and Geometry of Banach Spaces*,
  §3, Lemma 3.8, pp. 34–36.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace TauCeti

/-- Tail threshold certificate for Pisier's Gaussian–Rademacher comparison: if `0 < t` and
`C * √3 / t ≤ 1 / 2`, then `C * √(∫_{|r| > t} r² dγ₁) ≤ 1 / 2`. -/
theorem mul_sqrt_setIntegral_sq_tail_gaussianReal_le {C : ℝ≥0} {t : ℝ} (ht : 0 < t)
    (hCt : (C : ℝ) * √3 / t ≤ 1 / 2) :
    (C : ℝ) * √(∫ r in {r : ℝ | t < |r|}, r ^ 2 ∂gaussianReal 0 1) ≤ 1 / 2 :=
  calc
    (C : ℝ) * √(∫ r in {r : ℝ | t < |r|}, r ^ 2 ∂gaussianReal 0 1)
        ≤ C * (√3 / t) := by
      gcongr
      exact Probability.sqrt_setIntegral_sq_tail_gaussianReal_le ht
    _ = (C : ℝ) * √3 / t := by ring
    _ ≤ 1 / 2 := hCt

/-- **Pisier's Gaussian-to-Rademacher comparison (threshold form).** If `Y` has Gaussian cotype `2`
with constant `C` and `t` satisfies `C * √(∫_{|r| > t} r² dγ₁) ≤ 1 / 2`, then every finite family
`y` in `Y` satisfies `G₂(y) ≤ 2 * t * R₂(y)`. -/
theorem gaussianSecondMoment_le_two_mul_rademacherSecondMoment
    {ι Y : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : ℝ≥0} (hY : HasGaussianCotype Y 2 C) {t : ℝ}
    (ht : (C : ℝ) * √(∫ r in {r : ℝ | t < |r|}, r ^ 2 ∂gaussianReal 0 1) ≤ 1 / 2)
    (y : ι → Y) :
    gaussianSecondMoment y ≤ 2 * t * rademacherSecondMoment y := by
  rcases lt_or_ge t 0 with ht_neg | ht0
  · -- When `t < 0`, the tail integral equals `1`, forcing `C ≤ 1 / 2 < 1` and `Subsingleton Y`.
    have huniv : {r : ℝ | t < |r|} = Set.univ :=
      Set.eq_univ_of_forall fun r ↦ ht_neg.trans_le (abs_nonneg r)
    rw [huniv, Measure.restrict_univ, TauCeti.Probability.integral_sq_gaussianReal] at ht
    simp only [NNReal.coe_one, zero_pow two_ne_zero, add_zero, Real.sqrt_one, mul_one] at ht
    have hC1 : C < 1 := by exact_mod_cast ht.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
    have : Subsingleton Y := hY.subsingleton_of_lt_one hC1
    have hy : y = 0 := Subsingleton.elim _ _
    simp [hy]
  · apply hY.gaussianSecondMoment_le_of_excess ht0
    have hs : MeasurableSet {r : ℝ | t < |r|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hmem := (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).restrict
      (s := {r : ℝ | t < |r|})
    have hbound : eLpNorm (fun r : ℝ ↦ max (|r| - t) 0) 2 (gaussianReal 0 1) ≤
        ENNReal.ofReal √(∫ r in {r : ℝ | t < |r|}, r ^ 2 ∂gaussianReal 0 1) := by
      calc
        _ ≤ eLpNorm ({r : ℝ | t < |r|}.indicator id) 2 (gaussianReal 0 1) :=
          eLpNorm_mono (by fun_prop) fun r ↦ by
            by_cases hr : t < |r|
            · rw [Set.indicator_of_mem (s := {r : ℝ | t < |r|}) hr]
              simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (le_max_right (|r| - t) (0 : ℝ))]
              exact max_le (sub_le_self _ ht0) (abs_nonneg _)
            · rw [Set.indicator_of_notMem (s := {r : ℝ | t < |r|}) hr]
              simp only [norm_zero, Real.norm_eq_abs,
                abs_of_nonneg (le_max_right (|r| - t) (0 : ℝ))]
              exact max_le (sub_nonpos.mpr (le_of_not_gt hr)) le_rfl
        _ = _ := by
          rw [eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
            hmem.eLpNorm_two_eq_ofReal_sqrt_integral]
          simp only [id_eq, Real.norm_eq_abs, sq_abs]
    calc
      _ ≤ C * ENNReal.ofReal √(∫ r in {r : ℝ | t < |r|}, r ^ 2 ∂gaussianReal 0 1) :=
        mul_le_mul' le_rfl hbound
      _ ≤ _ := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
        simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
          ENNReal.ofReal_one, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal ht

end TauCeti
