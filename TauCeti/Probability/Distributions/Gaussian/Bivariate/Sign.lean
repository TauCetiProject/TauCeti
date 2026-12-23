/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Basic.Real.Sign
public import TauCeti.Probability.Distributions.Gaussian.Bivariate.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Basic.Real.Sign
import TauCeti.MeasureTheory.Function.Sign
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Gaussian sign correlation and Kendall's tau

For two unit-variance coordinates of a centred Gaussian vector, the expected product of
their signs is `(2 / π) arcsin ρ`, where `ρ` is their correlation. This is the sign form of
Sheppard's quadrant formula, using `TauCeti.Probability.measureReal_neg_pos_multivariateGaussian`
for the two possible orders of opposite signs.

Population Kendall's tau compares two independent observations by taking the signs of the
coordinate differences. By Gaussian rotation invariance (`IsGaussian.map_rotation_eq_self`),
the difference divided by `√2` has the centred law, so the same formula holds for Kendall's
tau regardless of the mean. Both results include perfect positive and negative correlation.

## References

* W. F. Sheppard, *On the calculation of the double integral expressing normal correlation*,
  Trans. Cambridge Philos. Soc. **19** (1900), 23–66.
* A. W. van der Vaart, *Asymptotic Statistics*, Example 12.5, for Kendall's kernel.
-/

public section

open MeasureTheory ProbabilityTheory Real Set

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℝ} {i j : ι}

/-- **Gaussian sign correlation.** For two unit-variance coordinates of a centred Gaussian
vector the mean product of their signs is `(2 / π) arcsin (C i j)`. -/
theorem integral_sign_mul_sign_multivariateGaussian (hC : C.PosSemidef)
    (hi : C i i = 1) (hj : C j j = 1) :
    ∫ x, Real.sign (x i) * Real.sign (x j) ∂multivariateGaussian 0 C =
      2 / π * arcsin (C i j) := by
  let A (a b : ι) := {x : EuclideanSpace ℝ ι | x a < 0 ∧ 0 < x b}
  have hm (a b : ι) : MeasurableSet (A a b) :=
    EuclideanSpace.measurableSet_setOf_neg_and_pos a b
  have hint (a b : ι) : Integrable ((A a b).indicator (1 : EuclideanSpace ℝ ι → ℝ))
      (multivariateGaussian 0 C) :=
    (integrable_const (1 : ℝ)).indicator (hm a b)
  calc
    _ = ∫ x, (1 : ℝ) - 2 * ((A i j).indicator 1 x + (A j i).indicator 1 x)
          ∂multivariateGaussian 0 C := by
      refine integral_congr_ae ?_
      filter_upwards [ae_eval_ne_multivariateGaussian hC 0 (i := i) (by simp [hi]) 0,
        ae_eval_ne_multivariateGaussian hC 0 (i := j) (by simp [hj]) 0] with x hx hy
      rcases hx.lt_or_gt with hx | hx <;> rcases hy.lt_or_gt with hy | hy <;>
        norm_num [A, hx, hy, hx.not_gt, hy.not_gt, sign_of_pos, sign_of_neg]
    _ = _ := by
      rw [integral_sub (integrable_const _) (((hint i j).fun_add (hint j i)).const_mul _),
        integral_const_mul, integral_add (hint i j) (hint j i),
        integral_indicator_one (hm i j), integral_indicator_one (hm j i)]
      simp only [integral_const, probReal_univ, one_smul, A,
        measureReal_neg_pos_multivariateGaussian hC hi hj,
        measureReal_neg_pos_multivariateGaussian hC hj hi, hC.isHermitian.isSymm.apply i j]
      ring

/-- **Kendall's tau for Gaussian coordinates.** The expected product of the signs of the
differences between two independent observations is `(2 / π) arcsin (C i j)` when coordinates
`i` and `j` have unit variance. The observations may have any common mean. -/
theorem integral_sign_sub_mul_sub_multivariateGaussian (m : EuclideanSpace ℝ ι)
    (hC : C.PosSemidef) (hi : C i i = 1) (hj : C j j = 1) :
    ∫ p, Real.sign ((p.1 i - p.2 i) * (p.1 j - p.2 j))
      ∂(multivariateGaussian m C).prod (multivariateGaussian m C) =
        2 / π * arcsin (C i j) := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) C
  let R := ContinuousLinearMap.rotation (-(π / 4)) (E := EuclideanSpace ℝ ι)
  have hrot : (μ.prod μ).map (Prod.fst ∘ R) = multivariateGaussian 0 C := by
    rw [← Measure.map_map measurable_fst R.continuous.measurable,
      IsGaussian.map_rotation_eq_self (μ := μ) integral_id_multivariateGaussian]
    simp [μ]
  have hshift : μ.map (m + ·) = multivariateGaussian m C := by
    simp [μ, map_const_add_multivariateGaussian]
  rw [← hshift, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop)),
    ← integral_sign_mul_sign_multivariateGaussian hC hi hj]
  conv_rhs => rw [← hrot, integral_map (by fun_prop) (by fun_prop)]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  have hsign (a : ι) : Real.sign ((R p).1 a) = Real.sign (p.1 a - p.2 a) := by
    simp only [R, ContinuousLinearMap.rotation_apply, cos_neg, sin_neg, cos_pi_div_four,
      sin_pi_div_four, neg_smul, ← sub_eq_add_neg, ← smul_sub, PiLp.smul_apply,
      smul_eq_mul, PiLp.sub_apply]
    exact sign_mul_of_pos (by positivity) _
  simp only [Prod.map_fst, Prod.map_snd, PiLp.add_apply, add_sub_add_left_eq_sub,
    Function.comp_apply, hsign]
  rcases lt_trichotomy (p.1 i - p.2 i) 0 with h | h | h
  · have he := sign_mul_of_pos (neg_pos.mpr h) (p.1 j - p.2 j)
    simpa only [neg_mul, Real.sign_neg, neg_neg, sign_of_neg h, one_mul] using
      congrArg Neg.neg he
  · simp [h]
  · simp [sign_mul_of_pos h, sign_of_pos h]

/-- At correlation one half, population Kendall's tau is one third. -/
example :
    ∫ p, Real.sign ((p.1 0 - p.2 0) * (p.1 1 - p.2 1))
      ∂(multivariateGaussian 0 (corrMatrix2 (1 / 2))).prod
        (multivariateGaussian 0 (corrMatrix2 (1 / 2))) = 1 / 3 := by
  have hC : (corrMatrix2 (1 / 2)).PosSemidef := posSemidef_corrMatrix2_iff.mpr (by norm_num)
  have h := arcsin_eq_of_sin_eq sin_pi_div_six (by constructor <;> linarith [pi_pos])
  rw [integral_sign_sub_mul_sub_multivariateGaussian 0 hC
    (corrMatrix2_apply_self _ 0) (corrMatrix2_apply_self _ 1),
    corrMatrix2_apply_of_ne _ (by decide), h]
  field_simp
  ring

end TauCeti.Probability
