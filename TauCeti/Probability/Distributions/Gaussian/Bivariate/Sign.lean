/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Basic.Real.Sign
public import TauCeti.Probability.Distributions.Gaussian.Bivariate.Basic
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.DiagonalScaling
import TauCeti.Basic.Real.Sign
import TauCeti.MeasureTheory.Function.Sign
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Gaussian sign correlation and Kendall's tau

For two positive-variance coordinates of a centred Gaussian vector, the expected product of
their signs is `(2 / π) arcsin ρ`, where `ρ` is their correlation. This is the sign form of
Sheppard's quadrant formula, using `TauCeti.Probability.measureReal_neg_pos_multivariateGaussian`
for the two possible orders of opposite signs after scaling to unit variance.

Population Kendall's tau compares two independent observations by taking the signs of the
coordinate differences. By `IsGaussian.integral_comp_smul_add_sqrt_smul`, the difference
divided by `√2` has the centred law, so the same formula holds for Kendall's tau regardless
of the mean. Both results include perfect positive and negative correlation.
If either variance is zero, both expectations vanish.

## References

* W. F. Sheppard, *On the calculation of the double integral expressing normal correlation*,
  Trans. Cambridge Philos. Soc. **19** (1900), 23–66.
* A. W. van der Vaart, *Asymptotic Statistics*, Example 12.5, for Kendall's kernel.
-/

public section

open MeasureTheory ProbabilityTheory Real Set

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℝ} {i j : ι}

private theorem integral_sign_mul_sign_multivariateGaussian_of_unit_variance
    (hC : C.PosSemidef)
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

/-- **Gaussian sign correlation.** The mean product of two coordinate signs of a centred
Gaussian vector is `(2 / π) arcsin ρ`, with correlation `ρ` taken as zero if either variance
vanishes. -/
theorem integral_sign_mul_sign_multivariateGaussian (hC : C.PosSemidef) (i j : ι) :
    ∫ x, Real.sign (x i) * Real.sign (x j) ∂multivariateGaussian 0 C =
      2 / π * arcsin (C i j / √(C i i * C j j)) := by
  have hzero (k : ι) (hk : C k k = 0) : ∀ᵐ x ∂multivariateGaussian 0 C, x k = 0 := by
    apply (measurePreserving_eval_multivariateGaussian (μ := 0) hC
      (i := k)).quasiMeasurePreserving.ae
      (p := fun t ↦ t = 0)
    simp [hk, ae_dirac_eq]
  rcases (hC.diag_nonneg (i := i)).eq_or_lt with hi | hi
  · rw [← hi, zero_mul, sqrt_zero, div_zero, arcsin_zero, mul_zero]
    exact integral_eq_zero_of_ae (by filter_upwards [hzero i hi.symm] with x hx; simp [hx])
  rcases (hC.diag_nonneg (i := j)).eq_or_lt with hj | hj
  · rw [← hj, mul_zero, sqrt_zero, div_zero, arcsin_zero, mul_zero]
    exact integral_eq_zero_of_ae (by filter_upwards [hzero j hj.symm] with x hx; simp [hx])
  let D := Matrix.diagonal fun k ↦ (√(C k k))⁻¹
  have hD : D * C * D.transpose = C.unitDiagonalScaling := by
    rw [C.unitDiagonalScaling_eq_diagonal_mul_mul_diagonal fun _ ↦ hC.diag_nonneg]
    simp [D]
  have hpsd : C.unitDiagonalScaling.PosSemidef := by
    rw [← hD, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hC.mul_mul_conjTranspose_same D
  have hmap : (multivariateGaussian 0 C).map D.toEuclideanLin =
      multivariateGaussian 0 C.unitDiagonalScaling := by
    simpa [hD] using map_affine_multivariateGaussian 0 hC D 0
  rw [← Matrix.unitDiagonalScaling_apply,
    ← integral_sign_mul_sign_multivariateGaussian_of_unit_variance hpsd
      (Matrix.unitDiagonalScaling_apply_self hi) (Matrix.unitDiagonalScaling_apply_self hj),
    ← hmap, integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [D, Matrix.mulVec_diagonal, sign_mul_of_pos (inv_pos.mpr (sqrt_pos.mpr hi)),
    sign_mul_of_pos (inv_pos.mpr (sqrt_pos.mpr hj))]

/-- **Kendall's tau for Gaussian coordinates.** For two independent observations with any
common mean, the expected sign of the product of the coordinate differences is
`(2 / π) arcsin ρ`, with correlation `ρ` taken as zero if either variance vanishes. -/
theorem integral_sign_sub_mul_sub_multivariateGaussian_prod (m : EuclideanSpace ℝ ι)
    (hC : C.PosSemidef) (i j : ι) :
    ∫ p, Real.sign ((p.1 i - p.2 i) * (p.1 j - p.2 j))
      ∂(multivariateGaussian m C).prod (multivariateGaussian m C) =
        2 / π * arcsin (C i j / √(C i i * C j j)) := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) C
  have hshift : μ.map (m + ·) = multivariateGaussian m C := by
    simp [μ, map_const_add_multivariateGaussian]
  have ha : |-√(1 / 2)| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg (sqrt_nonneg _), Real.sqrt_le_iff]
    norm_num
  have hs : 1 - (-√(1 / 2)) ^ 2 = (1 : ℝ) / 2 := by
    rw [neg_sq, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [← hshift, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop)),
    ← integral_sign_mul_sign_multivariateGaussian hC i j,
    ← IsGaussian.integral_comp_smul_add_sqrt_smul (μ := μ) integral_id_multivariateGaussian
      ha (f := fun x ↦ Real.sign (x i) * Real.sign (x j)) (by fun_prop), hs]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [neg_smul, neg_add_eq_sub, ← smul_sub, ← neg_sub p.1 p.2]
  simp only [Prod.map_fst, Prod.map_snd, PiLp.add_apply, add_sub_add_left_eq_sub,
    PiLp.smul_apply, smul_eq_mul, PiLp.neg_apply, PiLp.sub_apply,
    sign_mul_of_pos (by positivity : 0 < √(1 / 2)), Real.sign_neg, neg_mul_neg, Real.sign_mul]

/-- At correlation one half, population Kendall's tau is one third. -/
example :
    ∫ p, Real.sign ((p.1 0 - p.2 0) * (p.1 1 - p.2 1))
      ∂(multivariateGaussian 0 (corrMatrix2 (1 / 2))).prod
        (multivariateGaussian 0 (corrMatrix2 (1 / 2))) = 1 / 3 := by
  have hC : (corrMatrix2 (1 / 2)).PosSemidef := posSemidef_corrMatrix2_iff.mpr (by norm_num)
  have h := arcsin_eq_of_sin_eq sin_pi_div_six (by constructor <;> linarith [pi_pos])
  rw [integral_sign_sub_mul_sub_multivariateGaussian_prod 0 hC 0 1,
    corrMatrix2_apply_of_ne _ (by decide), corrMatrix2_apply_self, corrMatrix2_apply_self,
    one_mul, sqrt_one, div_one, h]
  field_simp
  ring

end TauCeti.Probability
