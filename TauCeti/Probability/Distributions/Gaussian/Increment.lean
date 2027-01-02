/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Increments of a multivariate Gaussian

The difference `x j - x i` of two coordinates of a Gaussian vector with mean `m` and positive
semidefinite covariance matrix `S` has law `N(m j - m i, S i i + S j j - 2 S i j)`
(`TauCeti.Probability.measurePreserving_eval_sub_eval_multivariateGaussian`). Its variance is
nonnegative by `Matrix.PosSemidef.add_sub_two_mul_apply_nonneg`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The increment `x j - x i` of a Gaussian vector with mean `m` and positive semidefinite
covariance `S` is Gaussian of mean `m j - m i` and variance `S i i + S j j - 2 S i j`. -/
theorem measurePreserving_eval_sub_eval_multivariateGaussian {m : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) :
    MeasurePreserving (fun x : EuclideanSpace ℝ ι ↦ x j - x i) (multivariateGaussian m S)
      (gaussianReal (m j - m i) (S i i + S j j - 2 * S i j).toNNReal) := by
  let v : EuclideanSpace ℝ ι := EuclideanSpace.single j 1 - EuclideanSpace.single i 1
  have hvar : v.ofLp ⬝ᵥ S.mulVec v.ofLp = S i i + S j j - 2 * S i j := by
    have hsymm : S j i = S i j := by simpa using hS.isHermitian.apply i j
    simp only [v, WithLp.ofLp_sub, PiLp.ofLp_single, Matrix.mulVec_sub, Matrix.mulVec_single_one,
      dotProduct_sub, sub_dotProduct, single_dotProduct, Matrix.col_apply, one_mul, hsymm]
    ring
  simpa only [hvar, v, inner_sub_left, EuclideanSpace.inner_single_left, map_one, one_mul] using
    measurePreserving_inner_multivariateGaussian (μ := m) hS v

end TauCeti.Probability
