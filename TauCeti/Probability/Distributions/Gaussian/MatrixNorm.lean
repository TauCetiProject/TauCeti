/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Norm moments of matrix images of Gaussian vectors

For a fixed real matrix `A` and a standard Gaussian vector `g`, the squared Euclidean norm of
`A g` has mean `‖A‖_F²`. The covariance matrix of `A g` is `A Aᵀ`, whose trace
is the squared Frobenius norm. Consequently the mean Euclidean norm of `A g` is at most `‖A‖_F`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Frobenius in
/-- The expected squared Euclidean norm of the image of a standard Gaussian vector under a
matrix is the squared Frobenius norm of the matrix. -/
theorem integral_norm_toEuclideanLin_sq_stdGaussian (A : Matrix m n ℝ) :
    ∫ x, ‖A.toEuclideanLin x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ n) = ‖A‖ ^ 2 := by
  classical
  have htrace : ‖A‖ ^ 2 = (A * Aᴴ).trace := frobenius_norm_sq_eq_trace A
  rw [A.integral_comp_toEuclideanLin_stdGaussian (f := fun x ↦ ‖x‖ ^ 2)
      (Continuous.aestronglyMeasurable (by fun_prop)),
    htrace, ← conjTranspose_eq_transpose_of_trivial]
  simpa only [sub_zero] using
    TauCeti.Probability.integral_norm_sub_sq_multivariateGaussian
      (posSemidef_self_mul_conjTranspose A) 0

open scoped Matrix.Norms.Frobenius in
/-- The expected Euclidean norm of the image of a standard Gaussian vector under a matrix
is at most the Frobenius norm of the matrix. -/
theorem integral_norm_toEuclideanLin_stdGaussian_le (A : Matrix m n ℝ) :
    ∫ x, ‖A.toEuclideanLin x‖ ∂stdGaussian (EuclideanSpace ℝ n) ≤ ‖A‖ := by
  have hmem : MemLp (fun x ↦ ‖A.toEuclideanLin x‖) 2 (stdGaussian (EuclideanSpace ℝ n)) :=
    ((IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ n))).continuousLinearMap_comp
      (LinearMap.toContinuousLinearMap A.toEuclideanLin)).norm
  have h := variance_nonneg (fun x ↦ ‖A.toEuclideanLin x‖) (stdGaussian (EuclideanSpace ℝ n))
  rw [variance_eq_sub hmem, sub_nonneg] at h
  simp only [Pi.pow_apply, integral_norm_toEuclideanLin_sq_stdGaussian] at h
  exact (le_abs_self _).trans (Real.abs_le_sqrt h) |>.trans_eq (Real.sqrt_sq (norm_nonneg A))

end Matrix
