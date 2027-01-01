/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin.Transpose
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.CrossCovariance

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
@[simp] theorem integral_norm_toEuclideanLin_sq_stdGaussian (A : Matrix m n ℝ) :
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
    (A.memLp_toEuclideanLin IsGaussian.memLp_two_id).norm
  have h := hmem.integrable_sq.abs_integral_le_sqrt_integral_sq (by simp)
  rw [A.integral_norm_toEuclideanLin_sq_stdGaussian, Real.sqrt_sq (norm_nonneg A)] at h
  exact le_of_abs_le h

open scoped RealInnerProductSpace in
/-- The expected maximum of `⟪w i • Aᴴ v i, g⟫` for a standard Gaussian vector `g`, vectors
`v i` of norm at most one, and weights of absolute value at most `C`, is at most `C` times the
expected Euclidean norm of `A g`. -/
theorem integral_sup'_weighted_inner_stdGaussian_le {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq m] (A : Matrix m n ℝ) (v : ι → EuclideanSpace ℝ m) (hv : ∀ i, ‖v i‖ ≤ 1)
    (w : ι → ℝ) {C : ℝ} (hw : ∀ i, ‖w i‖ ≤ C) :
    ∫ g, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⟪w i • Aᴴ.toEuclideanLin (v i), g⟫)
        ∂stdGaussian (EuclideanSpace ℝ n) ≤
      C * ∫ g, ‖A.toEuclideanLin g‖ ∂stdGaussian (EuclideanSpace ℝ n) := by
  have hA : Integrable (fun g ↦ A.toEuclideanLin g) (stdGaussian (EuclideanSpace ℝ n)) :=
    (LinearMap.toContinuousLinearMap A.toEuclideanLin).integrable_comp IsGaussian.integrable_id
  have h := integral_finset_sup'_inner_le_mul_integral_norm
    hA Finset.univ_nonempty (w := fun i ↦ w i • v i) fun i _ ↦
      (norm_smul (w i) (v i)).trans_le <|
        (mul_le_of_le_one_right (norm_nonneg _) (hv i)).trans (hw i)
  simpa only [real_inner_smul_left, ← A.inner_toEuclideanLin_eq_inner_conjTranspose] using h

end Matrix
