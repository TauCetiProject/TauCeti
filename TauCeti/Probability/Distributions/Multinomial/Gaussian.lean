/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Multinomial.Basic
public import TauCeti.Probability.Moments.Covariance.Basic

import TauCeti.Geometry.Convex.ConvexSpace.NNReal
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Projection
import TauCeti.Probability.Distributions.Multinomial.Moments

/-!
# The Gaussian law of one multinomial trial

The centred Gaussian law `N(0, diag(p) - p pᵀ)`, whose covariance is that of one multinomial
trial with cell probabilities `pᵢ > 0`, is the law that the multivariate central limit theorem
gives for the standardized multinomial counts; that convergence is not proved in this file.
Scaling by `diag(p)^{-1/2}` turns its covariance into `I - √p √pᵀ`, the orthogonal projection
onto `√p^⊥`, so the squared norm of the scaled vector has the chi-squared law with `k - 1`
degrees of freedom, where `k` is the number of cells.

## Main results

* `TauCeti.Probability.map_norm_sq_diagonal_multivariateGaussian_covMatrix_multinomialMeasure`:
  the squared norm of `diag(p)^{-1/2} x` under `N(0, diag(p) - p pᵀ)` has law `χ²_{k-1}`.

The route follows `tendstoInDistribution_pearson_statistic` in
`CKSD/Asymptotics/AsymptoticTheory.lean` of lean-CKSD (<https://github.com/bjbraams/lean-CKSD>).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Convexity TauCeti.Probability
open scoped NNReal Matrix

attribute [local instance] isProbabilityMeasure_multinomialMeasure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace TauCeti.Probability

/-- **Chi-squared law of the scaled one-trial Gaussian.** For cell probabilities
`pᵢ > 0`, under the centred Gaussian law whose covariance is that of one multinomial trial,
`diag(p) - p pᵀ`, the squared norm of `diag(p)^{-1/2} x` has the chi-squared law with `k - 1`
degrees of freedom, where `k` is the number of cells. -/
theorem map_norm_sq_diagonal_multivariateGaussian_covMatrix_multinomialMeasure
    (p : StdSimplex ℝ≥0 ι) (hp : ∀ i, 0 < p.weights i) :
    (multivariateGaussian 0 (covMatrix ((multinomialMeasure 1 p).map multinomialToEuclidean))).map
        (fun v ↦ ‖(Matrix.diagonal fun i ↦ (√(p.weights i : ℝ))⁻¹).toEuclideanLin v‖ ^ 2) =
      chiSquaredMeasure (Fintype.card ι - 1 : ℕ) := by
  set C := covMatrix ((multinomialMeasure 1 p).map multinomialToEuclidean)
  set L : Matrix ι ι ℝ := Matrix.diagonal fun i ↦ (√(p.weights i : ℝ))⁻¹ with hL
  let r : ι → ℝ := fun i ↦ √(p.weights i : ℝ)
  have hr0 (i : ι) : 0 < r i := Real.sqrt_pos.2 (by exact_mod_cast hp i)
  have hrr (i : ι) : r i ^ 2 = p.weights i := Real.sq_sqrt (NNReal.coe_nonneg _)
  have hC : C.PosSemidef :=
    posSemidef_covMatrix _ (memLp_id_map_multinomialToEuclidean_multinomialMeasure 1 p)
  have hCe : C = Matrix.diagonal (fun i ↦ (p.weights i : ℝ)) -
      Matrix.vecMulVec (fun i ↦ (p.weights i : ℝ)) fun i ↦ (p.weights i : ℝ) := by
    simp only [C, covMatrix_map_multinomialToEuclidean_multinomialMeasure, Nat.cast_one,
      one_smul]
    congr
    exact Subsingleton.elim _ _
  have hLC : L * C * L.transpose = 1 - Matrix.vecMulVec r r := by
    ext i j
    simp only [hL, hCe, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply, Matrix.one_apply]
    have hi := (hr0 i).ne'
    have hj := (hr0 j).ne'
    split_ifs with h
    · subst h
      rw [← hrr i, Real.sqrt_sq (hr0 i).le]
      field_simp
    · rw [← hrr i, ← hrr j, Real.sqrt_sq (hr0 i).le, Real.sqrt_sq (hr0 j).le]
      field_simp
      ring
  have hu : ‖WithLp.toLp 2 r‖ = 1 := by
    simp [EuclideanSpace.norm_eq, hrr, StdSimplex.sum_coe_weights]
  have h := map_affine_multivariateGaussian 0 hC L 0
  simp only [add_zero, map_zero] at h
  have hg : (fun v ↦ ‖L.toEuclideanLin v‖ ^ 2) = (fun v ↦ ‖v‖ ^ 2) ∘ fun x ↦ L.toEuclideanLin x :=
    rfl
  rw [hg, ← Measure.map_map (by fun_prop)
    (LinearMap.continuous_of_finiteDimensional _).measurable, h, hLC]
  have h' := map_norm_sq_multivariateGaussian_one_sub_vecMulVec hu
  rwa [WithLp.ofLp_toLp] at h'

end TauCeti.Probability
