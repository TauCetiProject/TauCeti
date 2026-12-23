/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Matrix.RowMajor
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.RowMajor.L2OpNorm
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Multivariate
import TauCeti.Probability.Concentration.Poincare.Herbst
import TauCeti.Probability.RandomMatrices.Ginibre.OperatorNorm

/-!
# Upper tail of the largest singular value of a Gaussian matrix

For an `m × s` matrix `G` of independent standard real Gaussians and `t ≥ 0`,
`TauCeti.Probability.singularValues_toMatrix_upper_tail` bounds the probability that
the largest singular value of `G / √m` is at least `1 + √(s/m) + t` by `exp (-m t² / 2)`.
The finite-index form `TauCeti.Probability.singularValues_toMatrix_upper_tail_of_fintype`
allows a fixed set of columns of a Gaussian measurement matrix to serve as the column index type.
The threshold uses the mean bound `E ‖G‖ ≤ √m + √s` from
`TauCeti.Probability.integral_l2_opNorm_toMatrix_le`.

## References

* K. R. Davidson and S. J. Szarek, *Local operator theory, random matrices and Banach spaces*
  (2001), Theorem II.13, upper estimate.
* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing* (2013),
  Theorem 9.26, p. 291, upper tail. The bound here also covers `m ≤ s` and empty matrices.
-/

public section

open EuclideanSpace MeasureTheory ProbabilityTheory Real
open scoped Matrix.Norms.L2Operator

namespace TauCeti.Probability

open Fintype (card) in
/-- For a standard real Gaussian matrix with `m` rows and `s` columns indexed by arbitrary
finite types, the largest singular value after scaling by `1 / √m` is at least
`1 + √(s/m) + t` with probability at most `exp (-m t² / 2)` for `t ≥ 0`.
At `m = 0` the scale and `s/m` are zero. The event is empty if either dimension is zero. -/
theorem singularValues_toMatrix_upper_tail_of_fintype {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (EuclideanSpace ℝ (I × J))).real
      {x | 1 + √((card J : ℝ) / card I) + t ≤
        (Matrix.toEuclideanLin ((√(card I : ℝ))⁻¹ • toMatrix x)).singularValues 0} ≤
      Real.exp (-(card I : ℝ) * t ^ 2 / 2) := by
  rcases (card I).eq_zero_or_pos with hm | hm
  · simp [hm]
  have hroot : 0 < √(card I : ℝ) := by positivity
  -- Apply Herbst's argument to the 1-Lipschitz function x ↦ ‖toMatrix x‖.
  have hLS := logSobolevInequality_stdGaussian (EuclideanSpace ℝ (I × J))
  have hmgf := hLS.hasSubgaussianMGF_of_lipschitzWith lipschitzWith_toMatrix_l2_opNorm.norm
  have htail := hmgf.measure_ge_le (mul_nonneg hroot.le ht)
  refine (measureReal_mono ?_).trans (htail.trans_eq ?_)
  · -- The unscaled threshold is √m + √s + √m t, at least √m t above the mean.
    refine Set.ofPred_subset_ofPred.mpr fun x hx ↦ ?_
    rw [← Matrix.l2_opNorm_eq_singularValues_zero, le_norm_inv_smul_iff hroot] at hx
    simp only [Real.sqrt_div (Nat.cast_nonneg (card J)), mul_add, mul_one,
      mul_div_cancel₀ _ hroot.ne'] at hx
    rw [le_sub_iff_add_le']
    exact (add_le_add_left integral_l2_opNorm_toMatrix_le _).trans hx
  · simp [mul_pow, Real.sq_sqrt, neg_mul]

/-- For `t ≥ 0`, the largest singular value of an `m × s` standard real Gaussian matrix
scaled by `1 / √m` is at least `1 + √(s/m) + t` with probability at most `exp (-m t² / 2)`. -/
theorem singularValues_toMatrix_upper_tail {m s : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (EuclideanSpace ℝ (Fin m × Fin s))).real
      {x | 1 + √((s : ℝ) / m) + t ≤
        (Matrix.toEuclideanLin ((√(m : ℝ))⁻¹ • toMatrix x)).singularValues 0} ≤
      Real.exp (-(m : ℝ) * t ^ 2 / 2) := by
  simpa only [Fintype.card_fin] using
    singularValues_toMatrix_upper_tail_of_fintype (I := Fin m) (J := Fin s) ht

end TauCeti.Probability
