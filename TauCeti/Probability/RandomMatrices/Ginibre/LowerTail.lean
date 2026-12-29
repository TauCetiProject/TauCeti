/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.Ginibre.UpperTail
import TauCeti.Analysis.Matrix.RowMajor.MinimalStretch
import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Multivariate
import TauCeti.Probability.Concentration.Poincare.Herbst
import TauCeti.Probability.RandomMatrices.Ginibre.LeastSingularValue

/-!
# Lower tail of the smallest singular value of a Gaussian matrix

For an `m × s` matrix `G` of independent standard real Gaussians with `s ≥ 1` and `t ≥ 0`,
`TauCeti.Probability.singularValues_toMatrix_lower_tail` bounds the probability that the smallest
singular value of `G / √m`, the singular value of index `s - 1`, is at most `1 - √(s/m) - t` by
`exp (-m t² / 2)`. The finite-index form
`TauCeti.Probability.singularValues_toMatrix_lower_tail_of_fintype` allows arbitrary finite row and
column index types. Together with the upper tail of the largest singular value
(`TauCeti.Probability.singularValues_toMatrix_upper_tail`) this gives the two-sided statement
`TauCeti.Probability.singularValues_toMatrix_tail`.

The smallest singular value is a `1`-Lipschitz function of the entries, so Herbst's argument
bounds its deviation below its mean, and the mean is at least `√m - √s` by
`TauCeti.Probability.sqrt_sub_sqrt_le_integral_minimalStretch`. At `m = 0` the scale `1 / √m`
and `s/m` are zero and the bound is `1`.

## Main results

* `TauCeti.Probability.singularValues_toMatrix_lower_tail_of_fintype`,
  `TauCeti.Probability.singularValues_toMatrix_lower_tail`: the lower tail of the smallest
  singular value.
* `TauCeti.Probability.singularValues_toMatrix_tail`: the tails of the largest and the smallest
  singular values together.

## References

* K. R. Davidson and S. J. Szarek, *Local operator theory, random matrices and Banach spaces*
  (2001), Theorem II.13, lower estimate.
* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing* (2013),
  Theorem 9.26, p. 291. There `m > s` is assumed; the bound here holds for all `m` and `s ≥ 1`.
-/

public section

open EuclideanSpace MeasureTheory ProbabilityTheory Real

namespace TauCeti.Probability

open Fintype (card) in
/-- For a standard real Gaussian matrix with `m` rows and `s ≥ 1` columns indexed by arbitrary
finite types, the smallest singular value (index `s - 1`) after scaling by `1 / √m` is at most
`1 - √(s/m) - t` with probability at most `exp (-m t² / 2)` for `t ≥ 0`.
At `m = 0` the scale and `s/m` are zero, and the bound is `1`. -/
theorem singularValues_toMatrix_lower_tail_of_fintype {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] [Nonempty J] {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (EuclideanSpace ℝ (I × J))).real
      {x | (Matrix.toEuclideanLin ((√(card I : ℝ))⁻¹ • toMatrix x)).singularValues (card J - 1) ≤
        1 - √((card J : ℝ) / card I) - t} ≤
      Real.exp (-(card I : ℝ) * t ^ 2 / 2) := by
  rcases (card I).eq_zero_or_pos with hm | hm
  · simp [hm]
  have hroot : 0 < √(card I : ℝ) := by positivity
  -- Herbst's argument for the negation of the 1-Lipschitz function `x ↦ s_min(toMatrix x)`.
  have hLS := logSobolevInequality_stdGaussian (EuclideanSpace ℝ (I × J))
  have htail := (hLS.hasSubgaussianMGF_of_lipschitzWith
    lipschitzWith_minimalStretch_toMatrix).neg.measure_ge_le (mul_nonneg hroot.le ht)
  refine (measureReal_mono ?_).trans (htail.trans_eq ?_)
  · -- The unscaled threshold is `√m - √s - √m t`, at least `√m t` below the mean.
    have hmin (A : EuclideanSpace ℝ J →ₗ[ℝ] EuclideanSpace ℝ I) :
        A.singularValues (card J - 1) = A.minimalStretch := by
      rw [LinearMap.minimalStretch_def, finrank_euclideanSpace]
    refine Set.ofPred_subset_ofPred.mpr fun x hx ↦ ?_
    rw [map_smul, hmin, LinearMap.minimalStretch_smul, norm_inv, norm_of_nonneg hroot.le,
      inv_mul_le_iff₀ hroot] at hx
    simp only [Real.sqrt_div (Nat.cast_nonneg (card J)), mul_sub, mul_one,
      mul_div_cancel₀ _ hroot.ne'] at hx
    simp only [Pi.neg_apply, neg_sub]
    linarith [sqrt_sub_sqrt_le_integral_minimalStretch (m := I) (n := J)]
  · simp [mul_pow, Real.sq_sqrt, neg_mul]

/-- For `s ≥ 1` and `t ≥ 0`, the smallest singular value (index `s - 1`) of an `m × s` standard
real Gaussian matrix scaled by `1 / √m` is at most `1 - √(s/m) - t` with probability at most
`exp (-m t² / 2)`. -/
theorem singularValues_toMatrix_lower_tail {m s : ℕ} (hs : 1 ≤ s) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (EuclideanSpace ℝ (Fin m × Fin s))).real
      {x | (Matrix.toEuclideanLin ((√(m : ℝ))⁻¹ • toMatrix x)).singularValues (s - 1) ≤
        1 - √((s : ℝ) / m) - t} ≤
      Real.exp (-(m : ℝ) * t ^ 2 / 2) := by
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  simpa only [Fintype.card_fin] using
    singularValues_toMatrix_lower_tail_of_fintype (I := Fin m) (J := Fin s) ht

/-- **Tails of the extreme singular values of a Gaussian matrix** (Foucart–Rauhut,
Theorem 9.26). For an `m × s` standard real Gaussian matrix `G` with `s ≥ 1` and `t ≥ 0`, the
largest singular value (index `0`) of `G / √m` is at least `1 + √(s/m) + t`, and the smallest
(index `s - 1`) is at most `1 - √(s/m) - t`, each with probability at most `exp (-m t² / 2)`. -/
theorem singularValues_toMatrix_tail {m s : ℕ} (hs : 1 ≤ s) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (EuclideanSpace ℝ (Fin m × Fin s))).real
        {x | 1 + √((s : ℝ) / m) + t ≤
          (Matrix.toEuclideanLin ((√(m : ℝ))⁻¹ • toMatrix x)).singularValues 0} ≤
        Real.exp (-(m : ℝ) * t ^ 2 / 2) ∧
      (stdGaussian (EuclideanSpace ℝ (Fin m × Fin s))).real
        {x | (Matrix.toEuclideanLin ((√(m : ℝ))⁻¹ • toMatrix x)).singularValues
            (s - 1) ≤ 1 - √((s : ℝ) / m) - t} ≤
        Real.exp (-(m : ℝ) * t ^ 2 / 2) :=
  ⟨singularValues_toMatrix_upper_tail ht, singularValues_toMatrix_lower_tail hs ht⟩

end TauCeti.Probability
