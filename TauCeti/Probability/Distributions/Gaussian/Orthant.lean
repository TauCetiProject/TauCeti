/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Maximum

/-!
# The equicorrelated Gaussian orthant with correlation one half

A centred Gaussian vector with unit variances and all correlations `1/2`, indexed by a finite type
with `n` elements, has all coordinates positive with probability `1 / (n + 1)`
(`TauCeti.Probability.measureReal_orthant_multivariateGaussian_equicorr_half`).

The proof realises the vector from a standard Gaussian vector `Z` indexed by `Option ι`, one more
coordinate than the target: `X i = (Z none - Z (some i)) / √2` has the stated covariance, and all
`X i` are positive exactly when `Z none` is the strict maximum of the coordinates of `Z`. Each
coordinate of a standard Gaussian vector indexed by a finite type with `m` elements is the strict
maximum with probability `1 / m` (`TauCeti.Probability.measureReal_stdGaussian_forall_ne_lt`).

For two coordinates the value `1/3` is Sheppard's quadrant probability `1/4 + arcsin(1/2)/(2π)`.

## Main results

* `TauCeti.Probability.measureReal_orthant_multivariateGaussian_equicorr_half`: the positive
  orthant probability `1 / (card ι + 1)` for the equicorrelated law with correlation `1/2`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix with rows `(Z none - Z (some i)) / √2`, which realises the equicorrelated
covariance with correlation `1/2` from a standard Gaussian vector indexed by `Option ι`. -/
private def equicorrHalfFactor : Matrix ι (Option ι) ℝ :=
  Matrix.of fun i ↦ Pi.single none (√2)⁻¹ - Pi.single (some i) (√2)⁻¹

private lemma equicorrHalfFactor_mul_transpose :
    equicorrHalfFactor * (1 : Matrix (Option ι) (Option ι) ℝ) *
        (equicorrHalfFactor : Matrix ι (Option ι) ℝ).transpose =
      Matrix.of fun i j : ι ↦ if i = j then (1 : ℝ) else 1 / 2 := by
  ext i j
  simp only [Matrix.mul_one, Matrix.mul_apply', Matrix.transpose_apply, equicorrHalfFactor,
    Matrix.of_apply, dotProduct_sub, dotProduct_single]
  rcases eq_or_ne i j with rfl | hij
  · norm_num [← mul_inv]
  · norm_num [hij, hij.symm, ← mul_inv]

private lemma equicorrHalfFactor_apply_pos_iff (z : EuclideanSpace ℝ (Option ι)) (i : ι) :
    0 < (equicorrHalfFactor : Matrix ι (Option ι) ℝ).mulVec z.ofLp i ↔ z (some i) < z none := by
  simp only [Matrix.mulVec, equicorrHalfFactor, Matrix.of_apply, sub_dotProduct,
    single_dotProduct]
  rw [← mul_sub, mul_pos_iff_of_pos_left (by positivity), sub_pos]

/-- **The equicorrelated orthant with correlation one half.** For a finite index type `ι`, the
centred Gaussian law on `EuclideanSpace ℝ ι` with unit variances and all correlations `1/2` gives
the open positive orthant the probability `1 / (card ι + 1)`.

For `ι = Fin 2` this is Sheppard's quadrant probability `1/3` at correlation `1/2`; for `ι` empty
the orthant is the whole space and the value is `1`. -/
theorem measureReal_orthant_multivariateGaussian_equicorr_half :
    (multivariateGaussian 0 (Matrix.of fun i j : ι ↦ if i = j then (1 : ℝ) else 1 / 2)).real
        {x | ∀ i, 0 < x i} =
      1 / (Fintype.card ι + 1) := by
  have hmap := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Option ι))
    Matrix.PosSemidef.one equicorrHalfFactor 0
  rw [map_zero, add_zero, equicorrHalfFactor_mul_transpose, multivariateGaussian_zero_one] at hmap
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ ι | ∀ i, 0 < x i} := by
    simp only [ofPred_forall]
    exact .iInter fun i ↦ measurableSet_lt measurable_const (by fun_prop)
  have hpre : (fun z ↦ (equicorrHalfFactor : Matrix ι (Option ι) ℝ).toEuclideanLin z + 0) ⁻¹'
      {x | ∀ i, 0 < x i} = {z | ∀ k ≠ none, z k < z none} := by
    ext z
    simp [equicorrHalfFactor_apply_pos_iff, Option.forall]
  rw [← hmap, map_measureReal_apply (by fun_prop) hmeas, hpre,
    measureReal_stdGaussian_forall_ne_lt, Fintype.card_option, Nat.cast_add, Nat.cast_one,
    one_div]

end TauCeti.Probability
