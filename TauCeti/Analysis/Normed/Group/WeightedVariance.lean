/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.BigOperators
public import TauCeti.Analysis.Normed.Group.Real
import TauCeti.Algebra.BigOperators.Finset.WeightedVariance

/-!
# The weighted variance decomposition in `ℝ≥0∞`

For nonnegative real weights `w i` summing to `1` and real points `b i` with weighted mean
`m = ∑ i, w i * b i`, the weighted variance decomposition `Finset.sum_mul_sub_sq_eq` holds with
squared extended norms in `ℝ≥0∞`:

`∑ i, w i * ‖a - b i‖ₑ ^ 2 = ‖a - m‖ₑ ^ 2 + ∑ i, w i * ‖m - b i‖ₑ ^ 2`.

This is the form in which the identity enters lower Lebesgue integrals, for example when it is
applied pointwise to quantile functions to describe quadratic Wasserstein barycenters on the real
line.

The conversion between the two sides, `Finset.sum_mul_edist_sq_eq_ofReal`, holds for points of any
seminormed group.

## Main results

* `Finset.sum_mul_edist_sq_eq_ofReal`: a weighted sum of squared extended distances is the image
  in `ℝ≥0∞` of the corresponding real sum.
* `Finset.sum_mul_enorm_sub_sq_eq`: the weighted variance decomposition in `ℝ≥0∞`.
-/

public section

open scoped ENNReal NNReal

namespace Finset

/-- The weighted sum `∑ i ∈ s, w i * d(y, x i) ^ 2` of squared extended distances, for
nonnegative weights `w i`, is the image in `ℝ≥0∞` of the corresponding real sum
`∑ i ∈ s, w i * ‖y - x i‖ ^ 2`. -/
theorem sum_mul_edist_sq_eq_ofReal {ι F : Type*} [SeminormedAddCommGroup F]
    (s : Finset ι) (w : ι → ℝ≥0) (y : F) (x : ι → F) :
    ∑ i ∈ s, (w i : ℝ≥0∞) * edist y (x i) ^ 2 =
      ENNReal.ofReal (∑ i ∈ s, (w i : ℝ) * ‖y - x i‖ ^ 2) := by
  simp only [edist_dist, dist_eq_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]

/-- **The weighted variance decomposition in `ℝ≥0∞`.** If the nonnegative weights `w i` sum to
`1` over `s`, then for every real `a` the weighted sum `∑ i ∈ s, w i * ‖a - b i‖ₑ ^ 2` equals
`‖a - m‖ₑ ^ 2 + ∑ i ∈ s, w i * ‖m - b i‖ₑ ^ 2`, where `m = ∑ i ∈ s, w i * b i` is the weighted
mean of the `b i`. -/
theorem sum_mul_enorm_sub_sq_eq {ι : Type*} (s : Finset ι) {w : ι → ℝ≥0}
    (hw : ∑ i ∈ s, w i = 1) (a : ℝ) (b : ι → ℝ) :
    ∑ i ∈ s, (w i : ℝ≥0∞) * ‖a - b i‖ₑ ^ 2 =
      ‖a - ∑ i ∈ s, (w i : ℝ) * b i‖ₑ ^ 2 +
        ∑ i ∈ s, (w i : ℝ≥0∞) * ‖∑ j ∈ s, (w j : ℝ) * b j - b i‖ₑ ^ 2 := by
  simp only [← eDist_eq_eNorm_sub, sum_mul_edist_sq_eq_ofReal]
  simp only [eDist_eq_eNorm_sub, Real.enorm_sq_eq_ofReal_sq, Real.norm_eq_abs, sq_abs]
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sum_nonneg fun i _ ↦ by positivity),
    sum_mul_sub_sq_eq s (w := fun i ↦ (w i : ℝ)) (by exact_mod_cast hw)]

end Finset
