/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Distributions.Gaussian.SupLipschitz
import TauCeti.Topology.MetricSpace.Lipschitz.Basic

/-!
# The Borell–TIS inequality for Gaussian vectors

Let `X` be a Gaussian vector in `ℝⁿ` with mean `m` and covariance matrix `S`, and let
`σ² = max_i S_ii` be the largest variance of a coordinate. The maximum `max_i X_i` of the
coordinates concentrates around its mean with the Gaussian tail of the largest variance:

`P(max_i X_i - E max_i X_i > u) ≤ exp (-u² / (2 σ²))` for every `u ≥ 0`

(`TauCeti.Probability.borell_tis_finite`). The bound involves only the largest variance, not
the number of coordinates or the correlations between them; this is what lets it pass to
suprema of Gaussian fields over infinite index sets, where `E max_i X_i` grows with the
number of coordinates while `σ²` stays bounded.

The tail bound is the Chernoff bound for the stronger statement that `max_i X_i - E max_i X_i`
has a sub-Gaussian moment generating function with variance proxy `σ²`
(`TauCeti.Probability.hasSubgaussianMGF_sup'_sub_integral_multivariateGaussian`); applied to
the negation (`ProbabilityTheory.HasSubgaussianMGF.neg`), the same statement bounds the lower
tail.

The maximum of the coordinates is `1`-Lipschitz for the sup norm, so this is a case of the
concentration of such functions of a Gaussian vector
(`TauCeti.Probability.hasSubgaussianMGF_sub_integral_multivariateGaussian`).

No positive semidefiniteness is assumed: when `S` is not positive semidefinite, Mathlib's
`multivariateGaussian m S` is the Dirac mass at `m` and the centred maximum vanishes, so the
sub-Gaussian bound holds with the proxy `max (max_i S_ii) 0` and the tail bound holds trivially.

## References

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer, 2007, Lemma 2.1.6 and
  the proof of Theorem 2.1.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Matrix

open scoped NNReal MatrixOrder

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}

/-- **Gaussian concentration of the maximum of a Gaussian vector.** For a Gaussian vector with
mean `m` and covariance matrix `S`, the maximum of the coordinates minus its mean has a
sub-Gaussian moment generating function with variance proxy the largest variance
`max_i S_ii` of a coordinate (truncated at `0`, which matters only when `S` is not positive
semidefinite and the law is a Dirac mass). -/
theorem hasSubgaussianMGF_sup'_sub_integral_multivariateGaussian [Nonempty ι] :
    HasSubgaussianMGF
      (fun x ↦ univ.sup' univ_nonempty (fun i ↦ x i) -
        ∫ y, univ.sup' univ_nonempty (fun i ↦ y i) ∂multivariateGaussian m S)
      (⨆ i, S i i).toNNReal (multivariateGaussian m S) := by
  have hmax : LipschitzWith 1 fun x : ι → ℝ ↦ univ.sup' univ_nonempty x :=
    (lipschitzWith_finset_sup'_apply univ_nonempty fun i _ ↦ LipschitzWith.eval i).weaken
      (Finset.sup_le fun _ _ ↦ le_rfl)
  simpa only [one_pow, one_mul] using hasSubgaussianMGF_sub_integral_multivariateGaussian hmax m
    fun i ↦ (le_ciSup (Finite.bddAbove_range fun j ↦ S j j) i).trans (Real.le_coe_toNNReal _)

/-- **The Borell–TIS inequality for Gaussian vectors** (Adler–Taylor, Lemma 2.1.6 and the proof
of Theorem 2.1.1). For a Gaussian vector with mean `m` and covariance matrix `S`, the maximum of
the coordinates exceeds its mean by more than `u ≥ 0` with probability at most
`exp (-u² / (2 max_i S_ii))`. When `max_i S_ii = 0` the right side is `exp 0 = 1`. -/
theorem borell_tis_finite [Nonempty ι] {u : ℝ} (hu : 0 ≤ u) :
    multivariateGaussian m S {x | u < univ.sup' univ_nonempty (fun i ↦ x i) -
        ∫ y, univ.sup' univ_nonempty (fun i ↦ y i) ∂multivariateGaussian m S} ≤
      ENNReal.ofReal (exp (-u ^ 2 / (2 * ⨆ i, S i i))) := by
  set μ := multivariateGaussian m S
  set X : EuclideanSpace ℝ ι → ℝ := fun x ↦ univ.sup' univ_nonempty (fun i ↦ x i) -
    ∫ y, univ.sup' univ_nonempty (fun i ↦ y i) ∂μ
  have hle : μ.real {x | u < X x} ≤ exp (-u ^ 2 / (2 * ⨆ i, S i i)) := by
    refine (measureReal_mono (Set.ofPred_subset_ofPred.2 fun _ ↦ le_of_lt)).trans ?_
    by_cases hS : 0 ≤ ⨆ i, S i i
    · have h := (hasSubgaussianMGF_sup'_sub_integral_multivariateGaussian
        (m := m) (S := S)).measure_ge_le hu
      rwa [Real.coe_toNNReal _ hS] at h
    · -- A negative largest diagonal entry makes the right side at least `1`.
      refine measureReal_le_one.trans (one_le_exp ?_)
      exact div_nonneg_of_nonpos (neg_nonpos.2 (sq_nonneg u)) (by linarith)
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (exp_pos _).le).2 hle

end TauCeti.Probability
