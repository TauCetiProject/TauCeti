/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Multivariate
import TauCeti.Probability.Concentration.Poincare.Herbst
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

As in Adler and Taylor, the statement reduces to the concentration of Lipschitz functions of
a standard Gaussian vector. The law of `X` is the image of the standard Gaussian under
`z ↦ m + √S z`, and the `i`th coordinate of `m + √S z` is `m_i + ⟪√S eᵢ, z⟫` with
`‖√S eᵢ‖² = (√S √S)_ii = S_ii`. So `z ↦ max_i (m + √S z)_i` is `σ`-Lipschitz, and Herbst's
argument under the Gaussian logarithmic Sobolev inequality with constant `1`
(`MeasureTheory.Measure.LogSobolevInequality.hasSubgaussianMGF_of_lipschitzWith` and
`TauCeti.Probability.logSobolevInequality_stdGaussian`) makes it sub-Gaussian about its mean
with variance proxy `σ²`.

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

/-- The squared norm of the `i`th column of `√S`, as an operator on `EuclideanSpace ℝ ι`, is at
most the largest diagonal entry of `S`: it is `S i i` when `S` is positive semidefinite, and `0`
otherwise, since then `√S = 0`. -/
private theorem norm_sq_toEuclideanCLM_sqrt_single_le (S : Matrix ι ι ℝ) (i : ι) :
    ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (EuclideanSpace.single i 1)‖ ^ 2 ≤
      ((⨆ j, S j j).toNNReal : ℝ) := by
  set A := toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt S)
  set e : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
  have hA : IsSelfAdjoint A := (CFC.sqrt_nonneg S).isSelfAdjoint.map _
  have hnorm : ‖A e‖ ^ 2 = (CFC.sqrt S * CFC.sqrt S) i i := by
    rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
      hA.adjoint_eq, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      inner_toEuclideanCLM]
    simp [e]
  rw [hnorm]
  by_cases hS : 0 ≤ S
  · rw [CFC.sqrt_mul_sqrt_self S hS]
    exact (le_ciSup (Finite.bddAbove_range fun j ↦ S j j) i).trans (Real.le_coe_toNNReal _)
  · simp [CFC.sqrt_of_not_nonneg hS]

/-- The maximum of the coordinates of `m + √S z` is a Lipschitz function of `z`, with constant
the square root of the largest diagonal entry of `S`. -/
private theorem lipschitzWith_sup'_add_toEuclideanCLM_sqrt [Nonempty ι] (m : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) :
    LipschitzWith (NNReal.sqrt (⨆ j, S j j).toNNReal) fun z ↦
      univ.sup' univ_nonempty fun i ↦ (m + toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z) i := by
  set A := toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt S)
  have hA : IsSelfAdjoint A := (CFC.sqrt_nonneg S).isSelfAdjoint.map _
  -- The `i`th coordinate of `m + A z` is `m i + ⟪A eᵢ, z⟫`.
  have hcoord (i : ι) (z : EuclideanSpace ℝ ι) :
      (m + A z) i = m i + inner ℝ (A (EuclideanSpace.single i 1)) z := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hA.adjoint_eq,
      EuclideanSpace.inner_single_left]
    simp
  have hlip (i : ι) : LipschitzWith ‖A (EuclideanSpace.single i 1)‖₊ fun z ↦ (m + A z) i := by
    refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
    rw [hcoord, hcoord, Real.dist_eq, add_sub_add_left_eq_sub, ← inner_sub_right, dist_eq_norm,
      coe_nnNorm]
    exact abs_real_inner_le_norm _ _
  refine (lipschitzWith_finset_sup'_apply univ_nonempty fun i _ ↦ hlip i).weaken ?_
  refine Finset.sup_le fun i _ ↦ NNReal.le_sqrt_iff_sq_le.2 ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_pow, coe_nnNorm]
  exact norm_sq_toEuclideanCLM_sqrt_single_le S i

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
  set F : EuclideanSpace ℝ ι → ℝ := fun x ↦ univ.sup' univ_nonempty fun i ↦ x i
  set φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun z ↦ m + toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z
  have hφ : Measurable φ := by fun_prop
  have hF : Continuous F := by fun_prop
  have hμ : multivariateGaussian m S = (stdGaussian (EuclideanSpace ℝ ι)).map φ := by
    rw [multivariateGaussian]
  -- Herbst's argument for the Lipschitz function `F ∘ φ` of the standard Gaussian.
  have hG := (logSobolevInequality_stdGaussian
    (EuclideanSpace ℝ ι)).hasSubgaussianMGF_of_lipschitzWith
      (lipschitzWith_sup'_add_toEuclideanCLM_sqrt m S)
  rw [Real.toNNReal_one, one_mul, NNReal.sq_sqrt] at hG
  -- Transport the bound along `φ`.
  have hint : ∫ y, F y ∂multivariateGaussian m S =
      ∫ z, F (φ z) ∂stdGaussian (EuclideanSpace ℝ ι) := by
    rw [hμ, integral_map hφ.aemeasurable hF.aestronglyMeasurable]
  have hX : Measurable fun x ↦ F x - ∫ y, F y ∂multivariateGaussian m S :=
    hF.measurable.sub_const _
  have hXφ := (HasSubgaussianMGF.id_map_iff (hX.comp hφ).aemeasurable).2
    (by simpa only [Function.comp_def, hint] using hG)
  rw [← Measure.map_map hX hφ, ← hμ] at hXφ
  exact (HasSubgaussianMGF.id_map_iff hX.aemeasurable).1 hXφ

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
