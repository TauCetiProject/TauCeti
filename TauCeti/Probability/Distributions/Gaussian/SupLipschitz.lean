/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.Log.SumExp.Basic
import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Multivariate
import TauCeti.Probability.Concentration.Poincare.Herbst
import TauCeti.Probability.Concentration.SubgaussianTail
import TauCeti.Probability.Moments.SubGaussian.Basic
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Gaussian concentration of functions that are Lipschitz for the sup norm

Let `X` be a Gaussian vector indexed by a finite set `ι`, whose coordinates have variance at most
`a`, and let `f : (ι → ℝ) → ℝ` be `K`-Lipschitz for the sup norm. Then `f X - E f X` is
sub-Gaussian with variance proxy `K² a`. The bound involves neither the number of coordinates nor
their correlations. The logarithmic Sobolev inequality of the law of `X`
(`TauCeti.Probability.logSobolevInequality_multivariateGaussian`) would give the largest eigenvalue
of the covariance matrix in place of `a`, for functions that are Lipschitz for the Euclidean norm.

Two such functions, both with `K = 1`, are the maximum of the coordinates, which gives the
Borell–TIS inequality (`TauCeti.Probability.borell_tis_finite`), and `x ↦ log (∑ i, w i exp (x i))`
for weights `w i ≥ 0`, the free energy of a system with Gaussian energies.

## Main results

* `TauCeti.Probability.hasSubgaussianMGF_sub_integral_multivariateGaussian`: the bound for a
  function that is Lipschitz for the sup norm.
* `TauCeti.Probability.measureReal_le_abs_log_sum_exp_sub_integral_le` and
  `TauCeti.Probability.variance_log_sum_mul_exp_multivariateGaussian_le`: the tail bound
  `2 exp (-t² / (2 a))` and the variance bound `a` for `log (∑ i, w i exp (X i))`.

## Implementation notes

The vector `X` has the law of `m + √S Z`, with `Z` standard Gaussian. The `i`th coordinate of
`m + √S z` is `m i + ⟪√S eᵢ, z⟫` with `‖√S eᵢ‖² = S i i`, so `z ↦ m + √S z` is `√a`-Lipschitz from
the Euclidean norm to the sup norm. The concentration of Lipschitz functions of `Z` gives the
result.

No positive semidefiniteness is assumed: when `S` is not positive semidefinite, Mathlib's
`multivariateGaussian m S` is the Dirac mass at `m`, and the bounds hold for every `a ≥ 0`.

## References

* D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013, Theorem 1.2, which has `4 a`
  in place of `2 a` in the tail bound.
* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer, 2007, Lemma 2.1.6 and
  the proof of Theorem 2.1.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix

open scoped NNReal MatrixOrder

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} {a : ℝ≥0}

/-- If the diagonal entries of `S` are at most `a`, then `z ↦ m + √S z` is `√a`-Lipschitz from the
Euclidean norm to the sup norm. -/
private theorem lipschitzWith_add_toEuclideanCLM_sqrt (m : EuclideanSpace ℝ ι)
    (hS : ∀ i, S i i ≤ a) :
    LipschitzWith (NNReal.sqrt a) fun (z : EuclideanSpace ℝ ι) (i : ι) ↦
      (m + toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z) i := by
  set A := toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt S)
  have hA : IsSelfAdjoint A := (CFC.sqrt_nonneg S).isSelfAdjoint.map _
  -- The `i`th coordinate of `m + A z` is `m i + ⟪A eᵢ, z⟫`.
  have hcoord (i : ι) (z : EuclideanSpace ℝ ι) :
      (m + A z) i = m i + inner ℝ (A (EuclideanSpace.single i 1)) z := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hA.adjoint_eq,
      EuclideanSpace.inner_single_left]
    simp
  have hlip (i : ι) : LipschitzWith ‖A (EuclideanSpace.single i 1)‖₊ fun z ↦ (m + A z) i := by
    simpa only [hcoord, zero_add, innerSL_apply_apply] using (LipschitzWith.const (m i)).add
      ((innerSL ℝ (A (EuclideanSpace.single i 1))).lipschitzWith.weaken
        (innerSL_apply_norm _ _).le)
  refine LipschitzWith.pi fun i ↦ (hlip i).weaken (NNReal.le_sqrt_iff_sq_le.2 ?_)
  rw [← NNReal.coe_le_coe, NNReal.coe_pow, coe_nnNorm]
  -- `‖√S eᵢ‖² = (√S √S)ᵢᵢ`, which is `S i i` when `0 ≤ S` and `0` otherwise, since then `√S = 0`.
  have hnorm := norm_sq_toEuclideanCLM_sqrt_single S i
  rw [RCLike.ofReal_real_eq_id, id_eq] at hnorm
  rw [hnorm]
  by_cases h : 0 ≤ S
  · rw [CFC.sqrt_mul_sqrt_self S h]
    exact hS i
  · simp [CFC.sqrt_of_not_nonneg h]

/-- **Gaussian concentration for the sup norm.** If the coordinates of a Gaussian vector have
variance at most `a`, a function of the vector that is `K`-Lipschitz for the sup norm is
sub-Gaussian about its mean with variance proxy `K² a`. -/
theorem hasSubgaussianMGF_sub_integral_multivariateGaussian {f : (ι → ℝ) → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (m : EuclideanSpace ℝ ι) (hS : ∀ i, S i i ≤ a) :
    HasSubgaussianMGF
      (fun x ↦ f (fun i ↦ x i) - ∫ y, f (fun i ↦ y i) ∂multivariateGaussian m S)
      (K ^ 2 * a) (multivariateGaussian m S) := by
  set φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun z ↦ m + toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z
  have hφ : HasLaw φ (multivariateGaussian m S) (stdGaussian (EuclideanSpace ℝ ι)) :=
    ⟨by fun_prop, by rw [multivariateGaussian]⟩
  have hF : Continuous fun x : EuclideanSpace ℝ ι ↦ f fun i ↦ x i :=
    hf.continuous.comp (by fun_prop)
  -- Herbst's argument for the Lipschitz function `z ↦ f (φ z)` of the standard Gaussian.
  have hG := (logSobolevInequality_stdGaussian
    (EuclideanSpace ℝ ι)).hasSubgaussianMGF_of_lipschitzWith
      (hf.comp (lipschitzWith_add_toEuclideanCLM_sqrt m hS))
  rw [Real.toNNReal_one, one_mul, mul_pow, NNReal.sq_sqrt] at hG
  have hint := hφ.integral_comp hF.aestronglyMeasurable
  simp only [Function.comp_def] at hG hint
  rw [hint] at hG
  -- Transport the bound along `φ`.
  exact hG.congr_identDistrib ((hφ.identDistrib .id).comp (hF.measurable.sub_const _))

/-- **Concentration of the free energy of Gaussian energies.** If the coordinates of a Gaussian
vector `X` have variance at most `a`, then `log (∑ i, w i exp (X i))`, with weights `w i ≥ 0`,
deviates from its mean by at least `t ≥ 0` with probability at most `2 exp (-t² / (2 a))`. -/
theorem measureReal_le_abs_log_sum_exp_sub_integral_le (m : EuclideanSpace ℝ ι)
    (hS : ∀ i, S i i ≤ a) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {t : ℝ} (ht : 0 ≤ t) :
    (multivariateGaussian m S).real {x | t ≤ |Real.log (∑ i, w i * Real.exp (x i)) -
        ∫ y, Real.log (∑ i, w i * Real.exp (y i)) ∂multivariateGaussian m S|} ≤
      2 * Real.exp (-t ^ 2 / (2 * a)) := by
  simpa only [one_pow, one_mul] using (hasSubgaussianMGF_sub_integral_multivariateGaussian
    (Finset.univ.lipschitzWith_log_sum_mul_exp fun i _ ↦ hw i) m hS).measureReal_abs_ge_le ht

/-- If the coordinates of a Gaussian vector `X` have variance at most `a`, then so does
`log (∑ i, w i exp (X i))`, for all weights `w i ≥ 0`. -/
theorem variance_log_sum_mul_exp_multivariateGaussian_le (m : EuclideanSpace ℝ ι)
    (hS : ∀ i, S i i ≤ a) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    Var[fun x ↦ Real.log (∑ i, w i * Real.exp (x i)); multivariateGaussian m S] ≤ a := by
  have hlip := Finset.univ.lipschitzWith_log_sum_mul_exp fun i _ ↦ hw i
  have h := hasSubgaussianMGF_sub_integral_multivariateGaussian hlip m hS
  have hc : Continuous fun x : EuclideanSpace ℝ ι ↦ Real.log (∑ i, w i * Real.exp (x i)) :=
    hlip.continuous.comp (g := fun x : ι → ℝ ↦ Real.log (∑ i, w i * Real.exp (x i)))
      (f := fun x : EuclideanSpace ℝ ι ↦ fun i ↦ x i) (by fun_prop)
  rw [variance_eq_integral hc.measurable.aemeasurable]
  simpa only [one_pow, one_mul] using h.integral_sq_le

end TauCeti.Probability
