/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Integrable

/-!
# Convolution of multivariate Gaussian laws

Independent Gaussian vectors add their means and covariance matrices. The convolution identity
allows singular covariances and empty coordinate types. In particular, exponentiating this sum
identifies componentwise products of independent multivariate log-normal vectors.

The proof uses Mathlib's `charFun_multivariateGaussian` and characteristic-function uniqueness,
following the scalar `ProbabilityTheory.gaussianReal_conv_gaussianReal`.

As a consequence, the expected maximum of the coordinates of a centred Gaussian vector is
subadditive in the covariance matrix
(`TauCeti.Probability.integral_sup'_multivariateGaussian_add_le`).
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Convolution adds the means and positive-semidefinite covariance matrices of Gaussian laws.
No nonsingularity or nonemptiness assumption is needed. -/
@[simp]
theorem multivariateGaussian_conv_multivariateGaussian (m₁ m₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    (multivariateGaussian m₁ S₁) ∗ (multivariateGaussian m₂ S₂) =
      multivariateGaussian (m₁ + m₂) (S₁ + S₂) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_conv, charFun_multivariateGaussian hS₁, charFun_multivariateGaussian hS₂,
    charFun_multivariateGaussian (hS₁.add hS₂), ← Complex.exp_add]
  congr 1
  simp only [inner_add_right, Matrix.add_mulVec, dotProduct_add, Complex.ofReal_add]
  ring

/-- The expected coordinate maximum of a centred Gaussian vector is subadditive in the covariance:
a vector with covariance `S₁ + S₂` is the sum of independent vectors with covariances `S₁` and
`S₂`, and the maximum of a sum is at most the sum of the maxima. -/
theorem integral_sup'_multivariateGaussian_add_le [Nonempty ι]
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    ∫ x, univ.sup' univ_nonempty (fun i ↦ x i) ∂multivariateGaussian 0 (S₁ + S₂) ≤
      (∫ x, univ.sup' univ_nonempty (fun i ↦ x i) ∂multivariateGaussian 0 S₁) +
        ∫ x, univ.sup' univ_nonempty (fun i ↦ x i) ∂multivariateGaussian 0 S₂ := by
  set F : EuclideanSpace ℝ ι → ℝ := fun x ↦ univ.sup' univ_nonempty (fun i ↦ x i)
  have hconv := multivariateGaussian_conv_multivariateGaussian (0 : EuclideanSpace ℝ ι) 0 hS₁ hS₂
  rw [add_zero] at hconv
  have hint : Integrable F (multivariateGaussian 0 (S₁ + S₂)) := IsGaussian.integrable_sup'_apply
  rw [← hconv, Measure.conv] at hint ⊢
  rw [integral_map (by fun_prop) hint.aestronglyMeasurable]
  have hint₂ := (integrable_map_measure hint.aestronglyMeasurable (by fun_prop)).mp hint
  have hfst := (IsGaussian.integrable_sup'_apply (μ := multivariateGaussian 0 S₁)).comp_fst
    (multivariateGaussian 0 S₂)
  have hsnd := (IsGaussian.integrable_sup'_apply (μ := multivariateGaussian 0 S₂)).comp_snd
    (multivariateGaussian 0 S₁)
  calc ∫ z, F (z.1 + z.2) ∂(multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S₂)
      ≤ ∫ z, (F z.1 + F z.2) ∂(multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S₂) :=
        integral_mono hint₂ (hfst.add hsnd) fun z ↦ sup'_le _ _ fun i _ ↦
          add_le_add (le_sup' (fun i ↦ z.1 i) (mem_univ i)) (le_sup' (fun i ↦ z.2 i) (mem_univ i))
    _ = _ := by
      have h₁ := integral_fun_fst (μ := multivariateGaussian 0 S₁)
        (ν := multivariateGaussian 0 S₂) F
      have h₂ := integral_fun_snd (μ := multivariateGaussian 0 S₁)
        (ν := multivariateGaussian 0 S₂) F
      simp only [probReal_univ, one_smul] at h₁ h₂
      rw [integral_add hfst hsnd]
      exact congrArg₂ (· + ·) h₁ h₂

end TauCeti.Probability
