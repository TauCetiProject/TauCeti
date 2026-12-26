/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Convolution of multivariate Gaussian laws

Independent Gaussian vectors add their means and covariance matrices. The convolution identity
allows singular covariances and empty coordinate types. In particular, exponentiating this sum
identifies componentwise products of independent multivariate log-normal vectors.

The proof uses Mathlib's `charFun_multivariateGaussian` and characteristic-function uniqueness,
following the scalar `ProbabilityTheory.gaussianReal_conv_gaussianReal`.

As a consequence, the expected maximum of the coordinates of a Gaussian vector is subadditive in
the mean and the covariance matrix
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

open scoped Matrix in
/-- Integrating against the centred Gaussian with covariance `A Aᵀ + B Bᵀ` amounts to
averaging over the sum of the images of two independent standard Gaussian vectors. -/
theorem _root_.Matrix.integral_multivariateGaussian_mul_transpose_add_mul_transpose
    {m n E : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Matrix ι m ℝ) (B : Matrix ι n ℝ)
    {f : EuclideanSpace ℝ ι → E} (hf : Integrable f (multivariateGaussian 0 (A * Aᵀ + B * Bᵀ))) :
    ∫ z, f z ∂multivariateGaussian 0 (A * Aᵀ + B * Bᵀ) =
      ∫ x, ∫ y, f (A.toEuclideanLin x + B.toEuclideanLin y)
        ∂stdGaussian (EuclideanSpace ℝ n) ∂stdGaussian (EuclideanSpace ℝ m) := by
  have hA : (A * Aᵀ).PosSemidef := by simpa using Matrix.posSemidef_self_mul_conjTranspose A
  have hB : (B * Bᵀ).PosSemidef := by simpa using Matrix.posSemidef_self_mul_conjTranspose B
  have hconv := multivariateGaussian_conv_multivariateGaussian 0 0 hA hB
  rw [add_zero, ← A.map_toEuclideanLin_stdGaussian, ← B.map_toEuclideanLin_stdGaussian,
    Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at hconv
  rw [← hconv] at hf ⊢
  rw [integral_map (by fun_prop) hf.aestronglyMeasurable]
  simpa only [Function.comp_apply, Prod.map_apply] using
    integral_prod _ (hf.comp_measurable (by fun_prop))

/-- The expected coordinate maximum of a Gaussian vector is subadditive in the mean and the
covariance: a vector with mean `m₁ + m₂` and covariance `S₁ + S₂` is the sum of independent vectors
with means `m₁`, `m₂` and covariances `S₁`, `S₂`, and the maximum of a sum is at most the sum of the
maxima. -/
theorem integral_sup'_multivariateGaussian_add_le [Nonempty ι] (m₁ m₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    ∫ x, univ.sup' univ_nonempty (fun i ↦ x i) ∂multivariateGaussian (m₁ + m₂) (S₁ + S₂) ≤
      (∫ x, univ.sup' univ_nonempty (fun i ↦ x i) ∂multivariateGaussian m₁ S₁) +
        ∫ x, univ.sup' univ_nonempty (fun i ↦ x i) ∂multivariateGaussian m₂ S₂ := by
  set F : EuclideanSpace ℝ ι → ℝ := fun x ↦ univ.sup' univ_nonempty (fun i ↦ x i)
  have hconv := multivariateGaussian_conv_multivariateGaussian m₁ m₂ hS₁ hS₂
  have hF (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) : Integrable F (multivariateGaussian m S) :=
    IsGaussian.integrable_id.sup'_eval_piLp
  have hint := hF (m₁ + m₂) (S₁ + S₂)
  rw [← hconv, Measure.conv] at hint ⊢
  rw [integral_map (by fun_prop) hint.aestronglyMeasurable]
  have hint₂ := (integrable_map_measure hint.aestronglyMeasurable (by fun_prop)).mp hint
  have hfst := (hF m₁ S₁).comp_fst (multivariateGaussian m₂ S₂)
  have hsnd := (hF m₂ S₂).comp_snd (multivariateGaussian m₁ S₁)
  calc ∫ z, F (z.1 + z.2) ∂(multivariateGaussian m₁ S₁).prod (multivariateGaussian m₂ S₂)
      ≤ ∫ z, (F z.1 + F z.2) ∂(multivariateGaussian m₁ S₁).prod (multivariateGaussian m₂ S₂) :=
        integral_mono hint₂ (hfst.add hsnd) fun z ↦ sup'_le _ _ fun i _ ↦
          add_le_add (le_sup' (fun i ↦ z.1 i) (mem_univ i)) (le_sup' (fun i ↦ z.2 i) (mem_univ i))
    _ = _ := by
      have h₁ := integral_fun_fst (μ := multivariateGaussian m₁ S₁)
        (ν := multivariateGaussian m₂ S₂) F
      have h₂ := integral_fun_snd (μ := multivariateGaussian m₁ S₁)
        (ν := multivariateGaussian m₂ S₂) F
      simp only [probReal_univ, one_smul] at h₁ h₂
      rw [integral_add hfst hsnd]
      exact congrArg₂ (· + ·) h₁ h₂

end TauCeti.Probability
