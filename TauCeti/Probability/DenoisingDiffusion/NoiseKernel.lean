/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.Prod
public import TauCeti.Probability.Distributions.Gaussian.Conditional.BayesUpdate

import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Variance-preserving Gaussian noising kernels

For a signal level `a`, the noising kernel `noiseKernel a` on `EuclideanSpace ℝ ι` sends `x` to
the law of `√a • x + √(1 - a) • e` with `e` standard Gaussian. These are the one-step transition
kernels of the forward chain of a denoising diffusion model. For `0 ≤ a ≤ 1` they preserve the
standard Gaussian law, and composing them multiplies the signal levels, which gives the closed
form of the `t`-step transition of the forward chain.

## Main results

* `TauCeti.Probability.noiseKernel`: the kernel `x ↦ law of √a • x + √(1 - a) • e`.
* `TauCeti.Probability.noiseKernel_apply`: `noiseKernel a x` is the isotropic Gaussian with mean
  `√a • x` and covariance parameter `(1 - a) • 1`, for every real `a`.
* `TauCeti.Probability.integral_noiseKernel_eq_integral_stdGaussian`: Mehler's form of integrals
  against `noiseKernel a x`, for every real `a`.
* `TauCeti.Probability.noiseKernel_eq_gaussianKernel`: `noiseKernel a` is the Gaussian
  observation kernel `gaussianKernel √a (1 - a)`.
* `TauCeti.Probability.noiseKernel_comp`: `noiseKernel b ∘ₖ noiseKernel a = noiseKernel (a * b)`
  for `a ≤ 1` and `b ∈ [0, 1]`, a case of the composition law `gaussianKernel_comp`.
* `TauCeti.Probability.noiseKernel_one` and `TauCeti.Probability.noiseKernel_zero`: the
  noiseless kernel is the identity and the pure-noise kernel forgets its input.
* `TauCeti.Probability.stdGaussian_bind_noiseKernel`: for `a ∈ [0, 1]` the standard Gaussian law
  is invariant under `noiseKernel a`.

## References

* J. Ho, A. Jain and P. Abbeel, *Denoising diffusion probabilistic models*, NeurIPS 2020,
  equations (2) and (4).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Real

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- The variance-preserving noising kernel with signal level `a`: it sends `x` to the law of
`√a • x + √(1 - a) • e` for `e` a standard Gaussian vector. -/
noncomputable def noiseKernel (a : ℝ) : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  (Kernel.id ×ₖ Kernel.const _ (stdGaussian (EuclideanSpace ℝ ι))).map
    (fun p ↦ √a • p.1 + √(1 - a) • p.2)

/-- Every noising kernel is a Markov kernel, whatever the signal level. -/
instance (a : ℝ) : IsMarkovKernel (noiseKernel (ι := ι) a) :=
  Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- The noising kernel at `x` is the standard Gaussian pushed forward by
`e ↦ √a • x + √(1 - a) • e`. -/
theorem noiseKernel_apply_eq_map (a : ℝ) (x : EuclideanSpace ℝ ι) :
    noiseKernel a x =
      (stdGaussian (EuclideanSpace ℝ ι)).map (fun e ↦ √a • x + √(1 - a) • e) := by
  rw [noiseKernel, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def]

/-- Integrals against the noising kernel in Mehler's form: as Bochner integrals, the integral of
`g` against `noiseKernel a x` equals that of `e ↦ g (√a • x + √(1 - a) • e)` against the standard
Gaussian law, for every `g`. When `F` is complete and `g` is integrable, both sides are the
expectation of `g (√a • x + √(1 - a) • e)` for `e` standard Gaussian. -/
theorem integral_noiseKernel_eq_integral_stdGaussian {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (a : ℝ) (g : EuclideanSpace ℝ ι → F) (x : EuclideanSpace ℝ ι) :
    ∫ y, g y ∂noiseKernel a x =
      ∫ e, g (√a • x + √(1 - a) • e) ∂stdGaussian (EuclideanSpace ℝ ι) := by
  rw [noiseKernel_apply_eq_map]
  by_cases hσ : √(1 - a) = 0
  · -- Without noise, the pushforward is the point mass at `√a • x`.
    simp_rw [hσ, zero_smul, add_zero]
    refine integral_map aemeasurable_const ?_
    rw [Measure.map_const, measure_univ, one_smul]
    exact aestronglyMeasurable_dirac
  · -- With nonzero noise, the affine map `e ↦ √a • x + √(1 - a) • e` is a homeomorphism.
    let φ := (Homeomorph.smulOfNeZero _ hσ).trans (Homeomorph.addLeft (√a • x))
    have hφ : ⇑φ = fun e ↦ √a • x + √(1 - a) • e := funext fun e ↦ by
      rw [Homeomorph.trans_apply, Homeomorph.smulOfNeZero_apply, Homeomorph.coe_addLeft]
    rw [← hφ]
    exact φ.measurableEmbedding.integral_map g

/-- With no noise, the noising kernel is the identity kernel. -/
@[simp]
theorem noiseKernel_one : noiseKernel (ι := ι) 1 = Kernel.id := by
  ext1 x
  simp [noiseKernel_apply_eq_map, Measure.map_const, Kernel.id_apply]

/-- With no signal, the noising kernel forgets its input and returns the standard Gaussian. -/
@[simp]
theorem noiseKernel_zero :
    noiseKernel (ι := ι) 0 = Kernel.const _ (stdGaussian (EuclideanSpace ℝ ι)) := by
  ext1 x
  simp [noiseKernel_apply_eq_map]

section DecidableEq

variable [DecidableEq ι]

/-- The noising kernel at `x` is the isotropic Gaussian with mean `√a • x` and covariance
`(1 - a) • 1`. For `a > 1` both sides are the point mass at `√a • x`. -/
theorem noiseKernel_apply (a : ℝ) (x : EuclideanSpace ℝ ι) :
    noiseKernel a x = multivariateGaussian (√a • x) ((1 - a) • 1) := by
  rw [noiseKernel_apply_eq_map, ← multivariateGaussian_zero_one,
    map_add_smul_multivariateGaussian _ Matrix.PosSemidef.one, smul_zero, add_zero]
  rcases le_or_gt a 1 with ha | ha
  · rw [Real.sq_sqrt (sub_nonneg.2 ha)]
  · rw [Real.sqrt_eq_zero'.2 (sub_nonpos.2 ha.le), zero_pow two_ne_zero, zero_smul,
      multivariateGaussian_zero_right, ← neg_sub a, neg_smul,
      multivariateGaussian_neg_right _ (Matrix.PosSemidef.one.smul (sub_nonneg.2 ha.le))]

/-- The noising kernel with signal level `a` is the Gaussian observation kernel with signal level
`√a` and variance `1 - a`. -/
theorem noiseKernel_eq_gaussianKernel (a : ℝ) :
    noiseKernel (ι := ι) a = gaussianKernel √a (1 - a) := by
  ext1 x
  rw [noiseKernel_apply, gaussianKernel_apply]

end DecidableEq

/-- Every noising law `noiseKernel a x` is Gaussian; for `a ≥ 1` it is a point mass. -/
instance (a : ℝ) (x : EuclideanSpace ℝ ι) : IsGaussian (noiseKernel a x) := by
  classical
  rw [noiseKernel_eq_gaussianKernel]
  infer_instance

/-- Composing two noising kernels multiplies their signal levels: noising with level `a` and
then with level `b` is noising with level `a * b`. The first level need not be nonnegative, since
for `a ≤ 0` both sides forget their input. -/
theorem noiseKernel_comp {a b : ℝ} (ha₁ : a ≤ 1) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) :
    noiseKernel (ι := ι) b ∘ₖ noiseKernel a = noiseKernel (a * b) := by
  classical
  simp only [noiseKernel_eq_gaussianKernel]
  rw [gaussianKernel_comp (sub_nonneg.2 ha₁) (sub_nonneg.2 hb₁), Real.sq_sqrt hb₀,
    Real.sqrt_mul' a hb₀, mul_comm √b]
  congr 1
  ring

/-- Noising with a level in `[0, 1]` preserves the standard Gaussian law: the noising kernels are
variance preserving. -/
theorem stdGaussian_bind_noiseKernel {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    (stdGaussian (EuclideanSpace ℝ ι)).bind (noiseKernel a) = stdGaussian (EuclideanSpace ℝ ι) := by
  have h := noiseKernel_comp (ι := ι) zero_le_one ha₀ ha₁
  rw [zero_mul, noiseKernel_zero] at h
  simpa using congrArg (fun κ ↦ κ 0) h

end TauCeti.Probability
