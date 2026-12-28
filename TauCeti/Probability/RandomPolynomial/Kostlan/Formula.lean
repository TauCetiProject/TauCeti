/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.RandomPolynomial.EdelmanKostlan
import TauCeti.Probability.RandomPolynomial.Kostlan.Intensity

/-!
# The mean number of real zeros of a Kostlan polynomial

Let `a₀, …, aₙ` be independent centred normal variables with variances `Var (a i) = n.choose i`.
This file proves that the mean number of zeros of the random polynomial `∑ i, a i * t ^ i` in a
Borel set `B` is `∫_B √n / (π (1 + t²)) dt`, that is, `√n` times the standard Cauchy measure of `B`.
In particular the mean number of real zeros is exactly `√n`.

Zeros are counted without multiplicity. The coefficient vector is a random vector whose law is the
centred multivariate Gaussian with covariance `diagonal fun i ↦ n.choose i`. By
`TauCeti.Probability.hasLaw_multivariateGaussian_diagonal_iff` this means that the coordinates are
independent centred normal variables with the stated variances.

## Main results

* `ProbabilityTheory.HasLaw.lintegral_encard_zeros_diagonal_choose_pow_eq_setLIntegral`: the mean
  number of zeros in a Borel set `B` is `∫_B √n / (π (1 + t²)) dt`.
* `ProbabilityTheory.HasLaw.lintegral_encard_zeros_diagonal_choose_pow_eq_cauchyMeasure`: it is `√n`
  times the standard Cauchy measure of `B`.
* `ProbabilityTheory.HasLaw.lintegral_encard_zeros_diagonal_choose_pow`: the mean number of real
  zeros is `√n`.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*, Bull. Amer. Math.
  Soc. (N.S.) 32 (1995), 1–37, §3.1.2.
-/

public section

open Matrix MeasureTheory Set TauCeti

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
  {a : Ω → EuclideanSpace ℝ (Fin (n + 1))}

/-- **The zeros of a Kostlan polynomial.** If the coefficients `a 0, …, a n` are independent centred
normal variables with variances `n.choose i`, then the mean number of zeros of `∑ i, a i * t ^ i` in
a Borel set `B` is the integral over `B` of `√n / (π (1 + t²))`. -/
theorem HasLaw.lintegral_encard_zeros_diagonal_choose_pow_eq_setLIntegral
    (ha : HasLaw a (multivariateGaussian 0 (diagonal fun i ↦ (n.choose i : ℝ))) P) {B : Set ℝ}
    (hB : MeasurableSet B) :
    ∫⁻ ω, {t ∈ B | ∑ i, a ω i * t ^ (i : ℕ) = 0}.encard ∂P =
      ∫⁻ t in B, ENNReal.ofReal (√n / (Real.pi * (1 + t ^ 2))) := by
  rw [lintegral_encard_zeros_eq (.diagonal fun i ↦ Nat.cast_nonneg _) ha
    (φ := fun i t ↦ t ^ (i : ℕ)) isOpen_univ (fun i ↦ (differentiable_pow _).differentiableOn) hB
    (subset_univ B) fun t _ ↦ ?_]
  · simp only [zeroIntensity_diagonal_choose_pow]
  · rw [pow_dotProduct_diagonal_choose_mulVec_pow]
    positivity

/-- If the coefficients `a 0, …, a n` are independent centred normal variables with variances
`n.choose i`, then the mean number of zeros of `∑ i, a i * t ^ i` in a Borel set `B` is `√n` times
the standard Cauchy measure of `B`. -/
theorem HasLaw.lintegral_encard_zeros_diagonal_choose_pow_eq_cauchyMeasure
    (ha : HasLaw a (multivariateGaussian 0 (diagonal fun i ↦ (n.choose i : ℝ))) P) {B : Set ℝ}
    (hB : MeasurableSet B) :
    ∫⁻ ω, {t ∈ B | ∑ i, a ω i * t ^ (i : ℕ) = 0}.encard ∂P =
      ENNReal.ofReal √n * cauchyMeasure 0 1 B := by
  rw [ha.lintegral_encard_zeros_diagonal_choose_pow_eq_setLIntegral hB,
    ← setLIntegral_zeroIntensity_diagonal_choose_pow]
  simp only [zeroIntensity_diagonal_choose_pow]

/-- **The mean number of real zeros of a Kostlan polynomial.** If the coefficients `a 0, …, a n` are
independent centred normal variables with variances `n.choose i`, then `∑ i, a i * t ^ i` has on
average exactly `√n` real zeros. -/
theorem HasLaw.lintegral_encard_zeros_diagonal_choose_pow
    (ha : HasLaw a (multivariateGaussian 0 (diagonal fun i ↦ (n.choose i : ℝ))) P) :
    ∫⁻ ω, {t : ℝ | ∑ i, a ω i * t ^ (i : ℕ) = 0}.encard ∂P = ENNReal.ofReal √n := by
  simpa using ha.lintegral_encard_zeros_diagonal_choose_pow_eq_cauchyMeasure .univ

end ProbabilityTheory
