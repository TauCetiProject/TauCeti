/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.RandomPolynomial.Kac.Asymptotics
import TauCeti.Probability.RandomPolynomial.EdelmanKostlan

/-!
# Kac's formula for the mean number of real zeros of a random polynomial

Let `a₀, …, aₙ` be independent standard normal variables. This file proves Kac's formula: the mean
number of zeros of the random polynomial `∑ i, a i * t ^ i` in a Borel set `B` is `∫_B ρₙ`, where

`ρₙ(t) = π⁻¹ (1/(1 − t²)² − (n + 1)² t^{2n}/(1 − t^{2n+2})²)^{1/2}`

is `TauCeti.kacIntensity n`. Consequently the mean number of real zeros is `4 ∫₀¹ ρₙ`, one quarter
of it in each of the intervals `(−∞, −1)`, `(−1, 0)`, `(0, 1)` and `(1, ∞)`, and it equals
`(2/π) log n + C₁ + o(1)`, where `C₁ = 0.6257…` is `TauCeti.kacConstant`.

Zeros are counted without multiplicity. The coefficient vector is a random vector with law
`ProbabilityTheory.stdGaussian`, whose coordinates are independent standard normal variables.

## Main results

* `ProbabilityTheory.HasLaw.lintegral_encard_zeros_pow_eq_setLIntegral`: **Kac's formula** on a
  Borel set.
* `ProbabilityTheory.HasLaw.lintegral_encard_zeros_pow_eq`: the mean number of real zeros is
  `4 ∫₀¹ ρₙ`.
* `ProbabilityTheory.HasLaw.lintegral_encard_zeros_pow_quarter`: each of `(−∞, −1)`, `(−1, 0)`,
  `(0, 1)` and `(1, ∞)` carries the mean number `∫₀¹ ρₙ` of zeros.
* `ProbabilityTheory.HasLaw.lintegral_encard_zeros_pow_one`: a random line has on average one real
  zero.
* `TauCeti.tendsto_lintegral_encard_zeros_pow_sub_log`: the mean number of real zeros minus
  `(2/π) log n` tends to `C₁`.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*, Bull. Amer. Math.
  Soc. (N.S.) 32 (1995), 1–37, Theorems 2.1 and 2.2 and §2.4.
* M. Kac, *On the average number of real roots of a random algebraic equation*, Bull. Amer. Math.
  Soc. 49 (1943), 314–320.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace TauCeti

section Formula

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
  {a : Ω → EuclideanSpace ℝ (Fin (n + 1))}

/-- **Kac's formula.** If the coefficients `a 0, …, a n` are independent standard normal variables,
then the mean number of zeros of `∑ i, a i * t ^ i` in a Borel set `B` is the integral over `B` of
Kac's intensity `ρₙ`. -/
theorem _root_.ProbabilityTheory.HasLaw.lintegral_encard_zeros_pow_eq_setLIntegral
    (ha : HasLaw a (stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))) P) {B : Set ℝ}
    (hB : MeasurableSet B) :
    ∫⁻ ω, {t ∈ B | ∑ i, a ω i * t ^ (i : ℕ) = 0}.encard ∂P =
      ∫⁻ t in B, ENNReal.ofReal (kacIntensity n t) := by
  rw [← multivariateGaussian_zero_one] at ha
  rw [lintegral_encard_zeros_eq PosSemidef.one ha (φ := fun i t ↦ t ^ (i : ℕ)) isOpen_univ
    (fun i ↦ (differentiable_pow _).differentiableOn) hB (subset_univ B) fun t _ ↦ ?_]
  · exact lintegral_congr_ae <| ae_restrict_of_ae <|
      (zeroIntensity_one_pow_ae_eq n).fun_comp ENNReal.ofReal
  · -- The value vector `(1, t, …, tⁿ)` is not zero, since its first entry is `1`.
    have hv : (fun i : Fin (n + 1) ↦ t ^ (i : ℕ)) ≠ 0 := fun h ↦ by simpa using congrFun h 0
    simpa using PosDef.one.dotProduct_mulVec_pos hv

/-- **The mean number of real zeros of a random polynomial** of degree `n` with independent standard
normal coefficients is `4 ∫₀¹ ρₙ`, where `ρₙ` is Kac's intensity. -/
theorem _root_.ProbabilityTheory.HasLaw.lintegral_encard_zeros_pow_eq
    (ha : HasLaw a (stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))) P) :
    ∫⁻ ω, {t : ℝ | ∑ i, a ω i * t ^ (i : ℕ) = 0}.encard ∂P =
      ENNReal.ofReal (4 * ∫ t in (0 : ℝ)..1, kacIntensity n t) := by
  simpa [lintegral_kacIntensity] using ha.lintegral_encard_zeros_pow_eq_setLIntegral .univ

/-- Each of the intervals `(−∞, −1)`, `(−1, 0)`, `(0, 1)` and `(1, ∞)` contains on average `∫₀¹ ρₙ`
zeros, a quarter of all real zeros, of a random polynomial of degree `n` with independent standard
normal coefficients. -/
theorem _root_.ProbabilityTheory.HasLaw.lintegral_encard_zeros_pow_quarter
    (ha : HasLaw a (stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))) P) {B : Set ℝ}
    (hB : B ∈ ({Iio (-1), Ioo (-1) 0, Ioo 0 1, Ioi 1} : Set (Set ℝ))) :
    ∫⁻ ω, {t ∈ B | ∑ i, a ω i * t ^ (i : ℕ) = 0}.encard ∂P =
      ENNReal.ofReal (∫ t in (0 : ℝ)..1, kacIntensity n t) := by
  rcases hB with rfl | rfl | rfl | rfl
  · rw [ha.lintegral_encard_zeros_pow_eq_setLIntegral measurableSet_Iio,
      lintegral_kacIntensity_Iio_neg_one]
  · rw [ha.lintegral_encard_zeros_pow_eq_setLIntegral measurableSet_Ioo,
      lintegral_kacIntensity_Ioo_neg_one_zero]
  · rw [ha.lintegral_encard_zeros_pow_eq_setLIntegral measurableSet_Ioo,
      lintegral_kacIntensity_Ioo_zero_one]
  · rw [ha.lintegral_encard_zeros_pow_eq_setLIntegral measurableSet_Ioi,
      lintegral_kacIntensity_Ioi_one]

/-- A random line `a 0 + a 1 * t` with independent standard normal coefficients has on average
exactly one real zero. -/
theorem _root_.ProbabilityTheory.HasLaw.lintegral_encard_zeros_pow_one
    {a : Ω → EuclideanSpace ℝ (Fin 2)} (ha : HasLaw a (stdGaussian (EuclideanSpace ℝ (Fin 2))) P) :
    ∫⁻ ω, {t : ℝ | a ω 0 + a ω 1 * t = 0}.encard ∂P = 1 := by
  simpa [Fin.sum_univ_two] using ha.lintegral_encard_zeros_pow_eq

end Formula

/-- **The logarithmic asymptotics of the mean number of real zeros.** For every `n` let
`a n` be a vector of `n + 1` independent standard normal coefficients. The mean number of real zeros
of `∑ i, a n i * t ^ i` minus `(2/π) log n` tends to the constant `C₁ = 0.6257…`. -/
theorem tendsto_lintegral_encard_zeros_pow_sub_log {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {a : ∀ n, Ω n → EuclideanSpace ℝ (Fin (n + 1))}
    (ha : ∀ n, HasLaw (a n) (stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))) (P n)) :
    Tendsto (fun n : ℕ ↦
      (∫⁻ ω, {t : ℝ | ∑ i, a n ω i * t ^ (i : ℕ) = 0}.encard ∂P n).toReal -
        2 / Real.pi * Real.log n) atTop (𝓝 kacConstant) := by
  refine tendsto_four_mul_integral_kacIntensity_sub_log.congr fun n ↦ ?_
  rw [(ha n).lintegral_encard_zeros_pow_eq, ENNReal.toReal_ofReal]
  exact mul_nonneg zero_le_four
    (intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ kacIntensity_nonneg n t)

end TauCeti
