/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Probability.Distributions.Gaussian.Series

/-!
# Covariance kernels of two Gaussian random power series

Let `a k` be independent centred Gaussian variables, and let `F t = ∑' k, a k * t ^ k` and
`F' t = ∑' k, a k * (k t ^ (k - 1))` be the random power series and its termwise derivative,
which is almost surely the derivative of `F` inside the disc of convergence
(`TauCeti.Probability.randomPowerSeries_isGaussianProcess` and
`TauCeti.hasDerivAt_tsum_mul_pow_of_summable`). The pair `(F, F')` is a Gaussian process
(`TauCeti.Probability.randomPowerSeries_deriv_isGaussianProcess`). This file computes its
covariance kernel in closed form for two choices of variances, and the zero intensity
`π⁻¹ (q(v, v) q(w, w) - q(v, w)²)^{1/2} / q(v, v)` of Edelman and Kostlan that it determines,
where `q(v, v)`, `q(v, w)` and `q(w, w)` are the covariances of `F t` and `F' t`.

* Standard normal coefficients, on `(-1, 1)`: the kernel of `F` is `K(s, t) = 1 / (1 - s t)`, that
  of `(F s, F' t)` is `s / (1 - s t)²` and that of `F'` is `(1 + s t) / (1 - s t)³`. The Gram
  expression at `s = t` is `1 / (1 - t²)⁴`, and the zero intensity is `1 / (π (1 - t²))`.
* Coefficients of variance `1 / k!`, on `ℝ`: the kernel of `F` is `K(s, t) = exp (s t)`, that of
  `(F s, F' t)` is `s exp (s t)` and that of `F'` is `(1 + s t) exp (s t)`. The Gram expression at
  `s = t` is `exp (2 t²)`, and the zero intensity is the constant `1 / π`.

In both cases the Gram expression is positive, so the value and the derivative of the series have
a nondegenerate joint law at every point of the domain. These are the covariance computations
behind the mean numbers of real zeros of the two series.

## Main results

* `TauCeti.Probability.randomPowerSeries_covariance_of_standardNormal`,
  `TauCeti.Probability.randomPowerSeries_covariance_deriv_of_standardNormal`,
  `TauCeti.Probability.randomPowerSeries_covariance_deriv_deriv_of_standardNormal`,
  `TauCeti.Probability.randomPowerSeries_gram_of_standardNormal` and
  `TauCeti.Probability.randomPowerSeries_zeroIntensity_of_standardNormal`;
* `TauCeti.Probability.randomPowerSeries_covariance_of_invFactorial`,
  `TauCeti.Probability.randomPowerSeries_covariance_deriv_of_invFactorial`,
  `TauCeti.Probability.randomPowerSeries_covariance_deriv_deriv_of_invFactorial`,
  `TauCeti.Probability.randomPowerSeries_gram_of_invFactorial` and
  `TauCeti.Probability.randomPowerSeries_zeroIntensity_of_invFactorial`.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*, Bull. Amer. Math.
  Soc. (N.S.) 32 (1995), 1–37, §§3.2.1 and 3.2.3.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {a : ℕ → Ω → ℝ}

section StandardNormal

/-- For standard normal coefficients, the moment condition of
`TauCeti.Probability.randomPowerSeries_isGaussianProcess` holds with radius `1`. -/
private theorem summable_pow_two_mul_of_lt_one :
    ∀ r : ℝ≥0, (r : ℝ≥0∞) < 1 → Summable fun k ↦ ((1 : ℝ≥0) : ℝ) * (r : ℝ) ^ (2 * k) := by
  intro r hr
  simp only [NNReal.coe_one, one_mul, pow_mul]
  exact summable_geometric_of_lt_one (by positivity)
    (pow_lt_one₀ r.coe_nonneg (by exact_mod_cast hr) two_ne_zero)

private theorem norm_mul_lt_one {s t : ℝ} (hs : |s| < 1) (ht : |t| < 1) : ‖s * t‖ < 1 := by
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg t) hs.le).trans_lt ht

variable (ha : ∀ k, HasLaw (a k) (gaussianReal 0 1) P) (hind : iIndepFun a P)
include ha hind

/-- **The covariance kernel of a power series with standard normal coefficients.** For
`|s|, |t| < 1`, the covariance of `∑' k, a k * s ^ k` and `∑' k, a k * t ^ k` is
`1 / (1 - s t)`. -/
theorem randomPowerSeries_covariance_of_standardNormal {s t : ℝ} (hs : |s| < 1) (ht : |t| < 1) :
    cov[fun ω ↦ ∑' k, a k ω * s ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P] = (1 - s * t)⁻¹ := by
  rw [(randomPowerSeries_isGaussianProcess (c := fun _ ↦ 1) ha hind
    summable_pow_two_mul_of_lt_one).2.2 s t (ENNReal.ofReal_lt_one.2 hs)
    (ENNReal.ofReal_lt_one.2 ht)]
  simpa using tsum_geometric_of_norm_lt_one (norm_mul_lt_one hs ht)

/-- **The cross-covariance kernel of a power series with standard normal coefficients and its
derivative.** For `|s|, |t| < 1`, the covariance of `∑' k, a k * s ^ k` and
`∑' k, a k * (k t ^ (k - 1))` is `s / (1 - s t)²`. -/
theorem randomPowerSeries_covariance_deriv_of_standardNormal {s t : ℝ} (hs : |s| < 1)
    (ht : |t| < 1) :
    cov[fun ω ↦ ∑' k, a k ω * s ^ k, fun ω ↦ ∑' k, a k ω * (k * t ^ (k - 1)); P] =
      s / (1 - s * t) ^ 2 := by
  rw [randomPowerSeries_covariance_deriv (c := fun _ ↦ 1) ha hind summable_pow_two_mul_of_lt_one
    (ENNReal.ofReal_lt_one.2 hs) (ENNReal.ofReal_lt_one.2 ht)]
  -- the term of index `0` vanishes, and the term of index `n + 1` is `s (n + 1) (s t)ⁿ`
  refine ((hasSum_nat_add_iff' 1).1 ?_).tsum_eq
  convert ((hasSum_choose_mul_geometric_of_norm_lt_one 1 (norm_mul_lt_one hs ht)).mul_left s)
    using 1
  · ext n
    simp only [NNReal.coe_one, one_mul, Nat.choose_one_right, add_tsub_cancel_right]
    push_cast
    ring
  · simp
    ring

/-- **The covariance kernel of the derivative of a power series with standard normal
coefficients.** For `|s|, |t| < 1`, the covariance of `∑' k, a k * (k s ^ (k - 1))` and
`∑' k, a k * (k t ^ (k - 1))` is `(1 + s t) / (1 - s t)³`. -/
theorem randomPowerSeries_covariance_deriv_deriv_of_standardNormal {s t : ℝ} (hs : |s| < 1)
    (ht : |t| < 1) :
    cov[fun ω ↦ ∑' k, a k ω * (k * s ^ (k - 1)), fun ω ↦ ∑' k, a k ω * (k * t ^ (k - 1)); P] =
      (1 + s * t) / (1 - s * t) ^ 3 := by
  rw [randomPowerSeries_covariance_deriv_deriv (c := fun _ ↦ 1) ha hind
    summable_pow_two_mul_of_lt_one (ENNReal.ofReal_lt_one.2 hs) (ENNReal.ofReal_lt_one.2 ht)]
  have hx := norm_mul_lt_one hs ht
  have hne : 1 - s * t ≠ 0 := by
    have := (Real.norm_eq_abs _ ▸ hx : |s * t| < 1)
    linarith [le_abs_self (s * t)]
  refine ((hasSum_nat_add_iff' 1).1 ?_).tsum_eq
  -- `(n + 1)² = n² + 2 n + 1` splits the series into three known ones
  convert ((hasSum_sq_mul_geometric_of_norm_lt_one hx).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one hx).mul_left 2)).add
    (hasSum_geometric_of_norm_lt_one hx) using 1
  · ext n
    simp only [NNReal.coe_one, one_mul, add_tsub_cancel_right]
    push_cast
    ring
  · simp
    field_simp
    ring

/-- **The Gram expression of a power series with standard normal coefficients.** For `|t| < 1`,
the covariances `q(v, v)`, `q(v, w)` and `q(w, w)` of `F t = ∑' k, a k * t ^ k` and
`F' t = ∑' k, a k * (k t ^ (k - 1))` satisfy `q(v, v) q(w, w) - q(v, w)² = 1 / (1 - t²)⁴`. -/
theorem randomPowerSeries_gram_of_standardNormal {t : ℝ} (ht : |t| < 1) :
    cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P] *
        cov[fun ω ↦ ∑' k, a k ω * (k * t ^ (k - 1)),
          fun ω ↦ ∑' k, a k ω * (k * t ^ (k - 1)); P] -
      cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * (k * t ^ (k - 1)); P] ^ 2 =
      ((1 - t ^ 2) ^ 4)⁻¹ := by
  rw [randomPowerSeries_covariance_of_standardNormal ha hind ht ht,
    randomPowerSeries_covariance_deriv_of_standardNormal ha hind ht ht,
    randomPowerSeries_covariance_deriv_deriv_of_standardNormal ha hind ht ht]
  have hne : 1 - t * t ≠ 0 := by nlinarith [abs_mul_abs_self t, abs_nonneg t]
  have hne' : 1 - t ^ 2 ≠ 0 := by rwa [sq]
  field_simp
  ring

/-- **The zero intensity of a power series with standard normal coefficients.** For `|t| < 1`,
the Edelman–Kostlan intensity `(q(v, v) q(w, w) - q(v, w)²)^{1/2} / (π q(v, v))` of
`F t = ∑' k, a k * t ^ k`, with `q` the covariances of `F t` and its termwise derivative, is
`1 / (π (1 - t²))`. -/
theorem randomPowerSeries_zeroIntensity_of_standardNormal {t : ℝ} (ht : |t| < 1) :
    √(cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P] *
        cov[fun ω ↦ ∑' k, a k ω * (k * t ^ (k - 1)),
          fun ω ↦ ∑' k, a k ω * (k * t ^ (k - 1)); P] -
      cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * (k * t ^ (k - 1)); P] ^ 2) /
      (Real.pi * cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P]) =
      (Real.pi * (1 - t ^ 2))⁻¹ := by
  rw [randomPowerSeries_gram_of_standardNormal ha hind ht,
    randomPowerSeries_covariance_of_standardNormal ha hind ht ht]
  have hpos : 0 < 1 - t ^ 2 := by nlinarith [abs_mul_abs_self t, abs_nonneg t, sq t]
  rw [show (1 - t ^ 2) ^ 4 = ((1 - t ^ 2) ^ 2) ^ 2 by ring, Real.sqrt_inv,
    Real.sqrt_sq (by positivity), ← sq]
  field_simp

end StandardNormal

section InvFactorial

/-- The exponential series `∑ xⁿ / n! = exp x`. -/
private theorem hasSum_pow_div_factorial (x : ℝ) :
    HasSum (fun n ↦ x ^ n / n !) (Real.exp x) :=
  Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp x

/-- For coefficients of variance `1 / k!`, the moment condition of
`TauCeti.Probability.randomPowerSeries_isGaussianProcess` holds with radius `∞`. -/
private theorem summable_inv_factorial_mul_pow_two_mul :
    ∀ r : ℝ≥0, (r : ℝ≥0∞) < ∞ →
      Summable fun k ↦ (((k ! : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (r : ℝ) ^ (2 * k) := by
  intro r _
  refine (hasSum_pow_div_factorial ((r : ℝ) ^ 2)).summable.congr fun k ↦ ?_
  push_cast
  rw [pow_mul, div_eq_inv_mul]

variable (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (k ! : ℝ≥0)⁻¹) P) (hind : iIndepFun a P)
include ha hind

/-- **The covariance kernel of a power series with coefficients of variance `1 / k!`.** For all
real `s` and `t`, the covariance of `∑' k, a k * s ^ k` and `∑' k, a k * t ^ k` is
`exp (s t)`. -/
theorem randomPowerSeries_covariance_of_invFactorial (s t : ℝ) :
    cov[fun ω ↦ ∑' k, a k ω * s ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P] = Real.exp (s * t) := by
  rw [(randomPowerSeries_isGaussianProcess (c := fun k ↦ (k ! : ℝ≥0)⁻¹) ha hind
    summable_inv_factorial_mul_pow_two_mul).2.2 s t ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top]
  refine ((hasSum_pow_div_factorial (s * t)).congr_fun fun k ↦ ?_).tsum_eq
  push_cast
  rw [div_eq_inv_mul]

/-- **The cross-covariance kernel of a power series with coefficients of variance `1 / k!` and
its derivative.** For all real `s` and `t`, the covariance of `∑' k, a k * s ^ k` and
`∑' k, a k * (k t ^ (k - 1))` is `s exp (s t)`. -/
theorem randomPowerSeries_covariance_deriv_of_invFactorial (s t : ℝ) :
    cov[fun ω ↦ ∑' k, a k ω * s ^ k, fun ω ↦ ∑' k, a k ω * (k * t ^ (k - 1)); P] =
      s * Real.exp (s * t) := by
  rw [randomPowerSeries_covariance_deriv (c := fun k ↦ (k ! : ℝ≥0)⁻¹) ha hind
    summable_inv_factorial_mul_pow_two_mul ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top]
  refine ((hasSum_nat_add_iff' 1).1 ?_).tsum_eq
  convert (hasSum_pow_div_factorial (s * t)).mul_left s using 1
  · ext n
    simp only [add_tsub_cancel_right, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · simp

/-- **The covariance kernel of the derivative of a power series with coefficients of variance
`1 / k!`.** For all real `s` and `t`, the covariance of `∑' k, a k * (k s ^ (k - 1))` and
`∑' k, a k * (k t ^ (k - 1))` is `(1 + s t) exp (s t)`. -/
theorem randomPowerSeries_covariance_deriv_deriv_of_invFactorial (s t : ℝ) :
    cov[fun ω ↦ ∑' k, a k ω * (k * s ^ (k - 1)), fun ω ↦ ∑' k, a k ω * (k * t ^ (k - 1)); P] =
      (1 + s * t) * Real.exp (s * t) := by
  rw [randomPowerSeries_covariance_deriv_deriv (c := fun k ↦ (k ! : ℝ≥0)⁻¹) ha hind
    summable_inv_factorial_mul_pow_two_mul ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top]
  set x := s * t
  -- the series `∑ n xⁿ / n!` is `x exp x`
  have h1 : HasSum (fun n : ℕ ↦ n * (x ^ n / n !)) (x * Real.exp x) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    convert (hasSum_pow_div_factorial x).mul_left x using 1
    · ext n
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    · simp
  refine ((hasSum_nat_add_iff' 1).1 ?_).tsum_eq
  -- `(n + 1)² / (n + 1)! = n / n! + 1 / n!`
  convert h1.add (hasSum_pow_div_factorial x) using 1
  · ext n
    simp only [add_tsub_cancel_right, Nat.factorial_succ, x]
    push_cast
    field_simp
    ring
  · simp
    ring

/-- **The Gram expression of a power series with coefficients of variance `1 / k!`.** For every
real `t`, the covariances `q(v, v)`, `q(v, w)` and `q(w, w)` of `F t = ∑' k, a k * t ^ k` and
`F' t = ∑' k, a k * (k t ^ (k - 1))` satisfy `q(v, v) q(w, w) - q(v, w)² = exp (2 t²)`. -/
theorem randomPowerSeries_gram_of_invFactorial (t : ℝ) :
    cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P] *
        cov[fun ω ↦ ∑' k, a k ω * (k * t ^ (k - 1)),
          fun ω ↦ ∑' k, a k ω * (k * t ^ (k - 1)); P] -
      cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * (k * t ^ (k - 1)); P] ^ 2 =
      Real.exp (2 * t ^ 2) := by
  rw [randomPowerSeries_covariance_of_invFactorial ha hind,
    randomPowerSeries_covariance_deriv_of_invFactorial ha hind,
    randomPowerSeries_covariance_deriv_deriv_of_invFactorial ha hind,
    show 2 * t ^ 2 = t * t + t * t by ring, Real.exp_add]
  ring

/-- **The zero intensity of a power series with coefficients of variance `1 / k!`.** For every
real `t`, the Edelman–Kostlan intensity `(q(v, v) q(w, w) - q(v, w)²)^{1/2} / (π q(v, v))` of
`F t = ∑' k, a k * t ^ k`, with `q` the covariances of `F t` and its termwise derivative, is the
constant `1 / π`. -/
theorem randomPowerSeries_zeroIntensity_of_invFactorial (t : ℝ) :
    √(cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P] *
        cov[fun ω ↦ ∑' k, a k ω * (k * t ^ (k - 1)),
          fun ω ↦ ∑' k, a k ω * (k * t ^ (k - 1)); P] -
      cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * (k * t ^ (k - 1)); P] ^ 2) /
      (Real.pi * cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P]) =
      Real.pi⁻¹ := by
  rw [randomPowerSeries_gram_of_invFactorial ha hind,
    randomPowerSeries_covariance_of_invFactorial ha hind,
    show Real.exp (2 * t ^ 2) = Real.exp (t * t) ^ 2 by
      rw [pow_two (Real.exp _), ← Real.exp_add]; ring_nf,
    Real.sqrt_sq (Real.exp_pos _).le]
  field_simp

end InvFactorial

end TauCeti.Probability
