/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Exp.FallingFactorial
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Series

/-!
# Value–derivative covariances of two Gaussian random power series

Let `F(t) = ∑ k, a k t ^ k` with independent centred Gaussian coefficients `a k`. The value
`F(t)` and the derivative `F'(t)` are jointly Gaussian
(`ProbabilityTheory.IsGaussianProcess.iteratedDeriv_tsum_mul_pow`), and the
Edelman–Kostlan density of the real zeros of `F` at `t` is computed from their covariance matrix:
it is `π⁻¹ (A(t) C(t) − B(t) ²) ^ (1/2) / A(t)`, where `A(t) = Var F(t)`,
`B(t) = cov(F(t), F'(t))` and `C(t) = Var F'(t)`. This file computes the covariances
`cov(F(s), F(t))`, `cov(F(s), F'(t))` and `cov(F'(s), F'(t))` at two points, that is the
covariance kernel and its derivatives, and on the diagonal the Gram expression `A C − B ²`, for the
two classical series (all theorems are in the namespace `TauCeti.Probability`):

* unit variances: for `|s|, |t| < 1` the covariances are `1 / (1 - s t)`, `s / (1 - s t) ^ 2`
  and `(1 + s t) / (1 - s t) ^ 3`, and the Gram expression is `1 / (1 - t ^ 2) ^ 4`
  (`covariance_valueDeriv_randomPowerSeries_of_variance_one` and
  `covariance_mul_covariance_deriv_sub_sq_randomPowerSeries_of_variance_one`);
* variances `1 / k!`: for all `s, t` the covariances are `exp (s t)`, `s exp (s t)` and
  `(1 + s t) exp (s t)`, and the Gram expression is `exp (t ^ 2) ^ 2`
  (`covariance_valueDeriv_randomPowerSeries_of_variance_inv_factorial` and
  `covariance_mul_covariance_deriv_sub_sq_randomPowerSeries_of_variance_inv_factorial`).

In both cases the Gram expression is positive, so the covariance matrix of `(F(t), F'(t))` is
positive definite, and the Edelman–Kostlan zero intensity `π⁻¹ (A C − B ²) ^ (1/2) / A` evaluates
to `1 / (π (1 - t ^ 2))` on `(-1, 1)` and to the constant `1 / π` on `ℝ` respectively
(`zeroIntensity_randomPowerSeries_of_variance_one` and
`zeroIntensity_randomPowerSeries_of_variance_inv_factorial`). The integral of the first intensity
over `[x, y] ⊆ (-1, 1)` is `(2 π)⁻¹ log ((1 - x) (1 + y) / ((1 + x) (1 - y)))`
(`setLIntegral_Icc_one_div_pi_mul_one_sub_sq`).

General results on Gaussian random power series assume that `∑ k, c k r ^ (2 k) < ∞` for every `r`
less than the radius of convergence, where `c k` are the variances of the coefficients. For the two
classical series this is `summable_one_mul_pow_two_mul` and
`summable_inv_factorial_mul_pow_two_mul`.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*, Bull. Amer. Math.
  Soc. (N.S.) 32 (1995), 1–37, §§3.2.1 and 3.2.3.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Nat

namespace TauCeti.Probability

/-! ### Summability of the variances -/

/-- The variances of the terms of the power series with standard normal coefficients are summable at
every `r` with `|r| < 1`. -/
theorem summable_one_mul_pow_two_mul {r : ℝ} (hr : |r| < 1) :
    Summable fun k : ℕ ↦ ((1 : ℝ≥0) : ℝ) * r ^ (2 * k) := by
  simpa [pow_mul] using
    summable_geometric_of_lt_one (sq_nonneg r) ((sq_lt_one_iff_abs_lt_one r).mpr hr)

/-- The variances of the terms of the power series with coefficients of variances `1 / k!` are
summable at every real `r`. -/
theorem summable_inv_factorial_mul_pow_two_mul (r : ℝ) :
    Summable fun k : ℕ ↦ (((k ! : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * r ^ (2 * k) := by
  simpa [pow_mul, div_eq_inv_mul] using Real.summable_pow_div_factorial (r ^ 2)

/-! ### Closed forms of the covariance series -/

section Series

variable {s t : ℝ}

/-- `∑ k, s ^ k (k t ^ (k - 1)) = s / (1 - s t)²` for `‖s t‖ < 1`. -/
private theorem hasSum_pow_mul_natCast_mul_pow_pred (h : ‖s * t‖ < 1) :
    HasSum (fun k : ℕ ↦ s ^ k * (k * t ^ (k - 1))) (s / (1 - s * t) ^ 2) := by
  rw [← hasSum_nat_add_iff' 1]
  convert (hasSum_choose_mul_geometric_of_norm_lt_one 1 h).mul_left s using 1
  · funext m
    simp only [Nat.choose_one_right, add_tsub_cancel_right]
    push_cast
    ring
  · simp [div_eq_mul_inv]

/-- `∑ k, (k s ^ (k - 1)) (k t ^ (k - 1)) = (1 + s t) / (1 - s t)³` for `‖s t‖ < 1`. -/
private theorem hasSum_natCast_mul_pow_pred_mul (h : ‖s * t‖ < 1) :
    HasSum (fun k : ℕ ↦ k * s ^ (k - 1) * (k * t ^ (k - 1)))
      ((1 + s * t) / (1 - s * t) ^ 3) := by
  rw [← hasSum_nat_add_iff' 1]
  convert TauCeti.hasSum_succ_sq_mul_geometric_of_norm_lt_one h using 1
  · funext m
    simp only [add_tsub_cancel_right]
    push_cast
    ring
  · simp

/-- `∑ k, (k!)⁻¹ s ^ k (k t ^ (k - 1)) = s exp (s t)`. -/
private theorem hasSum_inv_factorial_mul_pow_mul_natCast_mul_pow_pred (s t : ℝ) :
    HasSum (fun k : ℕ ↦ ((k ! : ℝ))⁻¹ * (s ^ k * (k * t ^ (k - 1)))) (s * exp (s * t)) := by
  rw [← hasSum_nat_add_iff' 1]
  convert (by simpa using Real.hasSum_descFactorial_mul_pow_div_factorial (s * t) 0 :
    HasSum (fun m : ℕ ↦ (s * t) ^ m / m !) (exp (s * t))).mul_left s using 1
  · funext m
    simp only [Nat.factorial_succ, add_tsub_cancel_right]
    push_cast
    field_simp
    ring
  · simp

/-- `∑ k, (k!)⁻¹ (k s ^ (k - 1)) (k t ^ (k - 1)) = (1 + s t) exp (s t)`. -/
private theorem hasSum_inv_factorial_mul_natCast_mul_pow_pred_mul (s t : ℝ) :
    HasSum (fun k : ℕ ↦ ((k ! : ℝ))⁻¹ * (k * s ^ (k - 1) * (k * t ^ (k - 1))))
      ((1 + s * t) * exp (s * t)) := by
  have h0 : HasSum (fun m : ℕ ↦ (s * t) ^ m / m !) (exp (s * t)) := by
    simpa using Real.hasSum_descFactorial_mul_pow_div_factorial (s * t) 0
  have h1 : HasSum (fun m : ℕ ↦ m * (s * t) ^ m / m !) (s * t * exp (s * t)) := by
    simpa using Real.hasSum_descFactorial_mul_pow_div_factorial (s * t) 1
  rw [← hasSum_nat_add_iff' 1]
  -- the `(m + 1)`-st term is `(m + 1) x ^ m / m!` with `x = s t`
  convert h1.add h0 using 1
  · funext m
    simp only [Nat.factorial_succ, add_tsub_cancel_right]
    push_cast
    field_simp
    ring
  · simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, zero_mul, mul_zero,
      sub_zero]
    ring

end Series

/-! ### The covariance matrices -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {a : ℕ → Ω → ℝ}

/-- The covariances of the values and first derivatives of a Gaussian random power series at two
points `s` and `t`, as the sums of their series. -/
private theorem hasSum_covariance_iteratedDeriv_zero_one {c : ℕ → ℝ≥0}
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P) (hind : iIndepFun a P) {R : ℝ≥0∞}
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k))
    {s t : ℝ} (hs : ENNReal.ofReal |s| < R) (ht : ENNReal.ofReal |t| < R) :
    HasSum (fun k ↦ (c k : ℝ) * (s ^ k * t ^ k))
      cov[fun ω ↦ ∑' k, a k ω * s ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P] ∧
    HasSum (fun k ↦ (c k : ℝ) * (s ^ k * (k * t ^ (k - 1))))
      cov[fun ω ↦ ∑' k, a k ω * s ^ k, fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] ∧
    HasSum (fun k ↦ (c k : ℝ) * (k * s ^ (k - 1) * (k * t ^ (k - 1))))
      cov[fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) s,
        fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] := by
  have h (i j : ℕ) := hasSum_covariance_iteratedDeriv_randomPowerSeries
    (fun k ↦ (ha k).hasGaussianLaw) hind
    (fun r hr ↦ (summable_integral_sq_mul_iff_of_hasLaw_gaussianReal ha _).2 (hc r hr)) i j hs ht
  simp only [(ha _).variance_gaussianReal] at h
  have h00 := h 0 0
  have h01 := h 0 1
  have h11 := h 1 1
  simp only [iteratedDeriv_zero, iteratedDeriv_one, Nat.descFactorial_zero, Nat.descFactorial_one,
    Nat.cast_one, one_mul, Nat.sub_zero] at h00 h01 h11
  exact ⟨h00, h01, h11⟩

/-- **The value–derivative covariances of the power series with standard normal coefficients.**
Let `a k` be independent standard normal variables and `F(x) = ∑' k, a k x ^ k`. For `|s| < 1` and
`|t| < 1`, `cov(F(s), F(t)) = 1 / (1 - s t)`, `cov(F(s), F'(t)) = s / (1 - s t)²` and
`cov(F'(s), F'(t)) = (1 + s t) / (1 - s t)³`. -/
theorem covariance_valueDeriv_randomPowerSeries_of_variance_one
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 1) P) (hind : iIndepFun a P) {s t : ℝ}
    (hs : |s| < 1) (ht : |t| < 1) :
    cov[fun ω ↦ ∑' k, a k ω * s ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P] = 1 / (1 - s * t) ∧
    cov[fun ω ↦ ∑' k, a k ω * s ^ k, fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] =
      s / (1 - s * t) ^ 2 ∧
    cov[fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) s,
      fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] = (1 + s * t) / (1 - s * t) ^ 3 := by
  obtain ⟨h00, h01, h11⟩ := hasSum_covariance_iteratedDeriv_zero_one ha hind
    (fun _ hr ↦ summable_one_mul_pow_two_mul (by simpa using hr))
    (ENNReal.ofReal_lt_one.mpr hs) (ENNReal.ofReal_lt_one.mpr ht)
  have hst : ‖s * t‖ < 1 := TauCeti.norm_mul_lt_one s t (by rwa [Real.norm_eq_abs])
    (by rw [Real.norm_eq_abs]; exact ht.le)
  simp only [NNReal.coe_one, one_mul] at h00 h01 h11
  refine ⟨h00.unique ?_, h01.unique (hasSum_pow_mul_natCast_mul_pow_pred hst),
    h11.unique (hasSum_natCast_mul_pow_pred_mul hst)⟩
  convert hasSum_geometric_of_norm_lt_one hst using 1
  · funext k
    ring
  · rw [one_div]

/-- **The Gram expression of the power series with standard normal coefficients.** Let `a k` be
independent standard normal variables and `F(x) = ∑' k, a k x ^ k`. For `|t| < 1`,
`Var F(t) Var F'(t) - cov(F(t), F'(t))² = 1 / (1 - t²)⁴`, which is positive. -/
theorem covariance_mul_covariance_deriv_sub_sq_randomPowerSeries_of_variance_one
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 1) P) (hind : iIndepFun a P) {t : ℝ} (ht : |t| < 1) :
    cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P] *
        cov[fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t,
          fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] -
      cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] ^ 2 =
      1 / (1 - t ^ 2) ^ 4 := by
  obtain ⟨h00, h01, h11⟩ := covariance_valueDeriv_randomPowerSeries_of_variance_one ha hind ht ht
  have h1 : 1 - t ^ 2 ≠ 0 := (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one t).mpr ht)).ne'
  rw [h00, h01, h11, ← sq]
  field_simp
  ring

/-- **The zero intensity of the power series with standard normal coefficients.** Let `a k` be
independent standard normal variables and `F(x) = ∑' k, a k x ^ k`. For `|t| < 1`, the
Edelman–Kostlan intensity `(Var F(t) Var F'(t) - cov(F(t), F'(t))²) ^ (1/2) / (π Var F(t))` is
`1 / (π (1 - t²))`. -/
theorem zeroIntensity_randomPowerSeries_of_variance_one
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 1) P) (hind : iIndepFun a P) {t : ℝ} (ht : |t| < 1) :
    √(cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P] *
          cov[fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t,
            fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] -
        cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] ^ 2) /
      (π * cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P]) =
      1 / (π * (1 - t ^ 2)) := by
  rw [covariance_mul_covariance_deriv_sub_sq_randomPowerSeries_of_variance_one ha hind ht,
    (covariance_valueDeriv_randomPowerSeries_of_variance_one ha hind ht ht).1]
  have h1 : 0 < 1 - t ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one t).mpr ht)
  rw [show 1 / (1 - t ^ 2) ^ 4 = (1 / (1 - t ^ 2) ^ 2) ^ 2 by
      rw [div_pow, one_pow, ← pow_mul],
    Real.sqrt_sq (by positivity), ← sq]
  field_simp

/-- **The integral of the intensity `1 / (π (1 - t²))` over an interval.** For `-1 < x ≤ y < 1`,
the zero intensity of the power series with standard normal coefficients has integral
`(2 π)⁻¹ log ((1 - x) (1 + y) / ((1 + x) (1 - y)))` over `[x, y]`. -/
theorem setLIntegral_Icc_one_div_pi_mul_one_sub_sq {x y : ℝ} (hx : -1 < x) (hxy : x ≤ y)
    (hy : y < 1) :
    ∫⁻ t in Set.Icc x y, ENNReal.ofReal (1 / (π * (1 - t ^ 2))) =
      ENNReal.ofReal ((2 * π)⁻¹ * log ((1 - x) * (1 + y) / ((1 + x) * (1 - y)))) := by
  have hsub : Set.uIcc x y ⊆ Set.Ioo (-1 : ℝ) 1 := by
    rw [Set.uIcc_of_le hxy]
    exact Set.Icc_subset_Ioo hx hy
  have hne (t : ℝ) (ht : t ∈ Set.uIcc x y) : 0 < 1 - t ^ 2 := by
    obtain ⟨h₁, h₂⟩ := hsub ht
    nlinarith
  have hcont : ContinuousOn (fun t : ℝ ↦ 1 / (π * (1 - t ^ 2))) (Set.uIcc x y) :=
    continuousOn_const.div
      (continuous_const.mul (continuous_const.sub (continuous_pow 2))).continuousOn
      fun t ht ↦ (mul_pos pi_pos (hne t ht)).ne'
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ π⁻¹ * artanh t) (f' := fun t ↦ 1 / (π * (1 - t ^ 2)))
    (fun t ht ↦ by
      simpa [mul_inv, mul_comm] using (Real.hasDerivAt_artanh (hsub ht)).const_mul π⁻¹)
    hcont.intervalIntegrable
  rw [← restrict_Ioo_eq_restrict_Icc,
    TauCeti.setLIntegral_Ioo_ofReal_eq_ofReal_intervalIntegral hxy hcont.intervalIntegrable
      fun t ht ↦ by
        have := hne t (Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self ht))
        positivity,
    hint,
    artanh_eq_half_log ⟨hx.le, hxy.trans hy.le⟩,
    artanh_eq_half_log ⟨hx.le.trans hxy, hy.le⟩]
  congr 1
  have h₁ : 1 + x ≠ 0 := ne_of_gt (by linarith)
  have h₂ : 1 - x ≠ 0 := ne_of_gt (by linarith)
  have h₃ : 1 + y ≠ 0 := ne_of_gt (by linarith)
  have h₄ : 1 - y ≠ 0 := ne_of_gt (by linarith)
  rw [log_div h₃ h₄, log_div h₁ h₂, log_div (mul_ne_zero h₂ h₃) (mul_ne_zero h₁ h₄),
    log_mul h₂ h₃, log_mul h₁ h₄]
  field_simp
  ring

/-- **The value–derivative covariances of the power series with variances `1 / k!`.** Let `a k`
be independent centred normal variables of variances `1 / k!` and `F(x) = ∑' k, a k x ^ k`. For
all `s` and `t`, `cov(F(s), F(t)) = exp (s t)`, `cov(F(s), F'(t)) = s exp (s t)` and
`cov(F'(s), F'(t)) = (1 + s t) exp (s t)`. -/
theorem covariance_valueDeriv_randomPowerSeries_of_variance_inv_factorial
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (k ! : ℝ≥0)⁻¹) P) (hind : iIndepFun a P) (s t : ℝ) :
    cov[fun ω ↦ ∑' k, a k ω * s ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P] = exp (s * t) ∧
    cov[fun ω ↦ ∑' k, a k ω * s ^ k, fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] =
      s * exp (s * t) ∧
    cov[fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) s,
      fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] = (1 + s * t) * exp (s * t) := by
  obtain ⟨h00, h01, h11⟩ := hasSum_covariance_iteratedDeriv_zero_one ha hind
    (fun r _ ↦ summable_inv_factorial_mul_pow_two_mul r) ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  simp only [NNReal.coe_inv, NNReal.coe_natCast] at h00 h01 h11
  refine ⟨h00.unique ?_, h01.unique (hasSum_inv_factorial_mul_pow_mul_natCast_mul_pow_pred s t),
    h11.unique (hasSum_inv_factorial_mul_natCast_mul_pow_pred_mul s t)⟩
  convert (by simpa using Real.hasSum_descFactorial_mul_pow_div_factorial (s * t) 0 :
    HasSum (fun k : ℕ ↦ (s * t) ^ k / k !) (exp (s * t))) using 1
  funext k
  ring

/-- **The Gram expression of the power series with variances `1 / k!`.** Let `a k` be
independent centred normal variables of variances `1 / k!` and `F(x) = ∑' k, a k x ^ k`. For
every `t`, `Var F(t) Var F'(t) - cov(F(t), F'(t))² = exp (t²) ²`, which is positive. -/
theorem covariance_mul_covariance_deriv_sub_sq_randomPowerSeries_of_variance_inv_factorial
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (k ! : ℝ≥0)⁻¹) P) (hind : iIndepFun a P) (t : ℝ) :
    cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P] *
        cov[fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t,
          fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] -
      cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] ^ 2 =
      exp (t ^ 2) ^ 2 := by
  obtain ⟨h00, h01, h11⟩ :=
    covariance_valueDeriv_randomPowerSeries_of_variance_inv_factorial ha hind t t
  rw [h00, h01, h11, ← sq]
  ring

/-- **The zero intensity of the power series with variances `1 / k!`.** Let `a k` be independent
centred normal variables of variances `1 / k!` and `F(x) = ∑' k, a k x ^ k`. For every `t`, the
Edelman–Kostlan intensity `(Var F(t) Var F'(t) - cov(F(t), F'(t))²) ^ (1/2) / (π Var F(t))` is the
constant `1 / π`. -/
theorem zeroIntensity_randomPowerSeries_of_variance_inv_factorial
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (k ! : ℝ≥0)⁻¹) P) (hind : iIndepFun a P) (t : ℝ) :
    √(cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P] *
          cov[fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t,
            fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] -
        cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] ^ 2) /
      (π * cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P]) = 1 / π := by
  rw [covariance_mul_covariance_deriv_sub_sq_randomPowerSeries_of_variance_inv_factorial ha hind,
    (covariance_valueDeriv_randomPowerSeries_of_variance_inv_factorial ha hind t t).1,
    Real.sqrt_sq (exp_pos _).le, ← sq]
  field_simp

end TauCeti.Probability
