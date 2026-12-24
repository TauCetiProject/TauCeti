/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Probability.Distributions.Gaussian.Series

/-!
# Value–derivative covariances of two Gaussian random power series

Let `F(t) = ∑ k, a k t ^ k` with independent centred Gaussian coefficients `a k`. The value
`F(t)` and the derivative `F'(t)` are jointly Gaussian
(`TauCeti.Probability.isGaussianProcess_iteratedDeriv_randomPowerSeries`), and the
Edelman–Kostlan density of the real zeros of `F` at `t` is computed from their covariance matrix:
it is `π⁻¹ (q(t) q''(t) − q'(t) ²) ^ (1/2) / q(t)`, where `q(t) = Var F(t)`,
`q'(t) = cov(F(t), F'(t))` and `q''(t) = Var F'(t)`. This file computes the three entries of that
matrix, and the Gram expression `q q'' − q' ²`, for the two classical series:

* unit variances: for `|t| < 1` the entries are `1 / (1 - t ^ 2)`, `t / (1 - t ^ 2) ^ 2` and
  `(1 + t ^ 2) / (1 - t ^ 2) ^ 3`, the derivatives of the covariance kernel `1 / (1 - s t)` on the
  diagonal, and the Gram expression is `1 / (1 - t ^ 2) ^ 4`
  (`TauCeti.Probability.covariance_randomPowerSeries_one` and
  `TauCeti.Probability.covariance_mul_covariance_sub_sq_randomPowerSeries_one`);
* variances `1 / k!`: for every `t` the entries are `exp (t ^ 2)`, `t exp (t ^ 2)` and
  `(1 + t ^ 2) exp (t ^ 2)`, from the kernel `exp (s t)`, and the Gram expression is
  `exp (t ^ 2) ^ 2` (`TauCeti.Probability.covariance_randomPowerSeries_inv_factorial` and
  `TauCeti.Probability.covariance_mul_covariance_sub_sq_randomPowerSeries_inv_factorial`).

In both cases the Gram expression is positive, so the covariance matrix of `(F(t), F'(t))` is
positive definite, and the Edelman–Kostlan expression `π⁻¹ (q q'' − q' ²) ^ (1/2) / q` evaluates to
`1 / (π (1 - t ^ 2))` and to `1 / π` respectively.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*, Bull. Amer. Math.
  Soc. (N.S.) 32 (1995), 1–37, §§3.2.1 and 3.2.3.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Nat

namespace TauCeti.Probability

/-! ### Closed forms of the covariance series -/

section Series

variable {t : ℝ}

private theorem norm_sq_lt_one (ht : |t| < 1) : ‖t ^ 2‖ < 1 := by
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_lt_one₀ (abs_nonneg t) ht two_ne_zero

/-- `∑ k, t ^ k (k t ^ (k - 1)) = t / (1 - t²)²` for `|t| < 1`. -/
private theorem hasSum_pow_mul_natCast_mul_pow_pred (ht : |t| < 1) :
    HasSum (fun k : ℕ ↦ t ^ k * (k * t ^ (k - 1))) (t / (1 - t ^ 2) ^ 2) := by
  rw [← hasSum_nat_add_iff' 1]
  convert (hasSum_choose_mul_geometric_of_norm_lt_one 1 (norm_sq_lt_one ht)).mul_left t using 1
  · funext m
    simp only [Nat.choose_one_right, add_tsub_cancel_right]
    push_cast
    ring
  · simp [div_eq_mul_inv]

/-- `∑ k, (k t ^ (k - 1)) ² = (1 + t²) / (1 - t²)³` for `|t| < 1`. -/
private theorem hasSum_natCast_mul_pow_pred_sq (ht : |t| < 1) :
    HasSum (fun k : ℕ ↦ k * t ^ (k - 1) * (k * t ^ (k - 1))) ((1 + t ^ 2) / (1 - t ^ 2) ^ 3) := by
  have hr := norm_sq_lt_one ht
  have h1 : 1 - t ^ 2 ≠ 0 := by
    have : t ^ 2 < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)] using hr
    linarith
  rw [← hasSum_nat_add_iff' 1]
  -- `(m + 1)² = 2 C(m + 2, 2) - C(m + 1, 1)`
  convert ((hasSum_choose_mul_geometric_of_norm_lt_one 2 hr).mul_left 2).sub
    (hasSum_choose_mul_geometric_of_norm_lt_one 1 hr) using 1
  · funext m
    simp only [Nat.choose_one_right, add_tsub_cancel_right, Nat.cast_choose_two]
    push_cast
    ring
  · simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, zero_mul, sub_zero]
    field_simp
    ring

private theorem hasSum_pow_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / n !) (exp x) := by
  simpa [← exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x

/-- `∑ k, (k!)⁻¹ t ^ k (k t ^ (k - 1)) = t exp (t²)`. -/
private theorem hasSum_inv_factorial_mul_pow_mul_natCast_mul_pow_pred (t : ℝ) :
    HasSum (fun k : ℕ ↦ ((k ! : ℝ))⁻¹ * (t ^ k * (k * t ^ (k - 1)))) (t * exp (t ^ 2)) := by
  rw [← hasSum_nat_add_iff' 1]
  convert (hasSum_pow_div_factorial (t ^ 2)).mul_left t using 1
  · funext m
    simp only [Nat.factorial_succ, add_tsub_cancel_right]
    push_cast
    field_simp
    ring
  · simp

/-- `∑ k, (k!)⁻¹ (k t ^ (k - 1)) ² = (1 + t²) exp (t²)`. -/
private theorem hasSum_inv_factorial_mul_natCast_mul_pow_pred_sq (t : ℝ) :
    HasSum (fun k : ℕ ↦ ((k ! : ℝ))⁻¹ * (k * t ^ (k - 1) * (k * t ^ (k - 1))))
      ((1 + t ^ 2) * exp (t ^ 2)) := by
  -- `∑ m, m x ^ m / m! = x exp x`, by the same shift of the index
  have hm (x : ℝ) : HasSum (fun m : ℕ ↦ m * x ^ m / m !) (x * exp x) := by
    rw [← hasSum_nat_add_iff' 1]
    convert (hasSum_pow_div_factorial x).mul_left x using 1
    · funext m
      simp only [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    · simp
  rw [← hasSum_nat_add_iff' 1]
  -- the `(m + 1)`-st term is `(m + 1) x ^ m / m!` with `x = t²`
  convert (hm (t ^ 2)).add (hasSum_pow_div_factorial (t ^ 2)) using 1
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

/-- The covariance of the `i`-th and `j`-th derivatives of a Gaussian random power series at the
same point `t`, for `i, j ≤ 1`, as the sum of its series. -/
private theorem hasSum_covariance_iteratedDeriv_zero_one {c : ℕ → ℝ≥0}
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P) (hind : iIndepFun a P) {R : ℝ≥0∞}
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k))
    {t : ℝ} (ht : ENNReal.ofReal |t| < R) :
    HasSum (fun k ↦ (c k : ℝ) * (t ^ k * t ^ k))
      cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P] ∧
    HasSum (fun k ↦ (c k : ℝ) * (t ^ k * (k * t ^ (k - 1))))
      cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] ∧
    HasSum (fun k ↦ (c k : ℝ) * (k * t ^ (k - 1) * (k * t ^ (k - 1))))
      cov[fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t,
        fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] := by
  have h00 := hasSum_covariance_iteratedDeriv_randomPowerSeries ha hind hc 0 0 ht ht
  have h01 := hasSum_covariance_iteratedDeriv_randomPowerSeries ha hind hc 0 1 ht ht
  have h11 := hasSum_covariance_iteratedDeriv_randomPowerSeries ha hind hc 1 1 ht ht
  simp only [iteratedDeriv_zero, iteratedDeriv_one, Nat.descFactorial_zero, Nat.descFactorial_one,
    Nat.cast_one, one_mul, Nat.sub_zero] at h00 h01 h11
  exact ⟨h00, h01, h11⟩

/-- **The value–derivative covariances of the power series with standard normal coefficients.**
Let `a k` be independent standard normal variables and `F(x) = ∑' k, a k x ^ k`. For `|t| < 1`,
`Var F(t) = 1 / (1 - t²)`, `cov(F(t), F'(t)) = t / (1 - t²)²` and
`Var F'(t) = (1 + t²) / (1 - t²)³`. -/
theorem covariance_randomPowerSeries_one (ha : ∀ k, HasLaw (a k) (gaussianReal 0 1) P)
    (hind : iIndepFun a P) {t : ℝ} (ht : |t| < 1) :
    cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P] = 1 / (1 - t ^ 2) ∧
    cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] =
      t / (1 - t ^ 2) ^ 2 ∧
    cov[fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t,
      fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] = (1 + t ^ 2) / (1 - t ^ 2) ^ 3 := by
  have hc (r : ℝ≥0) (hr : (r : ℝ≥0∞) < 1) :
      Summable fun k ↦ ((1 : ℝ≥0) : ℝ) * (r : ℝ) ^ (2 * k) := by
    have hr' : (r : ℝ) ^ 2 < 1 := pow_lt_one₀ r.coe_nonneg (by exact_mod_cast hr) two_ne_zero
    simpa [pow_mul] using summable_geometric_of_lt_one (sq_nonneg (r : ℝ)) hr'
  obtain ⟨h00, h01, h11⟩ := hasSum_covariance_iteratedDeriv_zero_one ha hind hc
    (by rwa [ENNReal.ofReal_lt_one])
  simp only [NNReal.coe_one, one_mul] at h00 h01 h11
  refine ⟨h00.unique ?_, h01.unique (hasSum_pow_mul_natCast_mul_pow_pred ht),
    h11.unique (hasSum_natCast_mul_pow_pred_sq ht)⟩
  convert hasSum_geometric_of_abs_lt_one (r := t ^ 2) (by simpa using norm_sq_lt_one ht) using 1
  · funext k
    ring
  · rw [one_div]

/-- **The Gram expression of the power series with standard normal coefficients.** Let `a k` be
independent standard normal variables and `F(x) = ∑' k, a k x ^ k`. For `|t| < 1`,
`Var F(t) Var F'(t) - cov(F(t), F'(t))² = 1 / (1 - t²)⁴`, which is positive. -/
theorem covariance_mul_covariance_sub_sq_randomPowerSeries_one
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 1) P) (hind : iIndepFun a P) {t : ℝ} (ht : |t| < 1) :
    cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P] *
        cov[fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t,
          fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] -
      cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] ^ 2 =
      1 / (1 - t ^ 2) ^ 4 := by
  obtain ⟨h00, h01, h11⟩ := covariance_randomPowerSeries_one ha hind ht
  have h1 : 1 - t ^ 2 ≠ 0 := by
    have : t ^ 2 < 1 := by simpa using (norm_sq_lt_one ht).trans_le' (le_abs_self _)
    linarith
  rw [h00, h01, h11]
  field_simp
  ring

/-- **The value–derivative covariances of the power series with variances `1 / k!`.** Let `a k`
be independent centred normal variables of variances `1 / k!` and `F(x) = ∑' k, a k x ^ k`. For
every `t`, `Var F(t) = exp (t²)`, `cov(F(t), F'(t)) = t exp (t²)` and
`Var F'(t) = (1 + t²) exp (t²)`. -/
theorem covariance_randomPowerSeries_inv_factorial
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (k ! : ℝ≥0)⁻¹) P) (hind : iIndepFun a P) (t : ℝ) :
    cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P] = exp (t ^ 2) ∧
    cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] =
      t * exp (t ^ 2) ∧
    cov[fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t,
      fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] = (1 + t ^ 2) * exp (t ^ 2) := by
  have hc (r : ℝ≥0) (_ : (r : ℝ≥0∞) < ⊤) :
      Summable fun k ↦ (((k ! : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (r : ℝ) ^ (2 * k) := by
    simpa [pow_mul, div_eq_inv_mul] using Real.summable_pow_div_factorial ((r : ℝ) ^ 2)
  obtain ⟨h00, h01, h11⟩ := hasSum_covariance_iteratedDeriv_zero_one ha hind hc
    ENNReal.ofReal_lt_top
  simp only [NNReal.coe_inv, NNReal.coe_natCast] at h00 h01 h11
  refine ⟨h00.unique ?_, h01.unique (hasSum_inv_factorial_mul_pow_mul_natCast_mul_pow_pred t),
    h11.unique (hasSum_inv_factorial_mul_natCast_mul_pow_pred_sq t)⟩
  convert hasSum_pow_div_factorial (t ^ 2) using 1
  funext k
  ring

/-- **The Gram expression of the power series with variances `1 / k!`.** Let `a k` be
independent centred normal variables of variances `1 / k!` and `F(x) = ∑' k, a k x ^ k`. For
every `t`, `Var F(t) Var F'(t) - cov(F(t), F'(t))² = exp (t²) ²`, which is positive. -/
theorem covariance_mul_covariance_sub_sq_randomPowerSeries_inv_factorial
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (k ! : ℝ≥0)⁻¹) P) (hind : iIndepFun a P) (t : ℝ) :
    cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P] *
        cov[fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t,
          fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] -
      cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] ^ 2 =
      exp (t ^ 2) ^ 2 := by
  obtain ⟨h00, h01, h11⟩ := covariance_randomPowerSeries_inv_factorial ha hind t
  rw [h00, h01, h11]
  ring

end TauCeti.Probability
