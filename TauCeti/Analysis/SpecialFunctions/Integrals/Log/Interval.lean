/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Closed-form logarithmic interval integrals

When the closed unordered interval `[[a, b]]` avoids `0`, the substitution `u = log t` evaluates
`∫ t in a..b, (log t) ^ k / t` in closed form as
`((log b) ^ (k + 1) - (log a) ^ (k + 1)) / (k + 1)`.

## Main declarations

* `TauCeti.integral_div_add_eq_sub_mul_log_add_mul_log` evaluates the integral of
  `t / (x + t)` on `[0, T]` for nonnegative `x` and `T`.
* `TauCeti.integral_log_pow_div_self`:
  `∫ t in a..b, (log t) ^ k / t = ((log b) ^ (k + 1) - (log a) ^ (k + 1)) / (k + 1)` when
  `0 ∉ [[a, b]]`.
* `TauCeti.integral_log_div_add_pow_div` evaluates the shifted integrand
  `(Real.log (x / t) + a)^k / t` by the same substitution with an affine change of variable.
* `TauCeti.integral_log_sq_add_sq`: for every `c`, the antiderivative
  `x * log (c ^ 2 + x ^ 2) - 2 * x + 2 * c * arctan (x / c)` evaluates
  `∫ x in a..b, log (c ^ 2 + x ^ 2)` over every interval.
-/

public section

namespace TauCeti

/-- When the interval `[[a, b]]` avoids `0`, the interval integral
`∫ t in a..b, (log t) ^ k / t` evaluates to `((log b) ^ (k + 1) - (log a) ^ (k + 1)) / (k + 1)`. -/
theorem integral_log_pow_div_self (k : ℕ) {a b : ℝ} (h : (0 : ℝ) ∉ Set.uIcc a b) :
    ∫ t : ℝ in a..b, Real.log t ^ k / t =
      (Real.log b ^ (k + 1) - Real.log a ^ (k + 1)) / (k + 1 : ℝ) := by
  have hne (t : ℝ) (ht : t ∈ Set.uIcc a b) : t ≠ 0 := fun ht0 ↦ h (ht0 ▸ ht)
  simpa [div_eq_mul_inv] using
    (intervalIntegral.integral_comp_mul_deriv (f := Real.log) (f' := fun t ↦ t⁻¹)
      (g := fun u ↦ u ^ k) (fun t ht ↦ Real.hasDerivAt_log (hne t ht))
      (continuousOn_inv₀.mono fun t ht ↦ hne t ht) (continuous_pow k)).trans
      (integral_pow (a := Real.log a) (b := Real.log b) k)

/-- For nonzero `x` and an interval `[[u, v]]` avoiding zero, the integral of
`(Real.log (x / t) + a)^k / t` is the difference of the shifted logarithmic powers at the
endpoints, divided by `k + 1`. The substitution is `s = Real.log x - Real.log t + a`. -/
theorem integral_log_div_add_pow_div (k : ℕ) {x a u v : ℝ} (hx : x ≠ 0)
    (h : (0 : ℝ) ∉ Set.uIcc u v) :
    (∫ t in u..v, (Real.log (x / t) + a) ^ k / t) =
      (Real.log (x / u) + a) ^ (k + 1) / (k + 1 : ℕ) -
        (Real.log (x / v) + a) ^ (k + 1) / (k + 1 : ℕ) := by
  let s (t : ℝ) := Real.log x - Real.log t + a
  have hne (t : ℝ) (ht : t ∈ Set.uIcc u v) : t ≠ 0 := fun ht₀ ↦ h (ht₀ ▸ ht)
  calc
    _ = ∫ t in u..v, -(s t ^ k) * -t⁻¹ := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      simp only [s, Real.log_div hx (hne t ht), neg_mul_neg]
      rw [div_eq_mul_inv]
    _ = ∫ w in s u..s v, -(w ^ k) :=
      intervalIntegral.integral_comp_mul_deriv (f := s) (g := fun w => -(w ^ k))
        (fun t ht => ((Real.hasDerivAt_log (hne t ht)).const_sub (Real.log x)).add_const a)
        (continuousOn_inv₀.neg.mono hne) (continuous_pow k).neg
    _ = _ := by
      simp only [intervalIntegral.integral_neg, integral_pow, neg_sub, sub_div, ← Nat.cast_succ, s,
        Real.log_div hx (hne u Set.left_mem_uIcc), Real.log_div hx (hne v Set.right_mem_uIcc)]

/-- The integral of `log (c ^ 2 + x ^ 2)` over any interval is the increment of
`x * log (c ^ 2 + x ^ 2) - 2 * x + 2 * c * arctan (x / c)`. For `c = 0` the arctangent term
vanishes and this is twice `integral_log`. -/
theorem integral_log_sq_add_sq {a b c : ℝ} :
    ∫ x in a..b, Real.log (c ^ 2 + x ^ 2) =
      b * Real.log (c ^ 2 + b ^ 2) - 2 * b + 2 * c * Real.arctan (b / c) -
        (a * Real.log (c ^ 2 + a ^ 2) - 2 * a + 2 * c * Real.arctan (a / c)) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_pow two_ne_zero, zero_add, Real.log_pow, Nat.cast_ofNat,
      intervalIntegral.integral_const_mul, integral_log, mul_zero, zero_mul, add_zero]
    ring
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => x * Real.log (c ^ 2 + x ^ 2) - 2 * x + 2 * c * Real.arctan (x / c))
    (fun x _ => ?_)
    ((by fun_prop (disch := intro x; positivity) :
      Continuous fun x : ℝ => Real.log (c ^ 2 + x ^ 2)).intervalIntegrable _ _)
  have hpos : 0 < c ^ 2 + x ^ 2 := by positivity
  have h := ((hasDerivAt_id' x).fun_mul (((hasDerivAt_pow 2 x).const_add (c ^ 2)).log
    hpos.ne')).fun_sub ((hasDerivAt_id' x).const_mul 2) |>.fun_add
    (((hasDerivAt_id' x).div_const c).arctan.const_mul (2 * c))
  convert h using 1
  field_simp
  ring

open MeasureTheory Set Real in
/-- The integral representation of `x log x` through the resolvents `(x + t)⁻¹`: for `x, T ≥ 0`,
the integral of `t / (x + t)` over `0 ≤ t ≤ T` is `T - x log (x + T) + x log x`. -/
theorem integral_div_add_eq_sub_mul_log_add_mul_log {x T : ℝ} (hx : 0 ≤ x) (hT : 0 ≤ T) :
    ∫ t in 0..T, t / (x + t) = T - x * log (x + T) + x * log x := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (1 : ℝ))]
    · simp
    · filter_upwards [(countable_singleton (0 : ℝ)).ae_notMem volume] with t ht _
      rw [zero_add, div_self (by simpa using ht)]
  have hne (t : ℝ) (ht : t ∈ uIcc 0 T) : x + t ≠ 0 := by
    rw [uIcc_of_le hT] at ht
    linarith [ht.1]
  have hderiv (t : ℝ) (ht : t ∈ uIcc 0 T) :
      HasDerivAt (fun t ↦ t - x * log (x + t)) (t / (x + t)) t := by
    refine ((hasDerivAt_id' t).sub
      ((((hasDerivAt_id' t).const_add x).log (hne t ht)).const_mul x)).congr_deriv ?_
    field_simp [hne t ht]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (ContinuousOn.div (by fun_prop) (by fun_prop) hne).intervalIntegrable]
  simp

end TauCeti
