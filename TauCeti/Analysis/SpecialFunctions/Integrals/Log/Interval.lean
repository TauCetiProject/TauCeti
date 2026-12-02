/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Closed-form logarithmic interval integrals

When the closed unordered interval `[[a, b]]` avoids `0`, the substitution `u = log t` evaluates
`∫ t in a..b, (log t) ^ k / t` in closed form as
`((log b) ^ (k + 1) - (log a) ^ (k + 1)) / (k + 1)`.

## Main declarations

* `TauCeti.integral_log_pow_div_self`:
  `∫ t in a..b, (log t) ^ k / t = ((log b) ^ (k + 1) - (log a) ^ (k + 1)) / (k + 1)` when
  `0 ∉ [[a, b]]`.
* `TauCeti.integral_log_div_add_pow_div` evaluates the shifted integrand
  `(Real.log (x / t) + a)^k / t` by the same substitution with an affine change of variable.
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

end TauCeti
