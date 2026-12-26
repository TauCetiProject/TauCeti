/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Analysis.ODE.RungeKutta.ShuOsher.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.IntervalCases
import TauCeti.Algebra.Polynomial.Binomial

/-!
# Sharpness of the SSP coefficient barrier at linear orders one and two

The composition of `s` forward Euler substeps of size `h / s` attains SSP coefficient `s`.
For `s ≥ 2`, taking substeps of size `h / (s - 1)` and averaging the result with the initial
value, with weight `1 / s` on the initial value, gives a method with SSP coefficient `s - 1`.
The respective stability polynomials agree with the exponential series through the linear
and quadratic terms. Thus both families attain the bound in
`TauCeti.ShuOsherForm.le_of_coeff_eq_inv_factorial`.

`eulerSubsteps 1` is forward Euler, and `secondOrderEulerSubsteps 0` is Heun's method.

These methods are described in Gottlieb, *On high order strong stability preserving Runge–Kutta
and multi step time discretizations*, J. Sci. Comput. **25** (2005), 105–128, Section 2.3, p. 115.
-/

public section

namespace TauCeti.Examples.ShuOsherForm

open TauCeti Polynomial
open scoped Function

private theorem iterate_polynomialEulerStep (s : ℕ) (r : ℝ) :
    (fun p : ℝ[X] ↦ p + (1 / r) • (X * p))^[s] 1 = (1 + C (1 / r) * X) ^ s := by
  have heq : (fun p : ℝ[X] ↦ p + (1 / r) • (X * p)) = ((1 + C (1 / r) * X) • ·) := by
    funext p
    simp only [smul_eq_C_mul, smul_eq_mul, add_mul, one_mul, mul_assoc]
  rw [heq, smul_iterate_apply, smul_eq_mul, mul_one]

/-- The stability polynomial of `s` equal Euler substeps is `(1 + X / s)^s`. -/
theorem eulerSubsteps_stabilityPolynomial (s : ℕ) :
    (eulerSubsteps s).stages (fun p ↦ X * p) 1 1 s = (1 + C (1 / (s : ℝ)) * X) ^ s := by
  rw [eulerSubsteps_stages_last, iterate_polynomialEulerStep]

/-- The stability polynomial of the `n + 2`-stage second-order method is the weighted sum of
`1` and `(1 + X / (n + 1))^(n + 2)`. -/
theorem secondOrderEulerSubsteps_stabilityPolynomial (n : ℕ) :
    (secondOrderEulerSubsteps n).stages (fun p ↦ X * p) 1 1 (n + 2) =
      C (1 / (n + 2 : ℝ)) +
        C (1 - 1 / (n + 2 : ℝ)) * (1 + C (1 / (n + 1 : ℝ)) * X) ^ (n + 2) := by
  rw [secondOrderEulerSubsteps_stages_last, iterate_polynomialEulerStep]
  simp only [smul_eq_C_mul, mul_one]

-- Heun's stability polynomial in expanded form.
example : (secondOrderEulerSubsteps 0).stages (fun p ↦ X * p) 1 1 2 =
    1 + X + C (1 / 2 : ℝ) * X ^ 2 := by
  rw [secondOrderEulerSubsteps_stabilityPolynomial]
  have hweight : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simp only [Nat.cast_zero, hweight, zero_add, div_one, map_one, one_mul]
  have hhalf : C (1 / 2 : ℝ) + C (1 / 2 : ℝ) = 1 := by
    rw [← map_add]
    norm_num
  linear_combination (1 + X) * hhalf

/-- The stability polynomial of the `s`-fold Euler method agrees with the exponential series
through degree one whenever there is at least one substep. -/
theorem eulerSubsteps_coeff {s q : ℕ} (hs : 0 < s) (hq : q ≤ 1) :
    ((eulerSubsteps s).stages (fun p ↦ X * p) 1 1 s).coeff q = 1 / (q.factorial : ℝ) := by
  rw [eulerSubsteps_stabilityPolynomial, ← C_1, coeff_C_add_C_mul_X_pow, one_pow, mul_one]
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  interval_cases q <;> simp [hs']

/-- The stability polynomial of the `n + 2`-stage second-order method agrees with the exponential
series through degree two. -/
theorem secondOrderEulerSubsteps_coeff (n : ℕ) {q : ℕ} (hq : q ≤ 2) :
    ((secondOrderEulerSubsteps n).stages (fun p ↦ X * p) 1 1 (n + 2)).coeff q =
      1 / (q.factorial : ℝ) := by
  rw [secondOrderEulerSubsteps_stabilityPolynomial]
  simp only [coeff_add, coeff_C, coeff_C_mul]
  rw [← C_1, coeff_C_add_C_mul_X_pow, one_pow, mul_one]
  have hn₁ : (n + 1 : ℝ) ≠ 0 := by positivity
  have hn₂ : (n + 2 : ℝ) ≠ 0 := by positivity
  interval_cases q <;>
    norm_num [Nat.cast_choose_two] <;> field_simp <;> ring

/-- For a positive number of equal Euler substeps, the SSP coefficient cannot exceed the
number of substeps. -/
theorem le_of_eulerSubsteps_isSSPWith {s : ℕ} (hs : 0 < s) {r : ℝ}
    (hr : (eulerSubsteps s).IsSSPWith r) : r ≤ s := by
  have h := TauCeti.ShuOsherForm.le_of_coeff_eq_inv_factorial hr
    ((eulerSubsteps s).isStages_stages _ 1 1)
    (p := 1) le_rfl fun _ hq ↦ eulerSubsteps_coeff hs hq
  simpa using h

/-- For the `n + 2`-stage second-order method, the SSP coefficient cannot exceed `n + 1`. -/
theorem le_of_secondOrderEulerSubsteps_isSSPWith {n : ℕ} {r : ℝ}
    (hr : (secondOrderEulerSubsteps n).IsSSPWith r) : r ≤ (n + 1 : ℝ) := by
  have h := TauCeti.ShuOsherForm.le_of_coeff_eq_inv_factorial hr
    ((secondOrderEulerSubsteps n).isStages_stages _ 1 1)
    (p := 2) (by decide) fun _ hq ↦ secondOrderEulerSubsteps_coeff n hq
  push_cast at h
  linarith

end TauCeti.Examples.ShuOsherForm
