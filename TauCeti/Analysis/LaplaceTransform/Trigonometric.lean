/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Basic
public import Mathlib.Analysis.Complex.Trigonometric
import TauCeti.Analysis.LaplaceTransform.Elementary

/-!
# Laplace transforms of the trigonometric and hyperbolic functions

For a complex frequency `a`, the one-sided Laplace transforms of `cosh (a t)`, `sinh (a t)`,
`cos (a t)` and `sin (a t)` converge absolutely and are

* `𝓛 [cosh (a t)] (s) = s / (s² - a²)` and `𝓛 [sinh (a t)] (s) = a / (s² - a²)` for
  `|Re a| < Re s`;
* `𝓛 [cos (a t)] (s) = s / (s² + a²)` and `𝓛 [sin (a t)] (s) = a / (s² + a²)` for
  `|Im a| < Re s`.

Under these hypotheses the denominators do not vanish: `s² ∓ a² = (s - b)(s + b)` with `b = a`
or `b = i a`, and `Re (s ∓ b) > 0`. The hyperbolic pairs follow from the exponential pair
`TauCeti.hasLaplace_cexp_mul` at `±a`, and the trigonometric ones from the hyperbolic ones at
`i a`, through `cos x = cosh (x i)` and `sin x = -i sinh (x i)`.

The proofs are adapted from B. Braams, `lean-SFIT`, `SFIT/Laplace/Pairs.lean`
(<https://github.com/bjbraams/lean-SFIT>). References: F. Oberhettinger and L. Badii, *Tables of
Laplace Transforms*, Springer, 1973, 7.1–7.2, p. 54; G. Doetsch, *Introduction to the Theory and
Application of the Laplace Transformation*, Springer, 1974, table, p. 319.

## Main results

* `TauCeti.hasLaplace_cosh`, `TauCeti.hasLaplace_sinh`: the hyperbolic pairs.
* `TauCeti.hasLaplace_cos`, `TauCeti.hasLaplace_sin`: the trigonometric pairs.
-/

public section

open Complex

namespace TauCeti

variable {a s : ℂ}

/-- For `|Re a| < Re s`, the exponentials `e^{± a t}` have the Laplace transforms
`(s ∓ a)⁻¹`, and `(s - a)(s + a) ≠ 0`. -/
private theorem hasLaplace_cexp_mul_pm (hs : |a.re| < s.re) :
    HasLaplace (fun t : ℝ ↦ exp (a * t)) s (s - a)⁻¹ ∧
      HasLaplace (fun t : ℝ ↦ exp (-a * t)) s (s + a)⁻¹ ∧ s - a ≠ 0 ∧ s + a ≠ 0 := by
  have h₁ : a.re < s.re := (le_abs_self a.re).trans_lt hs
  have h₂ : (-a).re < s.re := by
    rw [neg_re]
    exact (neg_le_abs a.re).trans_lt hs
  refine ⟨hasLaplace_cexp_mul h₁, by simpa using hasLaplace_cexp_mul h₂, ?_, ?_⟩
  · rintro h
    rw [sub_eq_zero] at h
    exact h₁.ne (congrArg re h).symm
  · rintro h
    rw [← sub_neg_eq_add, sub_eq_zero] at h
    exact h₂.ne (congrArg re h).symm

/-- **The hyperbolic cosine pair**: for `|Re a| < Re s`, the Laplace transform of
`t ↦ cosh (a t)` is `s / (s² - a²)`. -/
theorem hasLaplace_cosh (hs : |a.re| < s.re) :
    HasLaplace (fun t : ℝ ↦ cosh (a * t)) s (s / (s ^ 2 - a ^ 2)) := by
  obtain ⟨h₁, h₂, hn₁, hn₂⟩ := hasLaplace_cexp_mul_pm hs
  convert (h₁.fun_add h₂).const_smul (2⁻¹ : ℂ) using 1
  · funext t
    rw [Pi.smul_apply, smul_eq_mul, neg_mul]
    linear_combination 2⁻¹ * two_cosh (a * t)
  · rw [smul_eq_mul, show s ^ 2 - a ^ 2 = (s - a) * (s + a) by ring]
    field_simp
    ring

/-- **The hyperbolic sine pair**: for `|Re a| < Re s`, the Laplace transform of
`t ↦ sinh (a t)` is `a / (s² - a²)`. -/
theorem hasLaplace_sinh (hs : |a.re| < s.re) :
    HasLaplace (fun t : ℝ ↦ sinh (a * t)) s (a / (s ^ 2 - a ^ 2)) := by
  obtain ⟨h₁, h₂, hn₁, hn₂⟩ := hasLaplace_cexp_mul_pm hs
  convert (h₁.fun_sub h₂).const_smul (2⁻¹ : ℂ) using 1
  · funext t
    rw [Pi.smul_apply, smul_eq_mul, neg_mul]
    linear_combination 2⁻¹ * two_sinh (a * t)
  · rw [smul_eq_mul, show s ^ 2 - a ^ 2 = (s - a) * (s + a) by ring]
    field_simp
    ring

/-- **The cosine pair**: for `|Im a| < Re s`, the Laplace transform of `t ↦ cos (a t)` is
`s / (s² + a²)`. -/
theorem hasLaplace_cos (hs : |a.im| < s.re) :
    HasLaplace (fun t : ℝ ↦ cos (a * t)) s (s / (s ^ 2 + a ^ 2)) := by
  have h := hasLaplace_cosh (a := I * a) (by simpa using hs)
  convert h using 1
  · funext t
    rw [mul_comm I, mul_right_comm, cosh_mul_I]
  · rw [mul_pow, I_sq, neg_one_mul, sub_neg_eq_add]

/-- **The sine pair**: for `|Im a| < Re s`, the Laplace transform of `t ↦ sin (a t)` is
`a / (s² + a²)`. -/
theorem hasLaplace_sin (hs : |a.im| < s.re) :
    HasLaplace (fun t : ℝ ↦ sin (a * t)) s (a / (s ^ 2 + a ^ 2)) := by
  have h := (hasLaplace_sinh (a := I * a) (by simpa using hs)).const_smul (-I)
  convert h using 1
  · funext t
    rw [Pi.smul_apply, smul_eq_mul, mul_comm I, mul_right_comm, sinh_mul_I]
    linear_combination sin (a * t) * I_sq
  · rw [smul_eq_mul, mul_pow, I_sq]
    linear_combination a / (s ^ 2 + a ^ 2) * I_sq

end TauCeti
