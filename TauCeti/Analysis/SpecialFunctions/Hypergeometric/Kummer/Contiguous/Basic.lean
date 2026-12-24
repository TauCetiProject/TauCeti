/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Shift

/-!
# Contiguous relations and derivative of the regularized Kummer function

Mathlib represents Olver's regularized confluent hypergeometric function
`𝐌(a, b, z) = ∑_{n ≥ 0} (a)ₙ zⁿ / (n! Γ(b + n))` as `Complex.regularizedHGFun {a} {b} z`.
Because `1 / Γ` is entire on `ℂ` (with Mathlib's convention `Γ(-n) = 0`), `𝐌(a, b, z)` is entire
in `z` for every pair of complex parameters `a` and `b`, including nonpositive integer values of
`b`.

This file establishes the derivative `∂𝐌(a, b, z)/∂z = a 𝐌(a + 1, b + 1, z)`, the contiguous
relations of `𝐌(a, b, z)` in `a` and `b`, and Kummer's differential equation, unconditionally for
all `a, b, z : ℂ`. In particular,
`regularizedHGFun_one_singleton_eq_inv_Gamma_add_mul`, `regularizedHGFun_singleton_sub_mul`, and
`regularizedHGFun_singleton_sub_mul_add_one_left` drive the three-term recurrence for the explicit
Kummer solution of the incomplete Gamma continued fraction (DLMF 8.9.1).

## Main results

* `Complex.hasSum_Gamma_mul_regularizedHGFun_singleton` — the series for `Γ(b) 𝐌(a, b, z)` away
  from the poles of `Γ(b)`.
* `Complex.regularizedHGFun_zero_singleton` — `𝐌(0, b, z) = (Γ b)⁻¹`.
* `Complex.hasDerivAt_regularizedHGFun_singleton`, `Complex.deriv_regularizedHGFun_singleton` —
  `∂𝐌(a, b, z)/∂z = a 𝐌(a + 1, b + 1, z)` (DLMF 13.3.15).
* `Complex.regularizedHGFun_one_singleton_eq_inv_Gamma_add_mul` —
  `𝐌(1, b, z) = (Γ b)⁻¹ + z 𝐌(1, b + 1, z)`, the one-parameter case of
  `Complex.regularizedHGFun_one_left_eq_inv_prod_add_mul`.
* `Complex.regularizedHGFun_add_one_singleton_sub` —
  `𝐌(a + 1, b, z) - 𝐌(a, b, z) = z 𝐌(a + 1, b + 1, z)` (DLMF 13.3.4).
* `Complex.regularizedHGFun_singleton_eq_sub_mul_add_mul` —
  `𝐌(a, b, z) = (b - a) 𝐌(a, b + 1, z) + a 𝐌(a + 1, b + 1, z)` (DLMF 13.3.3).
* `Complex.regularizedHGFun_singleton_sub_mul` —
  `𝐌(a, b, z) - b 𝐌(a, b + 1, z) = a z 𝐌(a + 1, b + 2, z)`.
* `Complex.regularizedHGFun_singleton_sub_mul_add_one_left` —
  `𝐌(a, b, z) - b 𝐌(a + 1, b + 1, z) = (a - b) z 𝐌(a + 1, b + 2, z)`.
* `Complex.regularizedHGFun_singleton_ode` — Kummer's equation
  `z w'' + (b - z) w' - a w = 0` for `w = 𝐌(a, b, ·)` (DLMF 13.2.1).
* `Complex.exp_neg_mul_regularizedHGFun_singleton_ode` — Kummer's equation with an exponential
  factor: `u(x) = e^{−cx} 𝐌(a, b, 2cx)` satisfies `x u'' + b u' + (c (b − 2a) − c² x) u = 0`.

## References

* *NIST Digital Library of Mathematical Functions*, [§13.2](https://dlmf.nist.gov/13.2) and
  [§13.3](https://dlmf.nist.gov/13.3).
-/

public section

noncomputable section

open Polynomial
open scoped Nat

namespace Complex

/-- The coefficients of the regularized Kummer series `𝐌(a, b, z) = regularizedHGFun {a} {b} z`
are `(a)ₙ / (n! Γ(b + n))`. -/
theorem regularizedHGFunCoeff_singleton (a b : ℂ) (n : ℕ) :
    regularizedHGFunCoeff {a} {b} n = (ascPochhammer ℂ n).eval a / (n ! * Gamma (b + n)) := by
  simp [regularizedHGFunCoeff]

/-- Kummer's series for `Γ(b) 𝐌(a, b, z)` when `b` is not a nonpositive integer. -/
theorem hasSum_Gamma_mul_regularizedHGFun_singleton (a z : ℂ) {b : ℂ}
    (hb : ∀ k : ℕ, b ≠ -k) :
    HasSum (fun s : ℕ =>
      (ascPochhammer ℂ s).eval a / ((ascPochhammer ℂ s).eval b * (s ! : ℂ)) * z ^ s)
      (Gamma b * regularizedHGFun {a} {b} z) := by
  refine ((hasSum_regularizedHGFun (a := {a}) (b := {b}) (by simp) z).mul_left
    (Gamma b)).congr_fun fun s => ?_
  have hΓ := Gamma_ne_zero hb
  have h := inv_Gamma_eq_ascPochhammer_eval_mul_inv_Gamma_add_natCast b s
  have hp := left_ne_zero_of_mul (h ▸ inv_ne_zero hΓ :
    (ascPochhammer ℂ s).eval b * (Gamma (b + s))⁻¹ ≠ 0)
  have h' : (Gamma (b + s))⁻¹ = (Gamma b)⁻¹ / (ascPochhammer ℂ s).eval b := by
    rw [h, mul_div_cancel_left₀ _ hp]
  symm
  rw [regularizedHGFunCoeff_singleton, div_eq_mul_inv _ (_ * _), mul_inv, h']
  field_simp

/-- The constant term of the regularized Kummer series `𝐌(a, b, z)` is `(Γ b)⁻¹`. -/
@[simp]
theorem regularizedHGFunCoeff_singleton_zero (a b : ℂ) :
    regularizedHGFunCoeff {a} {b} 0 = (Gamma b)⁻¹ := by
  simp [regularizedHGFunCoeff]

/-- At the upper parameter `0` the Kummer series terminates after its constant term:
`𝐌(0, b, z) = (Γ b)⁻¹` for all `b` and `z`. -/
@[simp]
theorem regularizedHGFun_zero_singleton (b z : ℂ) : regularizedHGFun {0} {b} z = (Gamma b)⁻¹ := by
  rw [regularizedHGFun_of_zero_mem (Multiset.mem_singleton_self 0), Multiset.map_singleton,
    Multiset.prod_singleton]

/-- The derivative of the regularized Kummer function in its argument (DLMF 13.3.15):
`∂𝐌(a, b, z)/∂z = a 𝐌(a + 1, b + 1, z)`, valid for all complex `a`, `b`, and `z`. -/
theorem hasDerivAt_regularizedHGFun_singleton (a b z : ℂ) :
    HasDerivAt (regularizedHGFun {a} {b}) (a * regularizedHGFun {a + 1} {b + 1} z) z := by
  simpa using hasDerivAt_regularizedHGFun (a := {a}) (b := {b}) (z := z)
    (by simp [radius_regularizedHGFunSeries_eq_top])

/-- The derivative of `𝐌(a, b, ·)` as a function: `deriv (𝐌(a, b, ·)) = a 𝐌(a + 1, b + 1, ·)`. -/
@[simp]
theorem deriv_regularizedHGFun_singleton (a b : ℂ) :
    deriv (regularizedHGFun {a} {b}) = fun z => a * regularizedHGFun {a + 1} {b + 1} z :=
  funext fun z => (hasDerivAt_regularizedHGFun_singleton a b z).deriv

/-- Contiguous relation incrementing the upper parameter of `𝐌` (DLMF 13.3.4):
`𝐌(a + 1, b, z) - 𝐌(a, b, z) = z 𝐌(a + 1, b + 1, z)`, for all `a, b, z : ℂ`. -/
theorem regularizedHGFun_add_one_singleton_sub (a b z : ℂ) :
    regularizedHGFun {a + 1} {b} z - regularizedHGFun {a} {b} z =
      z * regularizedHGFun {a + 1} {b + 1} z := by
  have h := (hasSum_regularizedHGFun (by simp) z).unique <|
    hasSum_regularizedHGFunCoeff_shift_top (a₀ := a) (b₀ := b) (a := 0) (b := 0)
      (hasSum_regularizedHGFun (by simp) z) (hasSum_regularizedHGFun (by simp) z)
  simp only [Multiset.map_zero, Multiset.prod_zero, mul_one] at h
  linear_combination -h

/-- Shifting the lower parameter in `𝐌(1, b, z) = ∑ zⁿ / Γ(b + n)` splits off the constant term:
`𝐌(1, b, z) = (Γ b)⁻¹ + z 𝐌(1, b + 1, z)`, for all `b, z : ℂ`. -/
theorem regularizedHGFun_one_singleton_eq_inv_Gamma_add_mul (b z : ℂ) :
    regularizedHGFun {1} {b} z = (Gamma b)⁻¹ + z * regularizedHGFun {1} {b + 1} z := by
  simpa using regularizedHGFun_one_left_eq_inv_prod_add_mul (b := {b}) (by simp) z

/-- Three-term parameter relation of `𝐌` with no `z` factor (DLMF 13.3.3):
`𝐌(a, b, z) = (b - a) 𝐌(a, b + 1, z) + a 𝐌(a + 1, b + 1, z)`, for all `a, b, z : ℂ`. -/
theorem regularizedHGFun_singleton_eq_sub_mul_add_mul (a b z : ℂ) :
    regularizedHGFun {a} {b} z =
      (b - a) * regularizedHGFun {a} {b + 1} z + a * regularizedHGFun {a + 1} {b + 1} z :=
  (hasSum_regularizedHGFun (by simp) z).unique <|
    hasSum_regularizedHGFunCoeff_shift_bottom (a := 0) (b := 0)
      (hasSum_regularizedHGFun (by simp) z) (hasSum_regularizedHGFun (by simp) z)

/-- Contiguous relation combining `𝐌(a, b, z)` and `𝐌(a, b + 1, z)`:
`𝐌(a, b, z) - b 𝐌(a, b + 1, z) = a z 𝐌(a + 1, b + 2, z)`, for all `a, b, z : ℂ`. -/
theorem regularizedHGFun_singleton_sub_mul (a b z : ℂ) :
    regularizedHGFun {a} {b} z - b * regularizedHGFun {a} {b + 1} z =
      a * z * regularizedHGFun {a + 1} {b + 2} z := by
  have h1 := regularizedHGFun_add_one_singleton_sub a (b + 1) z
  have h2 := regularizedHGFun_singleton_eq_sub_mul_add_mul a b z
  rw [show b + 1 + 1 = b + 2 by ring] at h1
  linear_combination h2 + a * h1

/-- Contiguous relation combining `𝐌(a, b, z)` and `𝐌(a + 1, b + 1, z)`:
`𝐌(a, b, z) - b 𝐌(a + 1, b + 1, z) = (a - b) z 𝐌(a + 1, b + 2, z)`, for all `a, b, z : ℂ`. -/
theorem regularizedHGFun_singleton_sub_mul_add_one_left (a b z : ℂ) :
    regularizedHGFun {a} {b} z - b * regularizedHGFun {a + 1} {b + 1} z =
      (a - b) * z * regularizedHGFun {a + 1} {b + 2} z := by
  have h1 := regularizedHGFun_add_one_singleton_sub a (b + 1) z
  have h2 := regularizedHGFun_singleton_sub_mul a b z
  have hb : b + 1 + 1 = b + 2 := by ring
  rw [hb] at h1
  linear_combination h2 - b * h1

/-- **Kummer's equation** (DLMF 13.2.1): `w = 𝐌(a, b, ·)` satisfies
`z w''(z) + (b - z) w'(z) - a w(z) = 0`, for all `a, b, z : ℂ`. -/
theorem regularizedHGFun_singleton_ode (a b z : ℂ) :
    z * deriv^[2] (regularizedHGFun {a} {b}) z + (b - z) * deriv (regularizedHGFun {a} {b}) z -
      a * regularizedHGFun {a} {b} z = 0 := by
  have h2 : deriv^[2] (regularizedHGFun {a} {b}) z =
      a * ((a + 1) * regularizedHGFun {a + 1 + 1} {b + 1 + 1} z) := by
    rw [Function.iterate_succ_apply', Function.iterate_one, deriv_regularizedHGFun_singleton]
    exact ((hasDerivAt_regularizedHGFun_singleton (a + 1) (b + 1) z).const_mul a).deriv
  have h1 := regularizedHGFun_singleton_sub_mul (a + 1) b z
  have h3 := regularizedHGFun_add_one_singleton_sub a b z
  have hb : b + 1 + 1 = b + 2 := by ring
  rw [h2, deriv_regularizedHGFun_singleton, hb]
  linear_combination (-a) * h1 + a * h3

/-- **Kummer's equation with an exponential factor**: for all `a, b, c : ℂ`, the function
`u(x) = e^{−cx} 𝐌(a, b, 2cx)` satisfies `x u''(x) + b u'(x) + (c (b − 2a) − c² x) u(x) = 0`
at every complex `x`. It is `2c e^{−cx}` times Kummer's equation at `2cx`. -/
theorem exp_neg_mul_regularizedHGFun_singleton_ode (a b c x : ℂ) :
    x * deriv (deriv fun y ↦ cexp (-c * y) * regularizedHGFun {a} {b} (2 * c * y)) x +
        b * deriv (fun y ↦ cexp (-c * y) * regularizedHGFun {a} {b} (2 * c * y)) x +
      (c * (b - 2 * a) - c ^ 2 * x) * (cexp (-c * x) * regularizedHGFun {a} {b} (2 * c * x)) =
      0 := by
  set M := regularizedHGFun {a} {b}
  set M₁ := regularizedHGFun {a + 1} {b + 1}
  set M₂ := regularizedHGFun {a + 1 + 1} {b + 1 + 1}
  -- `y ↦ e^{−cy} g(2cy)` has derivative `c e^{−cy} (2 g'(2cy) − g(2cy))`
  have hE {g g' : ℂ → ℂ} (hg : ∀ y, HasDerivAt g (g' y) y) (y : ℂ) :
      HasDerivAt (fun y ↦ cexp (-c * y) * g (2 * c * y))
        (c * (cexp (-c * y) * (2 * g' (2 * c * y) - g (2 * c * y)))) y :=
    (hg (2 * c * y)).cexp_neg_mul_comp_const_mul.congr_deriv (by ring)
  have hM : ∀ y, HasDerivAt M (a * M₁ y) y := hasDerivAt_regularizedHGFun_singleton a b
  have hG : ∀ y, HasDerivAt (fun y ↦ 2 * (a * M₁ y) - M y)
      (2 * (a * ((a + 1) * M₂ y)) - a * M₁ y) y := fun y ↦
    (((hasDerivAt_regularizedHGFun_singleton (a + 1) (b + 1) y).const_mul a).const_mul 2).sub
      (hM y)
  have hu' : deriv (fun y ↦ cexp (-c * y) * M (2 * c * y)) =
      fun y ↦ c * (cexp (-c * y) * (2 * (a * M₁ (2 * c * y)) - M (2 * c * y))) :=
    funext fun y ↦ (hE hM y).deriv
  have hu'' := ((hE hG x).const_mul c).deriv
  -- Kummer's equation at `2cx`
  have hK := regularizedHGFun_singleton_ode a b (2 * c * x)
  rw [Function.iterate_succ_apply', Function.iterate_one, deriv_regularizedHGFun_singleton,
    ((hasDerivAt_regularizedHGFun_singleton (a + 1) (b + 1) _).const_mul a).deriv] at hK
  rw [hu', hu'']
  linear_combination (2 * c * cexp (-c * x)) * hK

end Complex
