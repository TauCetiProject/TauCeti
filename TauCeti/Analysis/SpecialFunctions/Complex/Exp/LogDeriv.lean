/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The logarithmic derivative of a complex exponential

The logarithmic derivative of `x ↦ exp (L x)` is `deriv L`, and multiplying a function `g` by
`exp ∘ L` adds `deriv L` to its logarithmic derivative wherever `g` is nonzero. This is the shape
in which an exponential factor `exp (a + b z)` enters a Weierstrass or Hadamard factorization.
The variable ranges over any nontrivially normed field `𝕜` over which `ℂ` is a normed algebra.
For a complex variable, the logarithmic derivative of `z ↦ 1 - exp (2 π i (x z + y))` is a term
`-2 π i x e / (1 - e)` of a Lambert series.

## Main results

* `TauCeti.logDeriv_cexp`: `logDeriv (fun x ↦ exp (L x)) x = deriv L x`.
* `TauCeti.logDeriv_mul_cexp`: `logDeriv (fun x ↦ g x * exp (L x)) x = logDeriv g x + deriv L x`.
* `TauCeti.logDeriv_cexp_mul`: `logDeriv (fun x ↦ exp (L x) * g x) x = deriv L x + logDeriv g x`.
* `Complex.logDeriv_one_sub_exp_two_pi_mul_I_mul_add`: the logarithmic derivative of
  `z ↦ 1 - exp (2 π i (x z + y))` is `-2 π i x exp (2 π i (x z + y)) / (1 - exp (2 π i (x z + y)))`.
-/

public section

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {g L : 𝕜 → ℂ} {x : 𝕜}

/-- The logarithmic derivative of `exp ∘ L` is the derivative of `L`. -/
theorem logDeriv_cexp (hL : DifferentiableAt 𝕜 L x) :
    logDeriv (fun y ↦ Complex.exp (L y)) x = deriv L x := by
  rw [logDeriv_apply, deriv_cexp hL, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

/-- Multiplying by `exp ∘ L` adds the derivative of `L` to the logarithmic derivative. -/
theorem logDeriv_mul_cexp (hgx : g x ≠ 0) (hg : DifferentiableAt 𝕜 g x)
    (hL : DifferentiableAt 𝕜 L x) :
    logDeriv (fun y ↦ g y * Complex.exp (L y)) x = logDeriv g x + deriv L x := by
  rw [logDeriv_fun_mul x hgx (Complex.exp_ne_zero _) hg hL.cexp, logDeriv_cexp hL]

/-- Multiplying by `exp ∘ L` on the left adds the derivative of `L` to the logarithmic
derivative. -/
theorem logDeriv_cexp_mul (hgx : g x ≠ 0) (hg : DifferentiableAt 𝕜 g x)
    (hL : DifferentiableAt 𝕜 L x) :
    logDeriv (fun y ↦ Complex.exp (L y) * g y) x = deriv L x + logDeriv g x := by
  rw [logDeriv_fun_mul x (Complex.exp_ne_zero _) hgx hL.cexp hg, logDeriv_cexp hL]

end TauCeti

namespace Complex

open Real

/-- The logarithmic derivative of `z ↦ 1 - exp (2 π i (x z + y))` is
`-2 π i x exp (2 π i (x z + y)) / (1 - exp (2 π i (x z + y)))`, for all complex `x`, `y` and
`τ`. -/
theorem logDeriv_one_sub_exp_two_pi_mul_I_mul_add (x y τ : ℂ) :
    logDeriv (fun z ↦ 1 - cexp (2 * π * I * (x * z + y))) τ =
      -(2 * π * I) * (x * cexp (2 * π * I * (x * τ + y)) /
        (1 - cexp (2 * π * I * (x * τ + y)))) := by
  rw [logDeriv_apply, ((((((hasDerivAt_id' τ).const_mul x).add_const y).const_mul
    (2 * π * I)).cexp).const_sub 1).deriv]
  ring

end Complex
