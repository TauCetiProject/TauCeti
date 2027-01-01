/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.HalfInteger

/-!
# `₀F₁` at the half-integer parameter `1/2` with argument `w²/4`

The regularized function `₀F₁(; 1/2; w²/4) = ∑ₖ (w²/4)ᵏ / (k! Γ(k + 1/2))` is the hyperbolic
cosine up to the factor `Γ(1/2) = √π`: by `Γ(k + 1/2) = (2k)! √π / (4ᵏ k!)`, its `k`-th term is
`w^{2k} / ((2k)! √π)`.

## Main results

* `Complex.Gamma_one_half_mul_regularizedHGFun_sq_div_four`: `Γ(1/2) ₀F₁(; 1/2; w²/4) = cosh w`.
* `Complex.Gamma_one_half_mul_mul_regularizedHGFun_three_halves_sq_div_four`:
  `Γ(1/2) (w/2) ₀F₁(; 3/2; w²/4) = sinh w`.
-/

public section

open scoped Nat

namespace Complex

/-- `Γ(1/2) ₀F₁(; 1/2; w²/4) = cosh w`, for the regularized function `₀F₁(; b; z)` of
`Complex.regularizedHGFun 0 {b}`. -/
theorem Gamma_one_half_mul_regularizedHGFun_sq_div_four (w : ℂ) :
    Gamma (1 / 2) * regularizedHGFun 0 {1 / 2} (w ^ 2 / 4) = cosh w := by
  have hs := (hasSum_regularizedHGFun (a := 0) (b := {1 / 2}) (by simp) (w ^ 2 / 4)).mul_left
    (Gamma (1 / 2))
  refine hs.unique ?_
  convert w.hasSum_cosh using 1
  funext k
  rw [← mul_assoc, Gamma_one_half_mul_regularizedHGFunCoeff, Multiset.map_zero,
    Multiset.prod_zero, one_mul, div_pow, pow_mul]
  field_simp

/-- `Γ(1/2) (w/2) ₀F₁(; 3/2; w²/4) = sinh w`, for the regularized function `₀F₁(; b; z)` of
`Complex.regularizedHGFun 0 {b}`. -/
theorem Gamma_one_half_mul_mul_regularizedHGFun_three_halves_sq_div_four (w : ℂ) :
    Gamma (1 / 2) * (w / 2) * regularizedHGFun 0 {3 / 2} (w ^ 2 / 4) = sinh w := by
  have hs := (hasSum_regularizedHGFun (a := 0) (b := {3 / 2}) (by simp) (w ^ 2 / 4)).mul_left
    (Gamma (1 / 2) * (w / 2))
  refine hs.unique ?_
  convert w.hasSum_sinh using 1
  funext k
  have h : Gamma (1 / 2) * (w / 2) = w * Gamma (3 / 2) := by
    rw [Gamma_three_halves_eq_Gamma_one_half_div_two]
    ring
  rw [h, mul_assoc w, ← mul_assoc (Gamma _), Gamma_three_halves_mul_regularizedHGFunCoeff,
    Multiset.map_zero, Multiset.prod_zero, one_mul, div_pow, pow_succ w (2 * k), pow_mul]
  field_simp

end Complex
