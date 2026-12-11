/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# Derivatives of integer powers and reciprocal powers

This file extends `Mathlib.Analysis.Calculus.Deriv.ZPow` with the derivative rule
`HasDerivAt.const_div_pow` for `y ↦ c / f y ^ m`, giving derivative
`-(m : 𝕜) * c * f' / f x ^ (m + 1)` whenever `f` has derivative `f'` at `x` and `f x ≠ 0`, and
with the derivative `TauCeti.hasDerivAt_neg_zpow` of `y ↦ (-y) ^ m`, which is
`-(m * (-x) ^ (m - 1))` under the hypothesis of Mathlib's `hasDerivAt_zpow`.
-/

public section

/-- If `f` has derivative `f'` at `x` and `f x ≠ 0`, then `y ↦ c / f y ^ m` has derivative
`-(m : 𝕜) * c * f' / f x ^ (m + 1)` at `x`. -/
theorem HasDerivAt.const_div_pow {𝕜' 𝕜 : Type*} [NontriviallyNormedField 𝕜']
    [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜' 𝕜] {f : 𝕜' → 𝕜} {f' : 𝕜} {x : 𝕜'}
    (hf : HasDerivAt f f' x) (hfx : f x ≠ 0) (c : 𝕜) (m : ℕ) :
    HasDerivAt (fun y ↦ c / f y ^ m) (-(m : 𝕜) * c * f' / f x ^ (m + 1)) x := by
  have hz := ((hasDerivAt_zpow (-(m : ℤ)) (f x) (Or.inl hfx)).scomp x hf).const_mul c
  refine (hz.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · simp [zpow_neg, zpow_natCast, div_eq_mul_inv]
  · have hexp : -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) := by omega
    rw [hexp, smul_eq_mul, zpow_neg, zpow_natCast]
    simp only [Int.cast_neg, Int.cast_natCast]
    ring

namespace TauCeti

/-- The derivative of `y ↦ (-y) ^ m` at `x` is `-(m * (-x) ^ (m - 1))`, when `x ≠ 0` or `0 ≤ m`. -/
theorem hasDerivAt_neg_zpow {𝕜 : Type*} [NontriviallyNormedField 𝕜] (m : ℤ) {x : 𝕜}
    (h : x ≠ 0 ∨ 0 ≤ m) : HasDerivAt (fun y : 𝕜 ↦ (-y) ^ m) (-(m * (-x) ^ (m - 1))) x := by
  have hd := (hasDerivAt_zpow m (-x) (h.imp_left neg_ne_zero.mpr)).comp x (hasDerivAt_neg x)
  rwa [mul_neg_one] at hd

end TauCeti
