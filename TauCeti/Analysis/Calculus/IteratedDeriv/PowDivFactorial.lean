/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Iterated derivatives of normalised monomials

The normalised monomials `x ↦ xⁿ / n!` are the terms of exponential-type power series. This file
records how iterated derivatives act on them:

* `TauCeti.iteratedDeriv_pow_add_div_factorial`: the `m`-th derivative of
  `y ↦ yⁿ⁺ᵐ / (n + m)!` is `y ↦ yⁿ / n!`;
* `TauCeti.norm_iteratedDeriv_pow_div_factorial_le`: on the ball `‖y‖ ≤ R` with `1 ≤ R`, the
  `l`-th derivative of `y ↦ yⁿ / n!` is bounded by `(n + 1)ˡ Rⁿ / n!`, the bound used to
  differentiate power series termwise.
-/

public section

namespace TauCeti

open Nat

/-- The `m`-th derivative of the normalised monomial `y ↦ yⁿ⁺ᵐ / (n + m)!` is `y ↦ yⁿ / n!`. -/
theorem iteratedDeriv_pow_add_div_factorial {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (m n : ℕ) (x : 𝕜) :
    iteratedDeriv m (fun y : 𝕜 => y ^ (n + m) / (n + m)!) x = x ^ n / n ! := by
  have h := Nat.factorial_mul_descFactorial (Nat.le_add_left m n)
  rw [Nat.add_sub_cancel] at h
  rw [iteratedDeriv_div_const, iteratedDeriv_pow, Nat.add_sub_cancel, ← h]
  push_cast
  field_simp

/-- On the ball `‖y‖ ≤ R` with `1 ≤ R`, the `l`-th derivative of the normalised monomial
`x ↦ xⁿ / n!` has norm at most `(n + 1)ˡ Rⁿ / n!`. -/
theorem norm_iteratedDeriv_pow_div_factorial_le {𝕜 : Type*} [RCLike 𝕜] (l n : ℕ) {R : ℝ}
    {y : 𝕜} (hR : 1 ≤ R) (hy : ‖y‖ ≤ R) :
    ‖iteratedDeriv l (fun x : 𝕜 => x ^ n / n !) y‖ ≤ ((n : ℝ) + 1) ^ l * R ^ n / n ! := by
  rw [iteratedDeriv_div_const, iteratedDeriv_pow, norm_div, norm_mul, RCLike.norm_natCast,
    norm_pow, RCLike.norm_natCast]
  gcongr
  · exact_mod_cast (Nat.descFactorial_le_pow n l).trans (Nat.pow_le_pow_left n.le_succ l)
  · calc ‖y‖ ^ (n - l) ≤ R ^ (n - l) := pow_le_pow_left₀ (norm_nonneg y) hy _
      _ ≤ R ^ n := pow_le_pow_right₀ hR (Nat.sub_le n l)

end TauCeti
