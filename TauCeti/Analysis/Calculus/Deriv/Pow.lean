/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Derivatives of normalised monomials

The normalised monomial `y ↦ y ^ (j + 1) / (j + 1)!` has derivative `x ^ j / j!` at `x` over
any nontrivially normed field of characteristic zero (`TauCeti.hasDerivAt_pow_succ_div_factorial`).
-/

public section

open scoped Nat

namespace TauCeti

/-- The derivative of `y ↦ y ^ (j + 1) / (j + 1)!` at `x` is `x ^ j / j!`. -/
theorem hasDerivAt_pow_succ_div_factorial {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (j : ℕ) (x : 𝕜) :
    HasDerivAt (fun y : 𝕜 ↦ y ^ (j + 1) / ((j + 1)! : 𝕜)) (x ^ j / (j ! : 𝕜)) x := by
  refine ((hasDerivAt_pow (j + 1) x).div_const _).congr_deriv ?_
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr j.succ_ne_zero)]

end TauCeti
