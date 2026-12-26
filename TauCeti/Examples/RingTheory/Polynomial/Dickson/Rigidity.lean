/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

import Mathlib.Algebra.CharP.Lemmas
import TauCeti.RingTheory.Polynomial.Dickson.Rigidity

/-!
# Examples for the rigidity of Dickson polynomials

For `n = 2` the equation `D_n(a X + b) + d = c D_n(X)` has solutions with `a ≠ ±1`: over `ℚ`,
`D_2(2 X) - 6 = 4 D_2(X)`. The hypothesis that `n` is nonzero in the ring is needed: over
`ZMod 7`, where `D_7(X) = X ^ 7`, the translation `D_7(X + 1) - 1 = D_7(X)` has `b = 1 ≠ 0`.
-/

open Polynomial TauCeti

/-- `D_2(2 X) - 6 = 4 D_2(X)` over `ℚ`, a solution with `a = 2 ≠ ±1`. -/
example : (dickson 1 (1 : ℚ) 2).comp (C 2 * X + C 0) + C (-6) = C 4 * dickson 1 (1 : ℚ) 2 :=
  (dickson_one_one_comp_add_C_eq_iff (by norm_num) (by norm_num) (by norm_num)).mpr
    ⟨rfl, by norm_num, Or.inl ⟨rfl, by norm_num⟩⟩

/-- `D_2(2 X) - 6 = 4 D_2(X)` computed directly: both sides are `4 X ^ 2 - 8`. -/
example : (dickson 1 (1 : ℚ) 2).comp (C 2 * X + C 0) + C (-6) = C 4 * dickson 1 (1 : ℚ) 2 := by
  simp only [dickson_two, C_1, one_mul, C_0, add_zero, sub_comp, X_pow_comp]
  rw [show (C 2 * X : ℚ[X]) ^ 2 = C 4 * X ^ 2 by rw [mul_pow, ← C_pow]; norm_num,
    show (C (-6) : ℚ[X]) = -C 6 by simp, show (C 4 : ℚ[X]) = 4 by rfl,
    show (C 6 : ℚ[X]) = 6 by rfl]
  norm_num
  ring

/-- Over `ZMod 7`, `D_7(X + 1) - 1 = D_7(X)`: the rigidity fails when `n` is zero in the ring. -/
example :
    (dickson 1 (1 : ZMod 7) 7).comp (C 1 * X + C 1) + C (-1) = C 1 * dickson 1 (1 : ZMod 7) 7 := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  rw [dickson_one_one_zmod_p, X_pow_comp, C_1, one_mul, one_mul, add_pow_char, one_pow, C_neg,
    C_1, add_neg_cancel_right]
