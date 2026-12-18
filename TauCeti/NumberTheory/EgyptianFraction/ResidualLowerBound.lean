/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Cast.Order.Ring

/-!
# Lower bounds from integral residuals

An ordered-field residual whose product with a natural denominator product is a positive natural
number is at least the reciprocal of that product.
-/

public section

namespace TauCeti

/-- If `P * q` is a positive natural number in an ordered field, then `q` is at least `1 / P`.
Positivity of `P` is derived from the hypotheses. -/
theorem one_div_le_of_pos_of_mul_eq_natCast {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (P t : ℕ) (q : K) (ht : 0 < t)
    (h : (P : K) * q = t) : (1 : K) / P ≤ q := by
  have hP : (0 : K) < P := Nat.cast_pos.2 <|
    Nat.pos_of_ne_zero <| by
      exact_mod_cast left_ne_zero_of_mul (h ▸ Nat.cast_ne_zero.2 ht.ne' : (P : K) * q ≠ 0)
  rw [one_div, inv_le_iff_one_le_mul₀' hP, h]
  exact Nat.one_le_cast.2 ht

end TauCeti
