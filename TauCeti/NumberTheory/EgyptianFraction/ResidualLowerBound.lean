/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.EgyptianFraction
import Mathlib.Algebra.Order.Field.Basic

/-!
# Lower bounds from integral residuals

A rational residual whose product with a natural denominator product is a positive natural number
is at least the reciprocal of that product.
-/

public section

namespace TauCeti

/-- If `P * q` is a positive natural number, then `q` is at least `1 / P`. Positivity of `P` is
derived from the hypotheses. -/
theorem one_div_le_of_mul_eq_pos_nat (P t : ℕ) (q : ℚ) (ht : 0 < t)
    (h : (P : ℚ) * q = t) : (1 : ℚ) / P ≤ q := by
  have hP : (0 : ℚ) < P := Nat.cast_pos.2 <|
    Nat.pos_of_ne_zero <| by
      exact_mod_cast left_ne_zero_of_mul (h ▸ Nat.cast_ne_zero.2 ht.ne' : (P : ℚ) * q ≠ 0)
  rw [one_div, inv_le_iff_one_le_mul₀' hP, h]
  exact Nat.one_le_cast.2 ht

end TauCeti
