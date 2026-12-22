/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Clearing denominators in Legendre's equation

The equation `x² = a y² + b z²` with integer coefficients `a`, `b` is homogeneous, so a rational
solution other than `0` scales to an integer one: multiply through by the product of the three
denominators (`TauCeti.exists_int_sq_eq_mul_sq_add_mul_sq_of_rat`).

## Main results

* `TauCeti.exists_int_sq_eq_mul_sq_add_mul_sq_of_rat`: a nonzero rational solution of
  `x² = a y² + b z²` gives a nonzero integer solution.
-/

public section

namespace TauCeti

/-- Multiplying `q` by the denominators of `q`, `r` and `s` gives the integer
`q.num * r.den * s.den`. -/
private theorem intCast_num_mul_den_mul_den (q r s : ℚ) :
    ((q.num * r.den * s.den : ℤ) : ℚ) = q * (q.den * r.den * s.den) := by
  push_cast [← Rat.mul_den_eq_num]
  ring

/-- A rational solution of `x² = a y² + b z²`, not all zero, scales to an integer one. -/
theorem exists_int_sq_eq_mul_sq_add_mul_sq_of_rat {a b : ℤ}
    (h : ∃ x y z : ℚ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧ x ^ 2 = a * y ^ 2 + b * z ^ 2) :
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧ x ^ 2 = a * y ^ 2 + b * z ^ 2 := by
  obtain ⟨x, y, z, hne, hxyz⟩ := h
  -- Multiply through by the product of the three denominators.
  refine ⟨x.num * y.den * z.den, y.num * x.den * z.den, z.num * x.den * y.den, ?_, ?_⟩
  · simpa [Rat.num_eq_zero, Rat.den_ne_zero] using hne
  · have : ((x.num * y.den * z.den : ℤ) : ℚ) ^ 2 =
        a * ((y.num * x.den * z.den : ℤ) : ℚ) ^ 2 + b * ((z.num * x.den * y.den : ℤ) : ℚ) ^ 2 := by
      rw [intCast_num_mul_den_mul_den, intCast_num_mul_den_mul_den,
        intCast_num_mul_den_mul_den]
      linear_combination ((x.den : ℚ) * y.den * z.den) ^ 2 * hxyz
    exact_mod_cast this

end TauCeti
