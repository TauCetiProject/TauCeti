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
  have hP_ne : (P : ℚ) ≠ 0 := by
    intro hP
    rw [hP, zero_mul] at h
    have ht_ne : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
    exact ht_ne h.symm
  have hP : (0 : ℚ) < P := lt_of_le_of_ne (by exact_mod_cast Nat.zero_le P) (Ne.symm hP_ne)
  apply (div_le_iff₀ hP).2
  rw [mul_comm, h]
  exact_mod_cast ht

end TauCeti
