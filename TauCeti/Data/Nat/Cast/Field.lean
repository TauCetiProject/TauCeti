/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Cast.Field
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Natural casts and division

For an odd natural number `n`, the natural number `(n - 1)/2` (truncated subtraction and floor
division) is exact, so its cast into a division ring in which `2 ≠ 0` is `((n : K) - 1)/2`. For
instance, `(q - 1)/2` is the degree of the Paley graph of a field with `q` elements.

If a quotient of two natural numbers is a power `q ^ k`, for an integer `k`, the numerator is
`q ^ k` times the denominator in every semiring in which `q` is a unit.

The same arithmetic of odd natural numbers gives the lower-parameter exclusion used in
Clausen's formula and the cubic transformations of the Gauss hypergeometric function.

## Main results

* `Nat.cast_sub_one_div_two`: for odd `n`, `(((n - 1)/2 : ℕ) : K) = ((n : K) - 1)/2`.
* `Nat.cast_eq_zpow_mul_of_div_eq_zpow`: if `a / b = q ^ k`, then `a = u ^ k * b` in every semiring
  with a unit `u = q`.
* `TauCeti.natCast_ne_neg_add_add_half` shows that if `2a + 2b` avoids the nonpositive integers,
  then so does `a + b + 1/2`.
-/

public section

namespace Nat

/-- For an odd natural number `n` and a division ring `K` in which `2 ≠ 0`, the cast of the
natural number `(n - 1)/2` is `((n : K) - 1)/2`. -/
theorem cast_sub_one_div_two {K : Type*} [DivisionRing K] [NeZero (2 : K)] {n : ℕ}
    (hn : n % 2 = 1) : (((n - 1) / 2 : ℕ) : K) = ((n : K) - 1) / 2 := by
  rw [Nat.cast_div (by omega) (by exact_mod_cast two_ne_zero), Nat.cast_sub (by omega),
    Nat.cast_one, Nat.cast_ofNat]

/-- If the quotient `a / b` of natural numbers is the integer power `q ^ k` in a semifield of
characteristic zero, such as `ℚ≥0`, then `a = u ^ k * b` in every semiring with a unit `u = q`. -/
theorem cast_eq_zpow_mul_of_div_eq_zpow {K : Type*} [Semifield K] [CharZero K] {a b q : ℕ} {k : ℤ}
    (h : (a / b : K) = (q : K) ^ k) {R : Type*} [Semiring R] {u : Rˣ} (hu : (u : R) = q) :
    (a : R) = ((u ^ k : Rˣ) : R) * b := by
  -- If `q = 0` is a unit in `R`, then `R` is trivial.
  rcases eq_or_ne q 0 with rfl | hq
  · have : Subsingleton R := subsingleton_of_zero_eq_one <| by
      rw [← u.mul_inv, hu, Nat.cast_zero, zero_mul]
    exact Subsingleton.elim _ _
  have hq' : (q : K) ≠ 0 := Nat.cast_ne_zero.2 hq
  have hb : (b : K) ≠ 0 := fun hb ↦ zpow_ne_zero k hq' (by rw [← h, hb, div_zero])
  rw [div_eq_iff hb] at h
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · have h' : a = q ^ n * b := by exact_mod_cast h
    simp [h', hu]
  · rw [zpow_neg, zpow_natCast, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero n hq')] at h
    have h' : q ^ n * a = b := by exact_mod_cast h
    rw [← h', Nat.cast_mul, Nat.cast_pow, ← hu, zpow_neg, zpow_natCast, ← Units.val_pow_eq_pow_val,
      Units.inv_mul_cancel_left]

end Nat

namespace TauCeti

/-- If `2a + 2b` is not a nonpositive integer, neither is `a + b + 1/2`: an equation
`k = -(a + b + 1/2)` would give `2k + 1 = -(2a + 2b)`. -/
theorem natCast_ne_neg_add_add_half {K : Type*} [Field K] [CharZero K] {a b : K}
    (hab : ∀ k : ℕ, (k : K) ≠ -(2 * a + 2 * b)) (k : ℕ) : (k : K) ≠ -(a + b + 1 / 2) := fun h ↦
  hab (2 * k + 1) (by push_cast; linear_combination 2 * h)

end TauCeti
