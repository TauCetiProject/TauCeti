/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Invertible

/-!
# Natural casts and characteristic zero

In a ring without zero divisors of prime characteristic `q`, the cast of a natural number `n` is
zero when `q ∣ n` and a unit otherwise. So a ring without zero divisors in which some natural
number has a cast that is neither zero nor a unit has characteristic zero. For example, `ℤ_p`
and the ring of integers of any finite extension of `ℚ_p` have characteristic zero, since in each
of them the cast of `p` is nonzero and not a unit.

Similarly, a ring in which some element `α` has all its multiples `n α` with `n > 0` nonzero has
characteristic zero.

Conversely, in characteristic zero a natural number `c ≠ 0, 1` has nonzero cast, so its roots are
nonzero.

## Main results

* `TauCeti.charZero_of_natCast_ne_zero_of_not_isUnit`: a ring without zero divisors in which
  some natural cast is neither zero nor a unit has characteristic zero.
* `TauCeti.charZero_of_forall_natCast_mul_ne_zero`: a ring with an element `α` such that
  `n α ≠ 0` for every natural number `n > 0` has characteristic zero.
* `TauCeti.ne_zero_of_pow_eq_natCast`: in characteristic zero, an element with a power equal to a
  natural number `c ≠ 0, 1` is nonzero.
-/

public section

namespace TauCeti

/-- A ring without zero divisors in which the cast of some natural number is neither zero nor a
unit has characteristic zero. -/
theorem charZero_of_natCast_ne_zero_of_not_isUnit {R : Type*} [Ring R] [NoZeroDivisors R]
    {n : ℕ} (h0 : (n : R) ≠ 0) (hu : ¬IsUnit (n : R)) : CharZero R := by
  have : Nontrivial R := nontrivial_of_ne _ _ h0
  obtain ⟨q, _⟩ := CharP.exists R
  rcases CharP.char_is_prime_or_zero R q with hq | rfl
  · exact absurd ((CharP.cast_eq_zero_iff R q n).mpr
      (not_not.mp ((CharP.isUnit_natCast_iff hq).not.mp hu))) h0
  · exact CharP.charP_to_charZero R

/-- A ring with an element `α` such that `n α ≠ 0` for every natural number `n > 0` has
characteristic zero. -/
theorem charZero_of_forall_natCast_mul_ne_zero {R : Type*} [NonAssocRing R] {α : R}
    (h : ∀ n : ℕ, 0 < n → (n : R) * α ≠ 0) : CharZero R :=
  charZero_of_inj_zero fun n hn ↦ by_contra fun hn0 ↦
    h n (Nat.pos_of_ne_zero hn0) (by rw [hn, zero_mul])

/-- In characteristic zero, an element with a power equal to a natural number `c` other than `0`
and `1` is nonzero. The exponent may be any natural number, as `x ^ 0 = 1`. -/
theorem ne_zero_of_pow_eq_natCast {R : Type*} [Semiring R] [CharZero R] {x : R} {n c : ℕ}
    (hx : x ^ n = c) (h0 : c ≠ 0) (h1 : c ≠ 1) : x ≠ 0 := by
  rintro rfl
  rcases eq_or_ne n 0 with rfl | hn
  · exact h1 (Nat.cast_eq_one.mp (by rw [← hx, pow_zero]))
  · exact h0 (Nat.cast_eq_zero.mp (by rw [← hx, zero_pow hn]))

end TauCeti
