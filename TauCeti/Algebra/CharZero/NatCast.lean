/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Invertible

/-!
# Characteristic zero from a natural cast that is neither zero nor a unit

In a ring without zero divisors of prime characteristic `q`, the cast of a natural number `n` is
zero when `q ∣ n` and a unit otherwise. So a ring without zero divisors in which some natural
number has a cast that is neither zero nor a unit has characteristic zero. For example, a domain
in which the cast of a prime `p` is a prime element, such as `ℤ_p` or the ring of integers of a
finite extension of `ℚ_p`, has characteristic zero.

## Main results

* `TauCeti.charZero_of_natCast_ne_zero_of_not_isUnit`: a ring without zero divisors in which
  some natural cast is neither zero nor a unit has characteristic zero.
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

end TauCeti
