/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Bounds on root exponents in a free group

The cyclically reduced part of a nonidentity word has positive length. Consequently,
the exponent of any positive power representing a nonidentity element is bounded by
the length of that element's reduced word.

The length calculation is in `TauCeti.GroupTheory.FreeGroup.CyclicallyReduced`.
-/

public section

namespace FreeGroup

variable {α : Type*}

section

variable [DecidableEq α]

/-- The exponent of a power representing a nonidentity element cannot exceed its
reduced-word length. -/
@[to_additive]
theorem le_norm_of_pow_eq {x y : FreeGroup α} {n : ℕ}
    (hx : x ≠ 1) (hpow : y ^ n = x) : n ≤ norm x := by
  have hy : y ≠ 1 := by
    rintro rfl
    exact hx (by simpa using hpow.symm)
  exact hpow ▸ le_norm_pow hy n

end

end FreeGroup
