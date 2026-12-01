/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Aut

/-!
# Automorphisms of cyclic prime-power groups

`Nat.Prime.natCard_addEquiv_zmod_prime_pow_succ` counts additive automorphisms via
`ZMod.AddAutEquivUnits` and `Nat.totient_prime_pow_succ`.
-/

public section

namespace Nat.Prime

/-- For a prime `p`, the additive automorphisms of `ZMod (p ^ (n + 1))` number
`p ^ (n + 1) - p ^ n`. -/
theorem natCard_addEquiv_zmod_prime_pow_succ (p : ℕ) (hp : p.Prime) (n : ℕ) :
    Nat.card (ZMod (p ^ (n + 1)) ≃+ ZMod (p ^ (n + 1))) = p ^ (n + 1) - p ^ n := by
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hcard : Nat.card (ZMod (p ^ (n + 1)))ˣ = (p ^ (n + 1)).totient := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  calc
    Nat.card (ZMod (p ^ (n + 1)) ≃+ ZMod (p ^ (n + 1))) =
        Nat.card (ZMod (p ^ (n + 1)))ˣ :=
      Nat.card_congr ((ZMod.AddAutEquivUnits (p ^ (n + 1))).toEquiv.trans Additive.toMul)
    _ = (p ^ (n + 1)).totient := hcard
    _ = p ^ n * (p - 1) := Nat.totient_prime_pow_succ hp n
    _ = p ^ (n + 1) - p ^ n := by rw [Nat.mul_sub_left_distrib, mul_one, pow_succ]

end Nat.Prime
