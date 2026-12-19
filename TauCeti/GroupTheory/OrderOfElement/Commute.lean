/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement

/-!
# Commuting with a coprime power

If `n` is prime to the order of `x`, then `x` is itself a power of `x ^ n`
(`exists_pow_eq_self_of_coprime`), so an element commutes with `x ^ n` exactly when it commutes
with `x`.

## Main results

* `TauCeti.commute_pow_right_iff_of_coprime`: `Commute g (x ^ n) ↔ Commute g x` when `n` is prime
  to the order of `x`.
-/

public section

namespace TauCeti

variable {G : Type*} [Monoid G]

/-- An element commutes with a power `x ^ n` of exponent prime to the order of `x` exactly when it
commutes with `x`. -/
@[to_additive /-- An element commutes with a multiple `n • x` with `n` prime to the order of `x`
exactly when it commutes with `x`. -/]
theorem commute_pow_right_iff_of_coprime {g x : G} {n : ℕ} (hn : n.Coprime (orderOf x)) :
    Commute g (x ^ n) ↔ Commute g x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pow_right n⟩
  obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime hn
  exact hk ▸ h.pow_right k

end TauCeti
