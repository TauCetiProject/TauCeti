/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic

/-!
# Orders detected by homomorphisms to `ZMod n`

An element `g` of an additive monoid with `n • g = 0` has order dividing `n`. Its order is
exactly `n` as soon as some homomorphism to `ZMod n` sends `g` to `1`, because the order of the
image of `g` divides the order of `g`. For a group given by a presentation, such a homomorphism
is a table of values in `ZMod n` that satisfies the relations, so this gives lower bounds for the
orders of its elements.

## Main results

* `TauCeti.addOrderOf_eq_of_map_eq_one`: an element killed by `n` that some homomorphism sends to
  `1 : ZMod n` has order `n`.
-/

public section

namespace TauCeti

/-- An element `g` with `n • g = 0` that some homomorphism `φ` to `ZMod n` sends to `1` has order
`n`. -/
theorem addOrderOf_eq_of_map_eq_one {G : Type*} [AddMonoid G] {g : G} {n : ℕ} (hn : n • g = 0)
    (φ : G →+ ZMod n) (hφ : φ g = 1) : addOrderOf g = n :=
  Nat.dvd_antisymm (addOrderOf_dvd_of_nsmul_eq_zero hn)
    (ZMod.addOrderOf_one n ▸ hφ ▸ addOrderOf_map_dvd φ g)

end TauCeti
