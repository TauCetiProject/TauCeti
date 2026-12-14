/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.CharP.Defs

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Abel

/-!
# Translating an Artin–Schreier generator

In characteristic `p`, a root `y` of `X ^ p - X - u` translated by an element `w` of the base
field is a root of `X ^ p - X - (u - (w ^ p - w))`. Thus `u` and `u - (w ^ p - w)` define the
same Artin–Schreier extension. The underlying fact is that the Artin–Schreier map
`w ↦ w ^ p - w` is additive in characteristic exponent `p`
(`TauCeti.pow_sub_self_add_pow_sub_self`).

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 3.7.8.
-/

public section

namespace TauCeti

/-- Translating an Artin–Schreier generator `y` by `w ∈ F` translates the right-hand side of
`y ^ p - y = u` by `w ^ p - w`. -/
theorem sub_algebraMap_pow_sub_self_eq {F F' : Type*} [CommRing F] [Ring F']
    [Algebra F F'] (p : ℕ) [ExpChar F' p] (y : F') (w : F) :
    (y - algebraMap F F' w) ^ p - (y - algebraMap F F' w) =
      (y ^ p - y) - algebraMap F F' (w ^ p - w) := by
  rw [sub_pow_expChar_of_commute p (Algebra.commute_algebraMap_right w y), map_sub, map_pow]
  abel

/-- In characteristic exponent `p`, the Artin–Schreier map `w ↦ w ^ p - w` is additive. -/
theorem pow_sub_self_add_pow_sub_self {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p]
    (w w' : R) : (w ^ p - w) + (w' ^ p - w') = (w + w') ^ p - (w + w') := by
  rw [add_pow_expChar]
  abel

end TauCeti
