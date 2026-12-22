/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.FieldTheory.Perfect

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Abel
import TauCeti.RingTheory.Perfect.Basic

/-!
# Translating an Artin–Schreier generator

In characteristic `p`, a root `y` of `X ^ p - X - u` translated by an element `w` of the base
field is a root of `X ^ p - X - (u - (w ^ p - w))`. Thus `u` and `u - (w ^ p - w)` define the
same Artin–Schreier extension. The underlying fact is that the Artin–Schreier map
`w ↦ w ^ p - w` is additive in characteristic exponent `p`
(`TauCeti.pow_sub_self_add_pow_sub_self`).

Surjectivity of the Artin–Schreier map constrains the ring: for `p = 1` the map is zero, so it is
surjective only on the zero ring (`TauCeti.subsingleton_of_surjective_pow_one_sub_self`), and a
perfect ring on which it is surjective is reduced (`TauCeti.isReduced_of_surjective_pow_sub_self`).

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

/-- For `p = 1` the Artin–Schreier map `a ↦ a ^ 1 - a` is zero, so it is surjective only on the
zero ring. -/
theorem subsingleton_of_surjective_pow_one_sub_self {R : Type*} [Ring R]
    (hR : Function.Surjective fun a : R ↦ a ^ 1 - a) : Subsingleton R :=
  ⟨fun a b ↦ by
    obtain ⟨c, rfl⟩ := hR a
    obtain ⟨d, rfl⟩ := hR b
    simp⟩

/-- A perfect ring of characteristic exponent `p` on which the Artin–Schreier map `a ↦ a ^ p - a`
is surjective is reduced: for `p` prime every perfect ring is reduced
(`TauCeti.isReduced_of_perfectRing`), and for `p = 1` the ring is zero
(`TauCeti.subsingleton_of_surjective_pow_one_sub_self`). -/
theorem isReduced_of_surjective_pow_sub_self {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p]
    [PerfectRing R p] (hR : Function.Surjective fun a : R ↦ a ^ p - a) : IsReduced R := by
  rcases expChar_is_prime_or_one R p with hp | rfl
  · have : Fact p.Prime := ⟨hp⟩
    exact isReduced_of_perfectRing R p
  · have := subsingleton_of_surjective_pow_one_sub_self hR
    infer_instance

end TauCeti
