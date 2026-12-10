/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.NatPowAssoc

/-!
# Homomorphisms of power-associative monoids

Mathlib's `map_pow` says that monoid homomorphisms preserve powers, but it needs associative
monoids. In a power-associative `MulOneClass` (Mathlib's `NatPowAssoc`), the powers are still
determined by `x ^ 0 = 1` and `x ^ (n + 1) = x ^ n * x`, so every unital multiplicative map
preserves them.

## Main results

* `TauCeti.NatPowAssoc.map_npow`: a unital multiplicative map between power-associative
  `MulOneClass`es preserves natural number powers.
-/

public section

namespace TauCeti.NatPowAssoc

/-- A unital multiplicative map between power-associative `MulOneClass`es preserves natural number
powers. This is `map_pow` without associativity. -/
theorem map_npow {M N F : Type*} [MulOneClass M] [Pow M ℕ] [NatPowAssoc M] [MulOneClass N]
    [Pow N ℕ] [NatPowAssoc N] [FunLike F M N] [MonoidHomClass F M N] (f : F) (x : M) (n : ℕ) :
    f (x ^ n) = f x ^ n := by
  induction n with
  | zero => rw [npow_zero, npow_zero, map_one]
  | succ n ih => rw [npow_add, npow_add, map_mul, ih, npow_one, npow_one]

end TauCeti.NatPowAssoc
