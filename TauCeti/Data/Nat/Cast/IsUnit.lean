/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Data.Nat.Cast.Basic
public import Mathlib.Data.Nat.Cast.Commute
public import Mathlib.Data.Nat.Cast.NeZero

/-!
# Natural numbers casting to units in a semiring

Because natural-number casts commute with every element of a semiring, any divisor of an invertible
natural cast is again a unit, as is every power of it. A natural number casting to a unit of a
nontrivial semiring is nonzero.

## Main results

* `IsUnit.neZero_natCast`: a natural number invertible in a nontrivial semiring is nonzero.
* `IsUnit.natCast_of_dvd`: a divisor of a natural number casting to a unit also casts to a unit.
* `IsUnit.natCast_pow`: a power of a natural number casting to a unit also casts to a unit.
* `TauCeti.isUnit_natCast_iff`: a natural number is invertible in the target of a local ring
  homomorphism if and only if it is invertible in the source.
-/

public section

/-- A natural number invertible in a nontrivial semiring is nonzero as a natural number. -/
theorem IsUnit.neZero_natCast {R : Type*} [Semiring R] [Nontrivial R] {m : ℕ}
    (hm : IsUnit (m : R)) : NeZero m :=
  haveI : NeZero (m : R) := ⟨hm.ne_zero⟩
  .of_neZero_natCast R

/-- A divisor of a natural number casting to a unit in a semiring also casts to a unit. -/
theorem IsUnit.natCast_of_dvd {R : Type*} [Semiring R] {m n : ℕ}
    (hn : IsUnit (n : R)) (hmn : m ∣ n) : IsUnit (m : R) := by
  obtain ⟨k, rfl⟩ := hmn
  rw [Nat.cast_mul, (Nat.cast_commute m (k : R)).isUnit_mul_iff] at hn
  exact hn.1

/-- A power of a natural number casting to a unit in a semiring also casts to a unit. -/
theorem IsUnit.natCast_pow {R : Type*} [Semiring R] {p : ℕ} (hp : IsUnit (p : R)) (m : ℕ) :
    IsUnit ((p ^ m : ℕ) : R) := by
  rw [Nat.cast_pow]
  exact hp.pow m

namespace TauCeti

/-- A natural number is invertible in the target of a local ring homomorphism if and only if it is
already invertible in the source. -/
theorem isUnit_natCast_iff {R S F : Type*} [Semiring R] [Semiring S] [FunLike F R S]
    [RingHomClass F R S] (f : F) [IsLocalHom f] (n : ℕ) :
    IsUnit (n : S) ↔ IsUnit (n : R) := by
  rw [← map_natCast f, isUnit_map_iff]

end TauCeti
