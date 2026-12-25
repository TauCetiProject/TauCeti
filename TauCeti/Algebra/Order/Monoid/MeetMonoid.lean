/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.BoundedOrder.Lattice

/-!
# The meet monoid of a meet-semilattice

For a meet-semilattice `L`, the type synonym `TauCeti.MeetMonoid L` carries the multiplication
`a * b = a ⊓ b`. It is a commutative semigroup in which every element is idempotent, and a
commutative monoid with identity `⊤` when `L` has a top element. A type synonym is needed because
`L` may already carry another multiplication. It lets constructions on monoids, such as
`MonoidAlgebra`, be applied to the meet operation.

In `TauCeti.InfTropical` the meet is the addition instead, and the multiplication is the addition
of the underlying type.

## Main definitions

* `TauCeti.MeetMonoid L`: the type synonym.
* `TauCeti.MeetMonoid.toMeet : L ≃ MeetMonoid L` and its inverse `TauCeti.MeetMonoid.ofMeet`: the
  conversions. They turn `⊓` into `*` and `⊤` into `1`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Definition 3.9.1.
* AxiomMath/EnumerativeCombinatorics (Colin Defant), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`,
  <https://github.com/AxiomMath/EnumerativeCombinatorics>: the definitions `MeetMonoid`, `toMeet`
  and `ofMeet` and the monoid structure in `EnumerativeCombinatorics/Definitions.lean`, and their
  basic rules in `EnumerativeCombinatorics/IncidenceAlgebra/MoebiusAlgebra.lean`.
* The layout of the interface follows Mathlib's `Multiplicative`.
-/

public noncomputable section

namespace TauCeti

/-- The meet-semilattice `L` with the multiplication `a * b = a ⊓ b`. -/
def MeetMonoid (L : Type*) : Type _ := L

namespace MeetMonoid

variable {L : Type*}

/-- Reinterpret an element of `L` as an element of `MeetMonoid L`. -/
def toMeet : L ≃ MeetMonoid L := Equiv.refl L

/-- Reinterpret an element of `MeetMonoid L` as an element of `L`. -/
def ofMeet : MeetMonoid L ≃ L := toMeet.symm

@[simp]
theorem toMeet_symm : (toMeet (L := L)).symm = ofMeet := (rfl)

@[simp]
theorem ofMeet_symm : (ofMeet (L := L)).symm = toMeet := (rfl)

@[simp]
theorem ofMeet_toMeet (a : L) : ofMeet (toMeet a) = a := (rfl)

@[simp]
theorem toMeet_ofMeet (a : MeetMonoid L) : toMeet (ofMeet a) = a := (rfl)

@[ext]
theorem ext {a b : MeetMonoid L} (h : ofMeet a = ofMeet b) : a = b := ofMeet.injective h

instance [Finite L] : Finite (MeetMonoid L) := .of_equiv L toMeet

section Min

variable [Min L]

instance : Mul (MeetMonoid L) where
  mul a b := toMeet (ofMeet a ⊓ ofMeet b)

/-- The conversion to the meet monoid turns meets into products. -/
@[simp]
theorem toMeet_inf (a b : L) : toMeet (a ⊓ b) = toMeet a * toMeet b := (rfl)

/-- The conversion from the meet monoid turns products into meets. -/
@[simp]
theorem ofMeet_mul (a b : MeetMonoid L) : ofMeet (a * b) = ofMeet a ⊓ ofMeet b := (rfl)

end Min

section Top

variable [Top L]

instance : One (MeetMonoid L) where
  one := toMeet ⊤

/-- The conversion to the meet monoid sends the top element to `1`. -/
@[simp]
theorem toMeet_top : toMeet (⊤ : L) = 1 := (rfl)

/-- The conversion from the meet monoid sends `1` to the top element. -/
@[simp]
theorem ofMeet_one : ofMeet (1 : MeetMonoid L) = ⊤ := (rfl)

@[simp]
theorem toMeet_eq_one {a : L} : toMeet a = 1 ↔ a = ⊤ := by
  rw [← toMeet_top, toMeet.apply_eq_iff_eq]

@[simp]
theorem ofMeet_eq_top {a : MeetMonoid L} : ofMeet a = ⊤ ↔ a = 1 := by
  rw [← ofMeet_one, ofMeet.apply_eq_iff_eq]

end Top

section SemilatticeInf

variable [SemilatticeInf L]

instance : CommSemigroup (MeetMonoid L) where
  mul_assoc a b c := by ext; simp [inf_assoc]
  mul_comm a b := by ext; simp [inf_comm]

/-- Every element of a meet monoid is idempotent. -/
@[simp]
theorem mul_self (a : MeetMonoid L) : a * a = a := by ext; simp

instance [OrderTop L] : CommMonoid (MeetMonoid L) where
  one_mul a := by ext; simp
  mul_one a := by ext; simp

end SemilatticeInf

end MeetMonoid

end TauCeti
