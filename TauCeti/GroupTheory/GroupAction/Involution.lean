/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Ring.Int.Units

/-!
# The action of `ℤˣ` through an involution

An element `m` of a monoid with `m * m = 1` gives a homomorphism from the group `ℤˣ = {1, -1}`:
the unit `1` goes to `1` and `-1` goes to `m`. For an involution `ε` of a type `X`, the element
`ε` of `Equiv.Perm X` gives an action of `ℤˣ` on `X`: `1` acts trivially and `-1` acts by `ε`.

## Main definitions

* `TauCeti.intUnitsHomOfMulSelfEqOne`: the homomorphism `ℤˣ →* M` that sends `-1` to an element
  `m` with `m * m = 1`.
* `TauCeti.zpowMulAut`: the action of `ℤˣ` on a commutative group, with `u` acting by `z ↦ z ^ u`.
* `Function.Involutive.toPermHom`: the action of `ℤˣ` through an involution, as a monoid
  homomorphism `ℤˣ →* Equiv.Perm X`.

## Main results

* `TauCeti.commute_intUnitsHomOfMulSelfEqOne`: an element that commutes with `m` commutes with
  every value of the homomorphism.
* `Function.Involutive.toPermHom_apply`: the unit `1` acts trivially and `-1` acts by `ε`.
* `Function.Involutive.toPermHom_apply_left_injective`: at a point `x` with `ε x ≠ x`, the units
  `1` and `-1` give two different points.
* `Function.Involutive.commute_toPermHom`: a permutation that commutes with `ε` commutes with the
  action of `ℤˣ`.
-/

public section

namespace TauCeti

section Monoid

variable {M : Type*} [Monoid M]

/-- The homomorphism `ℤˣ →* M` that sends `-1` to an element `m` with `m * m = 1`. -/
def intUnitsHomOfMulSelfEqOne (m : M) (hm : m * m = 1) : ℤˣ →* M where
  toFun u := if u = 1 then 1 else m
  map_one' := by simp
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;> simp [hm, (by decide : (-1 : ℤˣ) ≠ 1)]

/-- The unit `-1` goes to `m`. The value at `1` is `1` by `map_one`. -/
@[simp]
theorem intUnitsHomOfMulSelfEqOne_neg_one (m : M) (hm : m * m = 1) :
    intUnitsHomOfMulSelfEqOne m hm (-1) = m := by
  simp [intUnitsHomOfMulSelfEqOne, (by decide : (-1 : ℤˣ) ≠ 1)]

/-- An element that commutes with `m` commutes with every value of
`intUnitsHomOfMulSelfEqOne m hm`. -/
theorem commute_intUnitsHomOfMulSelfEqOne {m n : M} (hm : m * m = 1) (h : Commute n m) (u : ℤˣ) :
    Commute n (intUnitsHomOfMulSelfEqOne m hm u) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [h]

end Monoid

section CommGroup

variable (G : Type*) [CommGroup G]

/-- The action of `ℤˣ = {1, -1}` on a commutative group `G` in which `u` acts by `z ↦ z ^ u`, so
that `-1` acts by inversion. Composed with a sign character `Γ →* ℤˣ` it gives the action of `Γ`
in which the elements of sign `-1` act by inversion. -/
def zpowMulAut : ℤˣ →* MulAut G :=
  intUnitsHomOfMulSelfEqOne (MulEquiv.inv G) (MulEquiv.ext fun _ ↦ by simp)

/-- The unit `-1` acts by inversion. -/
@[simp]
theorem zpowMulAut_neg_one : zpowMulAut G (-1) = MulEquiv.inv G :=
  intUnitsHomOfMulSelfEqOne_neg_one _ _

variable {G}

@[simp]
theorem zpowMulAut_apply (u : ℤˣ) (z : G) : zpowMulAut G u z = z ^ (u : ℤ) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

end CommGroup

variable {X : Type*} {ε : X → X}

/-- The action of `ℤˣ` through an involution `ε`: the unit `-1` acts by `ε`. -/
def _root_.Function.Involutive.toPermHom (hε : Function.Involutive ε) : ℤˣ →* Equiv.Perm X :=
  intUnitsHomOfMulSelfEqOne hε.toPerm (Equiv.ext fun x ↦ by simp [hε x])

/-- The unit `1` acts trivially and `-1` acts by `ε`. -/
@[simp]
theorem _root_.Function.Involutive.toPermHom_apply (hε : Function.Involutive ε) (u : ℤˣ) (x : X) :
    hε.toPermHom u x = if u = 1 then x else ε x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    simp [Function.Involutive.toPermHom, (by decide : (-1 : ℤˣ) ≠ 1)]

/-- If the involution `ε` does not fix the point `x`, then the units `1` and `-1` move `x` to
two different points. -/
theorem _root_.Function.Involutive.toPermHom_apply_left_injective (hε : Function.Involutive ε)
    (x : X) (hfix : ε x ≠ x) : Function.Injective (hε.toPermHom · x) := fun u v h ↦ by
  simp only [Function.Involutive.toPermHom_apply] at h
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> simp_all [Ne.symm hfix]

/-- If a permutation `σ` commutes with the involution `ε`, then it commutes with the action of
`ℤˣ` through `ε`. -/
theorem _root_.Function.Involutive.commute_toPermHom (hε : Function.Involutive ε)
    (σ : Equiv.Perm X) (hσ : ∀ x, ε (σ x) = σ (ε x)) (u : ℤˣ) :
    Commute σ (hε.toPermHom u) :=
  commute_intUnitsHomOfMulSelfEqOne _ (Equiv.ext fun x ↦ by simp [hσ]) u

end TauCeti
