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

An involution `ε` of a type `X` gives an action of the group `ℤˣ = {1, -1}` on `X`: the unit `1`
acts trivially and `-1` acts by `ε`.

## Main definitions

* `Function.Involutive.toPermHom`: the action of `ℤˣ` through an involution, as a monoid
  homomorphism `ℤˣ →* Equiv.Perm X`.

## Main results

* `Function.Involutive.toPermHom_apply`: the unit `1` acts trivially and `-1` acts by `ε`.
* `Function.Involutive.toPermHom_apply_left_injective`: at a point `x` with `ε x ≠ x`, the units
  `1` and `-1` give two different points.
* `Function.Involutive.commute_toPermHom`: a permutation that commutes with `ε` commutes with the
  action of `ℤˣ`.
-/

public section

namespace TauCeti

variable {X : Type*} {ε : X → X}

/-- The action of `ℤˣ` through an involution `ε`: the unit `-1` acts by `ε`. -/
def _root_.Function.Involutive.toPermHom (hε : Function.Involutive ε) : ℤˣ →* Equiv.Perm X where
  toFun u := if u = 1 then 1 else hε.toPerm
  map_one' := by simp
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;> ext <;>
        simp [hε _, (by decide : (-1 : ℤˣ) ≠ 1)]

/-- The unit `1` acts trivially and `-1` acts by `ε`. -/
@[simp]
theorem _root_.Function.Involutive.toPermHom_apply (hε : Function.Involutive ε) (u : ℤˣ) (x : X) :
    hε.toPermHom u x = if u = 1 then x else ε x := by
  split_ifs <;> simp [Function.Involutive.toPermHom, *]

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
    Commute σ (hε.toPermHom u) := Equiv.ext fun x ↦ by
  simp only [Equiv.Perm.mul_apply, Function.Involutive.toPermHom_apply]
  split_ifs <;> simp [hσ]

end TauCeti
