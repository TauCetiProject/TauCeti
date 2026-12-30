/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Data.Int.Cast.Lemmas

/-!
# Additive units as additive maps from the integers

In a commutative additive monoid `M`, an additive map `ℤ → M` is determined by the image of `1`,
which must have an additive inverse. So the additive maps `ℤ → M` are the additive units of `M`.
For a group this is Mathlib's `zmultiplesAddHom`.

## Main definitions

* `AddUnits.intHomEquiv`: the isomorphism `AddUnits M ≃+ (ℤ →+ M)`.
-/

public section

/-- The additive units of a commutative monoid `M` are the additive maps `ℤ → M`: the unit `u`
corresponds to `n ↦ n • u`. -/
def AddUnits.intHomEquiv {M : Type*} [AddCommMonoid M] : AddUnits M ≃+ (ℤ →+ M) where
  toFun u := (AddUnits.coeHom M).comp (zmultiplesHom (AddUnits M) u)
  invFun f := f.toHomAddUnits 1
  left_inv u := by ext; simp
  right_inv f := AddMonoidHom.ext_int (by simp)
  map_add' u v := AddMonoidHom.ext_int (by simp)

@[simp]
theorem AddUnits.intHomEquiv_apply {M : Type*} [AddCommMonoid M] (u : AddUnits M) (n : ℤ) :
    intHomEquiv u n = ↑(n • u) :=
  (rfl)

@[simp]
theorem AddUnits.val_intHomEquiv_symm_apply {M : Type*} [AddCommMonoid M] (f : ℤ →+ M) :
    (intHomEquiv.symm f : M) = f 1 :=
  (rfl)
