/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.GroupLike

/-!
# Coalgebra maps attached to a group-like element

A group-like element `a` of an `R`-coalgebra `A` is the image of `1` under the coalgebra map
`R → A`, `r ↦ r • a`. Such a map is determined by its value at `1` (`CoalgHom.ext_of_ring`).
This supplies, for instance, the unit map of a bialgebra whose unit is only known to be
group-like.

If `A` is a bialgebra, multiplication by `a` on the right is a coalgebra map `A → A`. For the
coordinate ring of an affine group scheme and a character `a` this twists by the character.

## Main definitions

* `IsGroupLikeElem.toCoalgHom`: the coalgebra map `r ↦ r • a`.
* `IsGroupLikeElem.mulRightCoalgHom`: the coalgebra map `x ↦ x * a`.
-/

public section

namespace IsGroupLikeElem

variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [Coalgebra R A] {a : A}

/-- The coalgebra map `R → A`, `r ↦ r • a`, attached to a group-like element `a`. -/
noncomputable def toCoalgHom (ha : IsGroupLikeElem R a) : R →ₗc[R] A where
  toLinearMap := LinearMap.toSpanSingleton R A a
  counit_comp := by ext; simp [ha.counit_eq_one]
  map_comp_comul := by ext; simp [ha.comul_eq_tmul_self]

/-- The coalgebra map attached to a group-like element `a` sends `r` to `r • a`. -/
@[simp]
theorem toCoalgHom_apply (ha : IsGroupLikeElem R a) (r : R) : ha.toCoalgHom r = r • a :=
  (rfl)

section Bialgebra

variable {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] {a : H}

/-- Right multiplication by a group-like element `a` of a bialgebra, as a coalgebra map. -/
noncomputable def mulRightCoalgHom (ha : IsGroupLikeElem R a) : H →ₗc[R] H where
  toLinearMap := LinearMap.mulRight R a
  counit_comp := by ext; simp [ha.counit_eq_one]
  map_comp_comul := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, Bialgebra.comul_mul,
      ha.comul_eq_tmul_self]
    induction Coalgebra.comul (R := R) x with
    | tmul x y => simp
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]

/-- The coalgebra map `ha.mulRightCoalgHom` multiplies by `a` on the right. -/
@[simp]
theorem mulRightCoalgHom_apply (ha : IsGroupLikeElem R a) (x : H) :
    ha.mulRightCoalgHom x = x * a := (rfl)

end Bialgebra

end IsGroupLikeElem
