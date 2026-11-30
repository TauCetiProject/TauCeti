/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Abelianization of a free product of two groups

Abelianization is left adjoint to the forgetful functor from commutative groups to groups, so it
turns coproducts of groups into coproducts of commutative groups. For two factors `G` and `H`, the
coproduct in commutative groups coincides with the direct product, giving the canonical isomorphism

`Group.Abelianization (G ∗ H) ≃* Group.Abelianization G × Group.Abelianization H`.

It sends the class of `inl g` to `(of g, 1)` and the class of `inr h` to `(1, of h)`, and its
inverse multiplies the maps induced on abelianizations by `inl` and `inr`.

## Main definitions

* `Group.Abelianization.coprodMulEquiv`: the isomorphism
  `Group.Abelianization (G ∗ H) ≃* Group.Abelianization G × Group.Abelianization H`.

## Main results

* `Group.Abelianization.coprodMulEquiv_of_inl`, `Group.Abelianization.coprodMulEquiv_of_inr`:
  values of `coprodMulEquiv` on classes of elements from the two factors.
* `Group.Abelianization.fst_coprodMulEquiv`, `Group.Abelianization.snd_coprodMulEquiv`:
  projections of `coprodMulEquiv` onto the two coordinates.
* `Group.Abelianization.coprodMulEquiv_symm_apply`: formula for `coprodMulEquiv.symm`.
* `Group.Abelianization.natCard_coprod`: `Nat.card (Group.Abelianization (G ∗ H))` is the
  product of `Nat.card (Group.Abelianization G)` and `Nat.card (Group.Abelianization H)` (with
  `Nat.card` equal to `0` when either factor abelianization is infinite).
-/

public section

open scoped Monoid.Coprod

namespace Group.Abelianization

variable {G H : Type*} [Group G] [Group H]

private def coprodToProd :
    Group.Abelianization (G ∗ H) →* Group.Abelianization G × Group.Abelianization H :=
  lift (Monoid.Coprod.lift ((MonoidHom.inl _ _).comp of) ((MonoidHom.inr _ _).comp of))

private def prodToCoprod :
    Group.Abelianization G × Group.Abelianization H →* Group.Abelianization (G ∗ H) :=
  (map (Monoid.Coprod.inl : G →* G ∗ H)).coprod (map (Monoid.Coprod.inr : H →* G ∗ H))

/-- **The abelianization of a free product** of two groups is the product of their
abelianizations: the class of `inl g` corresponds to `(of g, 1)` and the class of `inr h` to
`(1, of h)`. -/
def coprodMulEquiv :
    Group.Abelianization (G ∗ H) ≃* Group.Abelianization G × Group.Abelianization H :=
  MonoidHom.toMulEquiv coprodToProd prodToCoprod
    (hom_ext _ _ (Monoid.Coprod.hom_ext (by ext; simp [coprodToProd, prodToCoprod])
      (by ext; simp [coprodToProd, prodToCoprod])))
    (by
      rw [prodToCoprod, MonoidHom.comp_coprod, ← MonoidHom.coprod_inl_inr]
      congr 1 <;> exact hom_ext _ _ (by ext <;> simp [coprodToProd]))

/-- `coprodMulEquiv` maps the class of `inl g` to `(of g, 1)`. -/
@[simp]
theorem coprodMulEquiv_of_inl (g : G) :
    coprodMulEquiv (of (Monoid.Coprod.inl g : G ∗ H)) = (of g, 1) := by
  simp [coprodMulEquiv, coprodToProd]

/-- `coprodMulEquiv` maps the class of `inr h` to `(1, of h)`. -/
@[simp]
theorem coprodMulEquiv_of_inr (h : H) :
    coprodMulEquiv (of (Monoid.Coprod.inr h : G ∗ H)) = (1, of h) := by
  simp [coprodMulEquiv, coprodToProd]

/-- The first coordinate of `coprodMulEquiv` equals the map induced by `Monoid.Coprod.fst`. -/
@[simp]
theorem fst_coprodMulEquiv (x : Group.Abelianization (G ∗ H)) :
    (coprodMulEquiv x).1 = map Monoid.Coprod.fst x :=
  DFunLike.congr_fun
    (hom_ext _ _ (Monoid.Coprod.hom_ext (by ext; simp) (by ext; simp)) :
      (MonoidHom.fst _ _).comp coprodMulEquiv.toMonoidHom = map Monoid.Coprod.fst) x

/-- The second coordinate of `coprodMulEquiv` equals the map induced by `Monoid.Coprod.snd`. -/
@[simp]
theorem snd_coprodMulEquiv (x : Group.Abelianization (G ∗ H)) :
    (coprodMulEquiv x).2 = map Monoid.Coprod.snd x :=
  DFunLike.congr_fun
    (hom_ext _ _ (Monoid.Coprod.hom_ext (by ext; simp) (by ext; simp)) :
      (MonoidHom.snd _ _).comp coprodMulEquiv.toMonoidHom = map Monoid.Coprod.snd) x

/-- `coprodMulEquiv.symm` multiplies the images of the two coordinates under the maps induced on
abelianizations by `inl` and `inr`. -/
@[simp]
theorem coprodMulEquiv_symm_apply (p : Group.Abelianization G × Group.Abelianization H) :
    coprodMulEquiv.symm p = map Monoid.Coprod.inl p.1 * map Monoid.Coprod.inr p.2 :=
  (rfl)

/-- `Nat.card (Group.Abelianization (G ∗ H))` equals
`Nat.card (Group.Abelianization G) * Nat.card (Group.Abelianization H)`. Since `Nat.card` of an
infinite type is `0`, both sides equal `0` whenever either factor abelianization is infinite. -/
theorem natCard_coprod (G H : Type*) [Group G] [Group H] :
    Nat.card (Group.Abelianization (G ∗ H)) =
      Nat.card (Group.Abelianization G) * Nat.card (Group.Abelianization H) :=
  (Nat.card_congr coprodMulEquiv.toEquiv).trans (Nat.card_prod _ _)

end Group.Abelianization
