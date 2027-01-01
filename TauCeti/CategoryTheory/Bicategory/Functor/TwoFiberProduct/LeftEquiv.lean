/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv

/-!
# Changing the left leg of a site-level 2-fibre product

This is the counterpart for the left leg of
`TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv`. A strong transformation of
the left leg and an invertible triangle over the common target induce a comparison of 2-fibre
products (`TauCeti.Stack.twoFiberProduct.mapLeft`), which is a fibrewise equivalence if the
transformation is. For the identity transformation this says that replacing the left leg by an
isomorphic one gives an equivalent 2-fibre product.
-/

public section

open CategoryTheory Bicategory Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.Stack.twoFiberProduct

universe u' v' v u

variable {C : Type u} [Category.{v} C]
  {F F' G H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}}
  {α' : F' ⟶ H} {α : F ⟶ H} (β : G ⟶ H) (κ : F' ⟶ F) (e : α' ≅ κ ≫ α)

/-- The 2-cell over the common target obtained by pasting the triangle on the left with the
pullback comparison. -/
def mapLeftSquareIso : (fst α' β ≫ κ) ≫ α ≅ snd α' β ≫ β :=
  α_ _ _ _ ≪≫ whiskerLeftIso (fst α' β) e.symm ≪≫ iso α' β

/-- Change the left factor of the 2-fibre product using an invertible triangle. -/
def mapLeft : twoFiberProduct α' β ⟶ twoFiberProduct α β :=
  lift α β (fst α' β ≫ κ) (snd α' β) (mapLeftSquareIso β κ e)

/-- The component of the comparison at `U` sends `(x, y, i)` to `(κ x, y, i')`, where `i'` is the
component of `mapLeftSquareIso` at `(x, y, i)`, and a morphism `(f, g)` to `(κ f, g)`. -/
@[simp]
lemma mapLeft_app_toFunctor (U : LocallyDiscrete Cᵒᵖ) :
    ((mapLeft β κ e).app U).toFunctor =
      liftApp α β (fst α' β ≫ κ) (snd α' β) (mapLeftSquareIso β κ e) U :=
  (rfl)

/-- On each fibre, the comparison 2-cell pastes the inverse of the component of the invertible
triangle with the original structure isomorphism. -/
@[simp]
lemma mapLeftSquareIso_hom_app (U : LocallyDiscrete Cᵒᵖ) (x : (twoFiberProduct α' β).obj U) :
    ((mapLeftSquareIso β κ e).hom.as.app U).toNatTrans.app x =
      (e.inv.as.app U).toNatTrans.app x.fst ≫ x.iso.hom := by
  -- The associator of `Cat` acts by an identity on objects, and the component of `iso α' β` at `x`
  -- is by definition the structure isomorphism of `x`.
  change 𝟙 _ ≫ (e.inv.as.app U).toNatTrans.app x.fst ≫ x.iso.hom = _
  exact Category.id_comp _

/-- The left projection of the comparison is the original left projection followed by the chosen
map of left-hand factors. -/
def mapLeftCompFst : mapLeft β κ e ≫ fst α β ≅ fst α' β ≫ κ :=
  liftCompFst α β (fst α' β ≫ κ) (snd α' β) (mapLeftSquareIso β κ e)

/-- The right projection is preserved by the comparison. -/
def mapLeftCompSnd : mapLeft β κ e ≫ snd α β ≅ snd α' β :=
  liftCompSnd α β (fst α' β ≫ κ) (snd α' β) (mapLeftSquareIso β κ e)

/-- The 2-cell `iso α β` restricted along `mapLeft` is the pasted 2-cell `mapLeftSquareIso`, up to
the identifications `mapLeftCompFst` and `mapLeftCompSnd` of the projections. -/
lemma whiskerLeft_mapLeft_iso_hom :
    mapLeft β κ e ◁ (iso α β).hom =
      (α_ _ _ _).inv ≫ (mapLeftCompFst β κ e).hom ▷ α ≫ (mapLeftSquareIso β κ e).hom ≫
        (mapLeftCompSnd β κ e).inv ▷ β ≫ (α_ _ _ _).hom :=
  whiskerLeft_lift_iso_hom α β _ _ _

/-- On each fibre, the comparison of left factors is the comparison of right factors conjugated by
the interchange of the factors. -/
private def swapMapRightSwapAppIso (U : LocallyDiscrete Cᵒᵖ) :
    ((swap α' β).app U).toFunctor ⋙
        liftApp β α (fst β α') (snd β α' ≫ κ) (mapRightSquareIso β κ e) U ⋙
          ((swap β α).app U).toFunctor ≅
      liftApp α β (fst α' β ≫ κ) (snd α' β) (mapLeftSquareIso β κ e) U :=
  -- The components of `swap` are functors `liftApp` too, so by definition both sides send `x` to an
  -- object with components `κ x.fst` and `x.snd`, and a morphism `f` to `(κ f.fst, f.snd)`.
  NatIso.ofComponents (fun x ↦ CategoricalPullback.mkIso (Iso.refl ((κ.app U).toFunctor.obj x.fst))
    (Iso.refl x.snd) (by
      let E := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e U)).app x.fst
      have hE : E.hom = (e.hom.as.app U).toNatTrans.app x.fst :=
        congrArg (fun m ↦ m.toNatTrans.app x.fst) (Pseudofunctor.StrongTrans.isoApp_hom e U)
      have hE' : E.inv = (e.inv.as.app U).toNatTrans.app x.fst :=
        congrArg (fun m ↦ m.toNatTrans.app x.fst) (Pseudofunctor.StrongTrans.isoApp_inv e U)
      let i := liftIso β α (fst β α') (snd β α' ≫ κ) (mapRightSquareIso β κ e) U
        (((swap α' β).app U).toFunctor.obj x)
      have hi : i = x.iso.symm ≪≫ E :=
        Iso.ext ((mapRightSquareIso_hom_app β κ e U _).trans
          (congrArg (x.iso.inv ≫ ·) hE.symm))
      have h : (liftIso α β (fst α' β ≫ κ) (snd α' β) (mapLeftSquareIso β κ e) U x).hom = i.inv :=
        (mapLeftSquareIso_hom_app β κ e U x).trans (by
          rw [hi, ← hE', Iso.trans_inv, Iso.symm_inv])
      -- The structure isomorphisms of the two objects are the left-hand side of `h` and `i.symm`.
      -- The objects of the identities are components of the objects in the types of the morphisms,
      -- so `rw` does not find these identities.
      exact ((congrArg (· ≫ _) ((α.app U).toFunctor.map_id _)).trans (Category.id_comp _)).trans
        (h.trans ((congrArg (i.inv ≫ ·) ((β.app U).toFunctor.map_id _)).trans
          (Category.comp_id _)).symm)))
    fun f ↦ by
      apply CategoricalPullback.hom_ext
      · exact (Category.comp_id _).trans (Category.id_comp _).symm
      · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The comparison is an equivalence on a fibre if the map of left-hand factors is. -/
instance isEquivalence_mapLeft_app (U : LocallyDiscrete Cᵒᵖ)
    [(κ.app U).toFunctor.IsEquivalence] : ((mapLeft β κ e).app U).toFunctor.IsEquivalence := by
  have h := isEquivalence_mapRight_app β κ e U
  rw [mapRight_app_toFunctor] at h
  rw [mapLeft_app_toFunctor]
  -- The fibres of the 2-fibre products are categorical pullbacks by definition only, so instance
  -- search does not find that the composite is an equivalence.
  exact (Functor.isEquivalence_iff_of_iso (swapMapRightSwapAppIso β κ e U)).1
    (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (isEquivalence_swap_app α' β U)
      (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h (isEquivalence_swap_app β α U)))

end TauCeti.Stack.twoFiberProduct
