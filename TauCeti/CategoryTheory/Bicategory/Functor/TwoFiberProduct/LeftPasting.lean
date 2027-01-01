/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

/-!
# The pasting law on the left for site-level 2-fibre products

The pasting law `twoFiberProduct.pullbackRightPullbackFst` identifies `K ×_F (F ×_H G)` with
`K ×_H G`. This file gives the versions in which the 2-fibre product `F ×_H G` is the left factor:
along the second projection, `(F ×_H G) ×_G K` is identified with `F ×_H K`, and along the first
projection, `(F ×_H G) ×_F K` is identified with `K ×_H G`. Both are compatible with the projections
and with the structure `2`-cells.

## Main declarations

* `TauCeti.Stack.twoFiberProduct.pullbackLeftPullbackSnd`: the comparison
  `(F ×_H G) ×_G K ⟶ F ×_H K`, whose components are equivalences.
* `TauCeti.Stack.twoFiberProduct.pullbackLeftPullbackSndCompFst`,
  `TauCeti.Stack.twoFiberProduct.pullbackLeftPullbackSndCompSnd`: its compatibility with the
  projections to `F` and to `K`.
* `TauCeti.Stack.twoFiberProduct.pullbackLeftPullbackSndSquareIso`,
  `TauCeti.Stack.twoFiberProduct.whiskerLeft_pullbackLeftPullbackSnd_iso_hom`: the pasted `2`-cell,
  and its identification with the structure `2`-cell restricted along the comparison.
* `TauCeti.Stack.twoFiberProduct.pullbackLeftPullbackSndAppIso`: the components of the comparison
  are the functors of `CategoricalPullback.pullbackLeftPullbackSndEquiv`.
* `TauCeti.Stack.twoFiberProduct.pullbackLeftPullbackFst`: the comparison
  `(F ×_H G) ×_F K ⟶ K ×_H G`, whose components are equivalences, with
  `pullbackLeftPullbackFstCompFst` and `pullbackLeftPullbackFstCompSnd` for the projections.
* `TauCeti.Stack.twoFiberProduct.pullbackLeftPullbackFstSquareIso`,
  `TauCeti.Stack.twoFiberProduct.whiskerLeft_pullbackLeftPullbackFst_iso_hom`: the pasted `2`-cell
  along the first projection, and its identification with the structure `2`-cell restricted along
  the comparison.
-/

public section

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.Stack.twoFiberProduct

universe u' v' v u

variable {C : Type u} [Category.{v} C]
  {F G H K : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}}

section Snd

variable (α : F ⟶ H) (β : G ⟶ H) (γ : K ⟶ G)

/-- The `2`-cell `(fst ≫ fst) ≫ α ≅ snd ≫ γ ≫ β` of the outer square obtained by pasting the
`2`-cells of `twoFiberProduct α β` and `twoFiberProduct (snd α β) γ`. -/
def pullbackLeftPullbackSndSquareIso :
    (fst (snd α β) γ ≫ fst α β) ≫ α ≅ snd (snd α β) γ ≫ γ ≫ β :=
  α_ _ _ _ ≪≫ whiskerLeftIso (fst (snd α β) γ) (iso α β) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (iso (snd α β) γ) β ≪≫ α_ _ _ _

/-- The component of `pullbackLeftPullbackSndSquareIso` at an object `k = ((x, y, e), t, e')` is
`e ≫ β e'`. -/
@[simp]
lemma pullbackLeftPullbackSndSquareIso_hom_as_app_toNatTrans_app (X : LocallyDiscrete Cᵒᵖ)
    (k : (twoFiberProduct (snd α β) γ).obj X) :
    ((pullbackLeftPullbackSndSquareIso α β γ).hom.as.app X).toNatTrans.app k =
      k.fst.iso.hom ≫ (β.app X).toFunctor.map k.iso.hom := by
  -- The associators of `Cat` have identity components, at objects which agree only definitionally.
  change 𝟙 _ ≫ k.fst.iso.hom ≫ 𝟙 _ ≫ (β.app X).toFunctor.map k.iso.hom ≫ 𝟙 _ = _
  simp only [Category.id_comp]
  exact congrArg (_ ≫ ·) (Category.comp_id _)

/-- **The pasting law on the left.** The comparison `(F ×_H G) ×_G K ⟶ F ×_H K`, induced by the
pasted `2`-cell `pullbackLeftPullbackSndSquareIso`. Its components are equivalences
(`isEquivalence_pullbackLeftPullbackSnd_app`). -/
def pullbackLeftPullbackSnd : twoFiberProduct (snd α β) γ ⟶ twoFiberProduct α (γ ≫ β) :=
  lift α (γ ≫ β) _ _ (pullbackLeftPullbackSndSquareIso α β γ)

/-- The component of `pullbackLeftPullbackSnd` over `X` sends `k = ((x, y, e), t, e')` to
`(x, t, e ≫ β e')`. -/
@[simp]
lemma pullbackLeftPullbackSnd_app_toFunctor (X : LocallyDiscrete Cᵒᵖ) :
    ((pullbackLeftPullbackSnd α β γ).app X).toFunctor =
      liftApp α (γ ≫ β) _ _ (pullbackLeftPullbackSndSquareIso α β γ) X :=
  (rfl)

/-- The first projection after the pasting comparison `pullbackLeftPullbackSnd` is the composite of
the first projections `twoFiberProduct (snd α β) γ ⟶ twoFiberProduct α β ⟶ F`. -/
def pullbackLeftPullbackSndCompFst :
    pullbackLeftPullbackSnd α β γ ≫ fst α (γ ≫ β) ≅ fst (snd α β) γ ≫ fst α β :=
  liftCompFst α (γ ≫ β) _ _ (pullbackLeftPullbackSndSquareIso α β γ)

/-- The second projection after the pasting comparison `pullbackLeftPullbackSnd` is the second
projection. -/
def pullbackLeftPullbackSndCompSnd :
    pullbackLeftPullbackSnd α β γ ≫ snd α (γ ≫ β) ≅ snd (snd α β) γ :=
  liftCompSnd α (γ ≫ β) _ _ (pullbackLeftPullbackSndSquareIso α β γ)

/-- The structure `2`-cell restricted along `pullbackLeftPullbackSnd` is the pasted `2`-cell
`pullbackLeftPullbackSndSquareIso`, up to the identifications of the projections. -/
lemma whiskerLeft_pullbackLeftPullbackSnd_iso_hom :
    pullbackLeftPullbackSnd α β γ ◁ (iso α (γ ≫ β)).hom =
      (α_ _ _ _).inv ≫ (pullbackLeftPullbackSndCompFst α β γ).hom ▷ α ≫
        (pullbackLeftPullbackSndSquareIso α β γ).hom ≫
          (pullbackLeftPullbackSndCompSnd α β γ).inv ▷ (γ ≫ β) ≫ (α_ _ _ _).hom :=
  whiskerLeft_lift_iso_hom _ _ _ _ _

/-- The component of `pullbackLeftPullbackSnd` over `X` is the functor of the pasting equivalence
of categorical pullbacks. -/
def pullbackLeftPullbackSndAppIso (X : LocallyDiscrete Cᵒᵖ) :
    (CategoricalPullback.pullbackLeftPullbackSndEquiv (α.app X).toFunctor (β.app X).toFunctor
      (γ.app X).toFunctor).functor ≅ ((pullbackLeftPullbackSnd α β γ).app X).toFunctor :=
  -- For the explicit leg `G`, see `patchingFunctorIsoLiftApp`.
  CategoricalPullback.isoPatchingFunctor (G := ((γ ≫ β).app X).toFunctor)
    (CategoricalPullback.pullbackLeftPullbackSndEquiv (α.app X).toFunctor (β.app X).toFunctor
      (γ.app X).toFunctor).functor
    (liftNatIso α (γ ≫ β) _ _ (pullbackLeftPullbackSndSquareIso α β γ) X)
    (pullbackLeftPullbackSndSquareIso_hom_as_app_toNatTrans_app α β γ X) ≪≫
    patchingFunctorIsoLiftApp _ _ _ _ _ X

instance isEquivalence_pullbackLeftPullbackSnd_app (X : LocallyDiscrete Cᵒᵖ) :
    ((pullbackLeftPullbackSnd α β γ).app X).toFunctor.IsEquivalence :=
  (Functor.isEquivalence_iff_of_iso (pullbackLeftPullbackSndAppIso α β γ X)).1
    (CategoricalPullback.pullbackLeftPullbackSndEquiv (α.app X).toFunctor (β.app X).toFunctor
      (γ.app X).toFunctor).isEquivalence_functor

end Snd

section Fst

variable (α : F ⟶ H) (β : G ⟶ H) (γ : K ⟶ F)

/-- The `2`-cell `snd ≫ γ ≫ α ≅ (fst ≫ snd) ≫ β` of the outer square obtained by pasting the
`2`-cells of `twoFiberProduct (fst α β) γ` and `twoFiberProduct α β`. -/
def pullbackLeftPullbackFstSquareIso :
    snd (fst α β) γ ≫ γ ≫ α ≅ (fst (fst α β) γ ≫ snd α β) ≫ β :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (iso (fst α β) γ).symm α ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (fst (fst α β) γ) (iso α β) ≪≫ (α_ _ _ _).symm

/-- The component of `pullbackLeftPullbackFstSquareIso` at an object `k = ((x, y, e), t, e')` is
`α e'⁻¹ ≫ e`. -/
@[simp]
lemma pullbackLeftPullbackFstSquareIso_hom_as_app_toNatTrans_app (X : LocallyDiscrete Cᵒᵖ)
    (k : (twoFiberProduct (fst α β) γ).obj X) :
    ((pullbackLeftPullbackFstSquareIso α β γ).hom.as.app X).toNatTrans.app k =
      (α.app X).toFunctor.map k.iso.inv ≫ k.fst.iso.hom := by
  -- The associators of `Cat` have identity components, at objects which agree only definitionally.
  change 𝟙 _ ≫ (α.app X).toFunctor.map k.iso.inv ≫ 𝟙 _ ≫ k.fst.iso.hom ≫ 𝟙 _ = _
  simp only [Category.id_comp]
  exact congrArg (_ ≫ ·) (Category.comp_id _)

/-- The pasting law `(F ×_H G) ×_F K ⟶ K ×_H G`, with the 2-fibre product of `α` and `β` as the
left factor, induced by the pasted `2`-cell `pullbackLeftPullbackFstSquareIso`. Its components are
equivalences (`isEquivalence_pullbackLeftPullbackFst_app`). -/
def pullbackLeftPullbackFst : twoFiberProduct (fst α β) γ ⟶ twoFiberProduct (γ ≫ α) β :=
  lift (γ ≫ α) β _ _ (pullbackLeftPullbackFstSquareIso α β γ)

/-- The component of `pullbackLeftPullbackFst` over `X` sends `k = ((x, y, e), t, e')` to
`(t, y, α e'⁻¹ ≫ e)`. -/
@[simp]
lemma pullbackLeftPullbackFst_app_toFunctor (X : LocallyDiscrete Cᵒᵖ) :
    ((pullbackLeftPullbackFst α β γ).app X).toFunctor =
      liftApp (γ ≫ α) β _ _ (pullbackLeftPullbackFstSquareIso α β γ) X :=
  (rfl)

/-- The first projection after `pullbackLeftPullbackFst` is the projection to `K`. -/
def pullbackLeftPullbackFstCompFst :
    pullbackLeftPullbackFst α β γ ≫ fst (γ ≫ α) β ≅ snd (fst α β) γ :=
  liftCompFst (γ ≫ α) β _ _ (pullbackLeftPullbackFstSquareIso α β γ)

/-- The second projection after `pullbackLeftPullbackFst` is the composite of the projections
`twoFiberProduct (fst α β) γ ⟶ twoFiberProduct α β ⟶ G`. -/
def pullbackLeftPullbackFstCompSnd :
    pullbackLeftPullbackFst α β γ ≫ snd (γ ≫ α) β ≅ fst (fst α β) γ ≫ snd α β :=
  liftCompSnd (γ ≫ α) β _ _ (pullbackLeftPullbackFstSquareIso α β γ)

/-- The structure `2`-cell restricted along `pullbackLeftPullbackFst` is the pasted `2`-cell
`pullbackLeftPullbackFstSquareIso`, up to the identifications of the projections. -/
lemma whiskerLeft_pullbackLeftPullbackFst_iso_hom :
    pullbackLeftPullbackFst α β γ ◁ (iso (γ ≫ α) β).hom =
      (α_ _ _ _).inv ≫ (pullbackLeftPullbackFstCompFst α β γ).hom ▷ (γ ≫ α) ≫
        (pullbackLeftPullbackFstSquareIso α β γ).hom ≫
          (pullbackLeftPullbackFstCompSnd α β γ).inv ▷ β ≫ (α_ _ _ _).hom :=
  whiskerLeft_lift_iso_hom _ _ _ _ _

instance isEquivalence_pullbackLeftPullbackFst_app (X : LocallyDiscrete Cᵒᵖ) :
    ((pullbackLeftPullbackFst α β γ).app X).toFunctor.IsEquivalence :=
  -- The component is the interchange of the factors followed by `pullbackRightPullbackFst`: both
  -- send `((x, y, e), t, e')` to `(t, y, α e'⁻¹ ≫ e)`. For the explicit leg `F`, see
  -- `patchingFunctorIsoLiftApp`.
  (Functor.isEquivalence_iff_of_iso
    (CategoricalPullback.isoPatchingFunctor (F := ((γ ≫ α).app X).toFunctor)
      ((swap (fst α β) γ ≫ pullbackRightPullbackFst α β γ).app X).toFunctor
      (liftNatIso (γ ≫ α) β _ _ (pullbackLeftPullbackFstSquareIso α β γ) X)
      (fun k ↦ (pullbackLeftPullbackFstSquareIso_hom_as_app_toNatTrans_app α β γ X k).trans
        (pullbackRightPullbackFstSquareIso_hom_as_app_toNatTrans_app α β γ X
          (((swap (fst α β) γ).app X).toFunctor.obj k)).symm) ≪≫
      patchingFunctorIsoLiftApp _ _ _ _ _ X)).1 inferInstance

end Fst

end TauCeti.Stack.twoFiberProduct
