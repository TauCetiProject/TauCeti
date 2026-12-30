/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.MapBase

/-!
# Changing the base of a site-level 2-fibre product

For strong transformations `α : F ⟶ H`, `β : G ⟶ H` and `ψ : H ⟶ H'`, composing both legs with `ψ`
gives a comparison `F ×_H G ⟶ F ×_{H'} G`, compatible with the projections. If the components of `ψ`
are fully faithful, for instance if they are equivalences, then those of the comparison are
equivalences. This is the site-level version of `CategoricalPullback.mapBase`.

## Main declarations

* `TauCeti.Stack.twoFiberProduct.mapBase`: the comparison
  `twoFiberProduct α β ⟶ twoFiberProduct (α ≫ ψ) (β ≫ ψ)`.
* `TauCeti.Stack.twoFiberProduct.mapBaseCompFst`, `TauCeti.Stack.twoFiberProduct.mapBaseCompSnd`,
  `TauCeti.Stack.twoFiberProduct.whiskerLeft_mapBase_iso_hom`: its projections and its effect on the
  structure `2`-cell.
* `TauCeti.Stack.twoFiberProduct.mapBaseAppIso`: its components are the functors
  `CategoricalPullback.mapBase`.
* `TauCeti.Stack.twoFiberProduct.isEquivalence_mapBase_app`: its components are equivalences if
  those of `ψ` are fully faithful.
-/

public section

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.Stack.twoFiberProduct

universe u' v' v u

variable {C : Type u} [Category.{v} C]
  {F G H H' : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}}
  (α : F ⟶ H) (β : G ⟶ H) (ψ : H ⟶ H')

/-- The structure `2`-cell of `twoFiberProduct α β`, composed with `ψ`. -/
def mapBaseSquareIso : fst α β ≫ α ≫ ψ ≅ snd α β ≫ β ≫ ψ :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (iso α β) ψ ≪≫ α_ _ _ _

/-- The component of `mapBaseSquareIso` at an object `(x, y, e)` is `ψ e`. -/
@[simp]
lemma mapBaseSquareIso_hom_as_app_toNatTrans_app (X : LocallyDiscrete Cᵒᵖ)
    (k : (twoFiberProduct α β).obj X) :
    ((mapBaseSquareIso α β ψ).hom.as.app X).toNatTrans.app k =
      (ψ.app X).toFunctor.map k.iso.hom := by
  -- The associators of `Cat` have identity components, at objects which agree only definitionally.
  change 𝟙 _ ≫ (ψ.app X).toFunctor.map k.iso.hom ≫ 𝟙 _ = _
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The comparison `F ×_H G ⟶ F ×_{H'} G` given by composing both legs with `ψ : H ⟶ H'`. -/
def mapBase : twoFiberProduct α β ⟶ twoFiberProduct (α ≫ ψ) (β ≫ ψ) :=
  lift (α ≫ ψ) (β ≫ ψ) (fst α β) (snd α β) (mapBaseSquareIso α β ψ)

/-- The component of `mapBase` over `X` sends `(x, y, e)` to `(x, y, ψ e)`. -/
@[simp]
lemma mapBase_app_toFunctor (X : LocallyDiscrete Cᵒᵖ) :
    ((mapBase α β ψ).app X).toFunctor =
      liftApp (α ≫ ψ) (β ≫ ψ) (fst α β) (snd α β) (mapBaseSquareIso α β ψ) X :=
  (rfl)

/-- The comparison `mapBase` is compatible with the first projections. -/
def mapBaseCompFst : mapBase α β ψ ≫ fst (α ≫ ψ) (β ≫ ψ) ≅ fst α β :=
  liftCompFst (α ≫ ψ) (β ≫ ψ) (fst α β) (snd α β) (mapBaseSquareIso α β ψ)

/-- The comparison `mapBase` is compatible with the second projections. -/
def mapBaseCompSnd : mapBase α β ψ ≫ snd (α ≫ ψ) (β ≫ ψ) ≅ snd α β :=
  liftCompSnd (α ≫ ψ) (β ≫ ψ) (fst α β) (snd α β) (mapBaseSquareIso α β ψ)

/-- The structure `2`-cell restricted along `mapBase` is `mapBaseSquareIso`, up to the
identifications `mapBaseCompFst` and `mapBaseCompSnd`. -/
lemma whiskerLeft_mapBase_iso_hom :
    mapBase α β ψ ◁ (iso (α ≫ ψ) (β ≫ ψ)).hom =
      (α_ _ _ _).inv ≫ (mapBaseCompFst α β ψ).hom ▷ (α ≫ ψ) ≫ (mapBaseSquareIso α β ψ).hom ≫
        (mapBaseCompSnd α β ψ).inv ▷ (β ≫ ψ) ≫ (α_ _ _ _).hom :=
  whiskerLeft_lift_iso_hom _ _ _ _ _

/-- The component of `mapBase` over `X` is the change of base of categorical pullbacks. -/
def mapBaseAppIso (X : LocallyDiscrete Cᵒᵖ) :
    CategoricalPullback.mapBase (α.app X).toFunctor (β.app X).toFunctor (ψ.app X).toFunctor ≅
      ((mapBase α β ψ).app X).toFunctor :=
  -- For the explicit legs `F` and `G`, see `patchingFunctorIsoLiftApp`.
  CategoricalPullback.isoPatchingFunctor
    (F := ((α ≫ ψ).app X).toFunctor) (G := ((β ≫ ψ).app X).toFunctor)
    (CategoricalPullback.mapBase (α.app X).toFunctor (β.app X).toFunctor (ψ.app X).toFunctor)
    (liftNatIso (α ≫ ψ) (β ≫ ψ) _ _ (mapBaseSquareIso α β ψ) X)
    (mapBaseSquareIso_hom_as_app_toNatTrans_app α β ψ X) ≪≫
    patchingFunctorIsoLiftApp _ _ _ _ _ X

instance isEquivalence_mapBase_app (X : LocallyDiscrete Cᵒᵖ) [(ψ.app X).toFunctor.Full]
    [(ψ.app X).toFunctor.Faithful] : ((mapBase α β ψ).app X).toFunctor.IsEquivalence :=
  (Functor.isEquivalence_iff_of_iso (mapBaseAppIso α β ψ X)).1
    (CategoricalPullback.isEquivalence_mapBase (α.app X).toFunctor (β.app X).toFunctor
      (ψ.app X).toFunctor)

end TauCeti.Stack.twoFiberProduct
