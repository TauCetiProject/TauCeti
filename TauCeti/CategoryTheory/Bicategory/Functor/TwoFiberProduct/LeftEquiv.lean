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
`TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv`, deduced from it by swapping
the two legs. A strong transformation of the left leg and an invertible triangle over the common
target induce a comparison of 2-fibre products (`TauCeti.Stack.twoFiberProduct.mapLeft`), which is a
fibrewise equivalence if the transformation is. For the identity transformation this says that
replacing the left leg by an isomorphic one gives an equivalent 2-fibre product.
-/

public section

open CategoryTheory Bicategory Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.Stack.twoFiberProduct

universe u' v' v u

variable {C : Type u} [Category.{v} C]
  {F F' G H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}}
  {α' : F' ⟶ H} {α : F ⟶ H} (β : G ⟶ H) (κ : F' ⟶ F) (e : α' ≅ κ ≫ α)

/-- Change the left factor of the 2-fibre product using an invertible triangle. -/
def mapLeft : twoFiberProduct α' β ⟶ twoFiberProduct α β :=
  swap α' β ≫ mapRight β κ e ≫ swap β α

/-- The left projection of the comparison is the original left projection followed by the chosen
map of left-hand factors. -/
def mapLeftCompFst : mapLeft β κ e ≫ fst α β ≅ fst α' β ≫ κ :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (swapCompFst β α) ≪≫
    mapRightCompSnd β κ e) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (swapCompSnd α' β) κ

/-- The right projection is preserved by the comparison. -/
def mapLeftCompSnd : mapLeft β κ e ≫ snd α β ≅ snd α' β :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (swapCompSnd β α) ≪≫
    mapRightCompFst β κ e) ≪≫ swapCompFst α' β

/-- The comparison is an equivalence on a fibre if the map of left-hand factors is. -/
instance isEquivalence_mapLeft_app (U : LocallyDiscrete Cᵒᵖ)
    [(κ.app U).toFunctor.IsEquivalence] : ((mapLeft β κ e).app U).toFunctor.IsEquivalence := by
  rw [mapLeft]
  infer_instance

/-- Replacing the left leg by an isomorphic one gives an equivalence on fibres. -/
instance isEquivalence_mapLeft_id_app {α' : F ⟶ H} (e : α' ≅ 𝟙 F ≫ α) (U : LocallyDiscrete Cᵒᵖ) :
    ((mapLeft β (𝟙 F) e).app U).toFunctor.IsEquivalence :=
  have : ((𝟙 F : F ⟶ F).app U).toFunctor.IsEquivalence := by
    rw [Pseudofunctor.StrongTrans.categoryStruct_id_app, Cat.Hom.id_toFunctor]
    infer_instance
  isEquivalence_mapLeft_app β (𝟙 F) e U

end TauCeti.Stack.twoFiberProduct
