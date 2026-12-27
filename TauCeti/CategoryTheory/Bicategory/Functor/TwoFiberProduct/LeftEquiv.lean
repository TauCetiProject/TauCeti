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

/-- The comparison sends an object `(x, y, i)` to `(κ x, y, i')`, where `i' : α (κ x) ≅ β y` is the
inverse of the component of `e` at `x` followed by `i`. -/
@[simp]
lemma mapLeft_app_toFunctor_obj (U : LocallyDiscrete Cᵒᵖ) (x : (twoFiberProduct α' β).obj U) :
    ((mapLeft β κ e).app U).toFunctor.obj x =
      ⟨(κ.app U).toFunctor.obj x.fst, x.snd,
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e U)).symm.app x.fst ≪≫ x.iso⟩ := by
  -- The three factors of `mapLeft` are induced by the universal property, so their components are
  -- the functors `liftApp` (`lift_app_toFunctor`), and the component of a composite is by
  -- definition the composite of the components.
  have h : ((mapLeft β κ e).app U).toFunctor.obj x =
      (liftApp α β (snd β α) (fst β α) (iso β α).symm U).obj
        ((liftApp β α (fst β α') (snd β α' ≫ κ) (mapRightSquareIso β κ e) U).obj
          ((liftApp β α' (snd α' β) (fst α' β) (iso α' β).symm U).obj x)) := by
    rw [mapLeft, ← mapRight_app_toFunctor]
    rfl
  rw [h]
  -- The two components agree by definition of `liftApp`. Compare the inverses of the structure
  -- isomorphisms.
  refine congrArg (CategoricalPullback.mk _ _) (Iso.symm_bijective.injective (Iso.ext ?_))
  refine (mapRightSquareIso_hom_app β κ e U _).trans ?_
  exact congrArg (x.iso.inv ≫ ·)
    (congrArg (fun m ↦ m.toNatTrans.app x.fst) (Pseudofunctor.StrongTrans.isoApp_hom e U)).symm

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
