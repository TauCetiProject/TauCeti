/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.RightEquiv

/-!
# Changing the right leg of a site-level 2-fibre product

A strong transformation of the right leg and an invertible triangle over the common target
induce a comparison of 2-fibre products. When the transformation is a fibrewise equivalence,
so is the comparison. This lets a chosen 2-fibre product serve as a leg of another pullback
without fixing its presentation.
-/

public section

open CategoryTheory Bicategory Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.Stack.twoFiberProduct

universe u' v' v u

variable {C : Type u} [Category.{v} C]
  {F G G' H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}}
  (α : F ⟶ H) {β' : G' ⟶ H} {β : G ⟶ H} (κ : G' ⟶ G) (e : β' ≅ κ ≫ β)

/-- The 2-cell over the common target obtained by pasting the pullback comparison with the
triangle on the right. -/
def mapRightSquareIso : fst α β' ≫ α ≅ (snd α β' ≫ κ) ≫ β :=
  iso α β' ≪≫ whiskerLeftIso (snd α β') e ≪≫ (α_ _ _ _).symm

/-- Change the right factor of the 2-fibre product using an invertible triangle. -/
def mapRight : twoFiberProduct α β' ⟶ twoFiberProduct α β :=
  lift α β (fst α β') (snd α β' ≫ κ) (mapRightSquareIso α κ e)

/-- The left projection is preserved by the comparison. -/
def mapRightCompFst : mapRight α κ e ≫ fst α β ≅ fst α β' :=
  liftCompFst α β (fst α β') (snd α β' ≫ κ) (mapRightSquareIso α κ e)

/-- The right projection of the comparison is the original right projection followed by
the chosen map of right-hand factors. -/
def mapRightCompSnd : mapRight α κ e ≫ snd α β ≅ snd α β' ≫ κ :=
  liftCompSnd α β (fst α β') (snd α β' ≫ κ) (mapRightSquareIso α κ e)

/-- On each fibre, the comparison 2-cell pastes the original structure isomorphism with the
component of the invertible triangle. -/
lemma mapRightSquareIso_hom_app (U : LocallyDiscrete Cᵒᵖ)
    (x : (twoFiberProduct α β').obj U) :
    ((mapRightSquareIso α κ e).hom.as.app U).toNatTrans.app x =
      x.iso.hom ≫ (e.hom.as.app U).toNatTrans.app x.snd := by
  change x.iso.hom ≫ _ ≫ 𝟙 _ = _
  exact congrArg (x.iso.hom ≫ ·) (Category.comp_id _)

/-- The component of the site-level comparison is naturally isomorphic to the categorical
right-leg comparison. -/
def mapRightAppIso (U : LocallyDiscrete Cᵒᵖ) :
    CategoricalPullback.mapRight (α.app U).toFunctor (κ.app U).toFunctor
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e U)) ≅
      ((mapRight α κ e).app U).toFunctor := by
  refine NatIso.ofComponents (fun x ↦ CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_) ?_
  · let E := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e U)
    change (α.app U).toFunctor.map (𝟙 x.fst) ≫
        ((mapRightSquareIso α κ e).hom.as.app U).toNatTrans.app x =
      (x.iso.hom ≫ (E.app x.snd).hom) ≫
        (β.app U).toFunctor.map (𝟙 ((κ.app U).toFunctor.obj x.snd))
    have he : (E.app x.snd).hom = (e.hom.as.app U).toNatTrans.app x.snd :=
      congrArg (fun m ↦ m.toNatTrans.app x.snd) (Pseudofunctor.StrongTrans.isoApp_hom e U)
    erw [Functor.map_id, Category.id_comp, Functor.map_id, Category.comp_id,
      mapRightSquareIso_hom_app, he]
  · intro x y f
    apply CategoricalPullback.hom_ext
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm

instance isEquivalence_mapRight_app (U : LocallyDiscrete Cᵒᵖ)
    [(κ.app U).toFunctor.IsEquivalence] : ((mapRight α κ e).app U).toFunctor.IsEquivalence :=
  (Functor.isEquivalence_iff_of_iso (mapRightAppIso α κ e U)).1
    (CategoricalPullback.isEquivalence_mapRight (α.app U).toFunctor (κ.app U).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e U)))

end TauCeti.Stack.twoFiberProduct
