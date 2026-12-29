/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv

/-!
# The pasting law on the left for site-level 2-fibre products

The pasting law `twoFiberProduct.pullbackRightPullbackFst` identifies `K ×_F (F ×_H G)` with
`K ×_H G`. This file transports it along the interchange of the factors `twoFiberProduct.swap`, and
identifies `(F ×_H G) ×_G K` with `F ×_H K`, compatibly with the projection to `K`.

## Main declarations

* `TauCeti.Stack.twoFiberProduct.pullbackLeftPullbackSnd`: the comparison
  `(F ×_H G) ×_G K ⟶ F ×_H K`, whose components are equivalences.
* `TauCeti.Stack.twoFiberProduct.pullbackLeftPullbackSndCompSnd`: its compatibility with the second
  projections.
-/

public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.Stack.twoFiberProduct

universe u' v' v u

variable {C : Type u} [Category.{v} C]
  {F G H K : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}}

/-- The first projection after the pasting comparison `pullbackRightPullbackFst` is the first
projection. -/
def pullbackRightPullbackFstCompFst (α : F ⟶ H) (β : G ⟶ H) (γ : K ⟶ F) :
    pullbackRightPullbackFst α β γ ≫ fst (γ ≫ α) β ≅ fst γ (fst α β) :=
  liftCompFst (γ ≫ α) β _ _ (pullbackRightPullbackFstSquareIso α β γ)

variable (α : F ⟶ H) (β : G ⟶ H) (γ : K ⟶ G)

/-- **The pasting law on the left.** The comparison `(F ×_H G) ×_G K ⟶ F ×_H K`. Its components are
equivalences (`isEquivalence_pullbackLeftPullbackSnd_app`). -/
def pullbackLeftPullbackSnd : twoFiberProduct (snd α β) γ ⟶ twoFiberProduct α (γ ≫ β) :=
  swap (snd α β) γ ≫ mapRight γ (swap α β) (swapCompFst α β).symm ≫
    pullbackRightPullbackFst β α γ ≫ swap (γ ≫ β) α

/-- The second projection after the pasting comparison `pullbackLeftPullbackSnd` is the second
projection. -/
def pullbackLeftPullbackSndCompSnd :
    pullbackLeftPullbackSnd α β γ ≫ snd α (γ ≫ β) ≅ snd (snd α β) γ :=
  α_ _ _ _ ≪≫ whiskerLeftIso (swap (snd α β) γ)
    (α_ _ _ _ ≪≫ whiskerLeftIso (mapRight γ (swap α β) (swapCompFst α β).symm)
      (α_ _ _ _ ≪≫ whiskerLeftIso (pullbackRightPullbackFst β α γ) (swapCompSnd (γ ≫ β) α) ≪≫
        pullbackRightPullbackFstCompFst β α γ) ≪≫
      mapRightCompFst γ (swap α β) (swapCompFst α β).symm) ≪≫
    swapCompFst (snd α β) γ

instance isEquivalence_pullbackLeftPullbackSnd_app (U : LocallyDiscrete Cᵒᵖ) :
    ((pullbackLeftPullbackSnd α β γ).app U).toFunctor.IsEquivalence := by
  unfold pullbackLeftPullbackSnd
  infer_instance

end TauCeti.Stack.twoFiberProduct
