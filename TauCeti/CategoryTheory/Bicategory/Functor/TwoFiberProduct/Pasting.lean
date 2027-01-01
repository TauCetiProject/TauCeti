/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Pasting 2-fibre products

Let `α : F ⟶ H`, `β : G ⟶ H` and `γ : K ⟶ F` be strong transformations of category-valued
pseudofunctors. The pasting law `twoFiberProduct.pullbackRightPullbackFst` compares
`twoFiberProduct γ (fst α β)` with `twoFiberProduct (γ ≫ α) β`. This file gives the versions in
which the 2-fibre product of `α` and `β` is the left factor, and compares their projections. It also
lifts maps into `twoFiberProduct (γ ≫ α) β` along the pasting equivalence, and compares the
projections of the lift with those of the original map.

## Main declarations

* `TauCeti.Stack.twoFiberProduct.pullbackLeftPullbackFst`: the comparison
  `twoFiberProduct (fst α β) γ ⟶ twoFiberProduct (γ ≫ α) β`, whose components are equivalences.
* `TauCeti.Stack.twoFiberProduct.pullbackLeftPullbackFstSwap`: the comparison
  `twoFiberProduct (fst α β) γ ⟶ twoFiberProduct β (γ ≫ α)`, whose components are equivalences.
* `TauCeti.Stack.twoFiberProduct.pastingLift`: the lift of a map into `twoFiberProduct (γ ≫ α) β` to
  `twoFiberProduct γ (fst α β)`, with `pastingLiftComp`, `pastingLiftCompFst` and
  `pastingLiftCompSndCompSnd`.
-/

public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.Stack.twoFiberProduct

universe u' v' v u

variable {C : Type u} [Category.{v} C]
  {F G H K : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}}
  (α : F ⟶ H) (β : G ⟶ H) (γ : K ⟶ F)

/-- The pasting law `(F ×_H G) ×_F K ⟶ K ×_H G`, with the 2-fibre product of `α` and `β` as the
left factor. Its components are equivalences (`isEquivalence_pullbackLeftPullbackFst_app`). -/
def pullbackLeftPullbackFst : twoFiberProduct (fst α β) γ ⟶ twoFiberProduct (γ ≫ α) β :=
  swap (fst α β) γ ≫ pullbackRightPullbackFst α β γ

/-- The first projection after `pullbackLeftPullbackFst` is the projection to `K`. -/
def pullbackLeftPullbackFstCompFst :
    pullbackLeftPullbackFst α β γ ≫ fst (γ ≫ α) β ≅ snd (fst α β) γ :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (pullbackRightPullbackFstCompFst α β γ) ≪≫ swapCompFst _ γ

/-- The second projection after `pullbackLeftPullbackFst` is the composite of the projections
`twoFiberProduct (fst α β) γ ⟶ twoFiberProduct α β ⟶ G`. -/
def pullbackLeftPullbackFstCompSnd :
    pullbackLeftPullbackFst α β γ ≫ snd (γ ≫ α) β ≅ fst (fst α β) γ ≫ snd α β :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (pullbackRightPullbackFstCompSnd α β γ) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (swapCompSnd _ γ) _

instance isEquivalence_pullbackLeftPullbackFst_app (X : LocallyDiscrete Cᵒᵖ) :
    ((pullbackLeftPullbackFst α β γ).app X).toFunctor.IsEquivalence := by
  rw [pullbackLeftPullbackFst]
  infer_instance

/-- The pasting law `(F ×_H G) ×_F K ⟶ G ×_H K`: `pullbackLeftPullbackFst` followed by the
interchange of the factors. Its components are equivalences
(`isEquivalence_pullbackLeftPullbackFstSwap_app`). -/
def pullbackLeftPullbackFstSwap : twoFiberProduct (fst α β) γ ⟶ twoFiberProduct β (γ ≫ α) :=
  pullbackLeftPullbackFst α β γ ≫ swap (γ ≫ α) β

/-- The first projection after `pullbackLeftPullbackFstSwap` is the composite of the projections
`twoFiberProduct (fst α β) γ ⟶ twoFiberProduct α β ⟶ G`. -/
def pullbackLeftPullbackFstSwapCompFst :
    pullbackLeftPullbackFstSwap α β γ ≫ fst β (γ ≫ α) ≅ fst (fst α β) γ ≫ snd α β :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (swapCompFst (γ ≫ α) β) ≪≫ pullbackLeftPullbackFstCompSnd α β γ

/-- The second projection after `pullbackLeftPullbackFstSwap` is the projection to `K`. -/
def pullbackLeftPullbackFstSwapCompSnd :
    pullbackLeftPullbackFstSwap α β γ ≫ snd β (γ ≫ α) ≅ snd (fst α β) γ :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (swapCompSnd (γ ≫ α) β) ≪≫ pullbackLeftPullbackFstCompFst α β γ

instance isEquivalence_pullbackLeftPullbackFstSwap_app (X : LocallyDiscrete Cᵒᵖ) :
    ((pullbackLeftPullbackFstSwap α β γ).app X).toFunctor.IsEquivalence := by
  rw [pullbackLeftPullbackFstSwap]
  infer_instance

section pastingLift

variable {M : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}}
  (L : M ⟶ twoFiberProduct (γ ≫ α) β)

/-- The lift of a map `L : M ⟶ K ×_H G` to `K ×_F (F ×_H G)`: the composite of `L` with an inverse
of the pasting equivalence `pullbackRightPullbackFst`. -/
noncomputable def pastingLift : M ⟶ twoFiberProduct γ (fst α β) :=
  L ≫ (pullbackRightPullbackFst α β γ).equivalenceOfIsEquivalence.inv

/-- The lift `pastingLift` followed by the pasting equivalence is the original map. -/
noncomputable def pastingLiftComp : pastingLift α β γ L ≫ pullbackRightPullbackFst α β γ ≅ L :=
  -- The inverse of `equivalenceOfIsEquivalence.symm` is `pullbackRightPullbackFst α β γ` by
  -- definition (`Equivalence.symm_inv`, `equivalenceOfIsEquivalence_hom`).
  (pullbackRightPullbackFst α β γ).equivalenceOfIsEquivalence.symm.compCompInvIso L

/-- The first projection of the lift is that of the original map. -/
noncomputable def pastingLiftCompFst :
    pastingLift α β γ L ≫ fst γ (fst α β) ≅ L ≫ fst (γ ≫ α) β :=
  whiskerLeftIso _ (pullbackRightPullbackFstCompFst α β γ).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (pastingLiftComp α β γ L) _

/-- The projection of the lift to `G` is the second projection of the original map. -/
noncomputable def pastingLiftCompSndCompSnd :
    (pastingLift α β γ L ≫ snd γ (fst α β)) ≫ snd α β ≅ L ≫ snd (γ ≫ α) β :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (pullbackRightPullbackFstCompSnd α β γ).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (pastingLiftComp α β γ L) _

instance isEquivalence_pastingLift_app (X : LocallyDiscrete Cᵒᵖ)
    [(L.app X).toFunctor.IsEquivalence] :
    ((pastingLift α β γ L).app X).toFunctor.IsEquivalence := by
  rw [pastingLift]
  infer_instance

end pastingLift

end TauCeti.Stack.twoFiberProduct

end
