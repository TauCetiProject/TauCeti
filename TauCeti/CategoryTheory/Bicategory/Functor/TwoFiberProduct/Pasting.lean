/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Lifting maps along the pasting law for 2-fibre products

Let `α : F ⟶ H`, `β : G ⟶ H` and `γ : K ⟶ F` be strong transformations of category-valued
pseudofunctors. The pasting law `twoFiberProduct.pullbackRightPullbackFst` compares
`twoFiberProduct γ (fst α β)` with `twoFiberProduct (γ ≫ α) β`. This file lifts maps into
`twoFiberProduct (γ ≫ α) β` along the pasting equivalence, and compares the projections of the lift
with those of the original map.

## Main declarations

* `TauCeti.Stack.twoFiberProduct.pastingLift`: the lift of a map into `twoFiberProduct (γ ≫ α) β` to
  `twoFiberProduct γ (fst α β)`, with `pastingLiftComp`, `pastingLiftCompFst` and
  `pastingLiftCompSndCompSnd`.
-/

public section

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.Stack.twoFiberProduct

universe u' v' v u

variable {C : Type u} [Category.{v} C]
  {F G H K : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}}
  (α : F ⟶ H) (β : G ⟶ H) (γ : K ⟶ F)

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
