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
`twoFiberProduct γ (fst α β)` with `twoFiberProduct (γ ≫ α) β`. This file gives the version in
which the 2-fibre product of `α` and `β` is the left factor, and compares its projections; see
`twoFiberProduct.pullbackLeftPullbackSnd` for the one along the second projection. It also lifts
maps into `twoFiberProduct (γ ≫ α) β` along the pasting equivalence, and compares the projections
of the lift with those of the original map.

## Main declarations

* `TauCeti.Stack.twoFiberProduct.pullbackLeftPullbackFst`: the comparison
  `twoFiberProduct (fst α β) γ ⟶ twoFiberProduct (γ ≫ α) β`, whose components are equivalences,
  with `pullbackLeftPullbackFstCompFst` and `pullbackLeftPullbackFstCompSnd` for the projections.
* `TauCeti.Stack.twoFiberProduct.pullbackLeftPullbackFstSquareIso`,
  `TauCeti.Stack.twoFiberProduct.whiskerLeft_pullbackLeftPullbackFst_iso_hom`: the pasted `2`-cell,
  and its identification with the structure `2`-cell restricted along the comparison.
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
