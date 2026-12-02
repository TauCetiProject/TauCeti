/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Opposites

/-!
# Whiskering and opposite categories

We transfer equivalences given by precomposition to opposite functor categories using
`Functor.leftOpRightOpEquiv`.
-/

public section

namespace CategoryTheory.Functor

open Opposite

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- If precomposition with `J` is an equivalence for functors valued in `Eᵒᵖ`,
then precomposition with `J.op` is an equivalence for functors valued in `E`. -/
theorem isEquivalence_whiskeringLeft_op (J : C ⥤ D)
    [((whiskeringLeft C D Eᵒᵖ).obj J).IsEquivalence] :
    ((whiskeringLeft Cᵒᵖ Dᵒᵖ E).obj J.op).IsEquivalence := by
  let restrictOp := (whiskeringLeft Cᵒᵖ Dᵒᵖ E).obj J.op
  let restrictionIso : restrictOp.op ⋙ (leftOpRightOpEquiv C E).functor ≅
      (leftOpRightOpEquiv D E).functor ⋙ (whiskeringLeft C D Eᵒᵖ).obj J :=
    NatIso.ofComponents (fun F ↦ rightOpCompOp J F.unop) (by
      intro F G α
      apply NatTrans.ext
      funext X
      dsimp only [restrictOp]
      simp only [Functor.comp_map, NatTrans.comp_app, rightOpCompOp_hom_app,
        leftOpRightOpEquiv_functor_map_app, Functor.op_map, Quiver.Hom.unop_op,
        whiskeringLeft_obj_map, whiskerLeft_app, Functor.op_obj]
      exact (Category.comp_id _).trans (Category.id_comp _).symm)
  have : (restrictOp.op ⋙ (leftOpRightOpEquiv C E).functor).IsEquivalence :=
    isEquivalence_of_iso restrictionIso.symm
  let := isEquivalence_of_comp_right restrictOp.op (leftOpRightOpEquiv C E).functor
  exact restrictOp.op.asEquivalence.unop.isEquivalence_functor

end CategoryTheory.Functor
