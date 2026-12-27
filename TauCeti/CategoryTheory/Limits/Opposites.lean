/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Opposites
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products

/-!
# Limits in the opposite category, as functors

For a functor `G : Jᵒᵖ ⥤ C`, Mathlib identifies the limit of `G.rightOp : J ⥤ Cᵒᵖ` with the opposite
of the colimit of `G` (`CategoryTheory.Limits.limitRightOpIsoOpColimit`). This file shows that for
`G = F.leftOp` the isomorphism is natural in `F : J ⥤ Cᵒᵖ`, which gives an isomorphism of functors
`(J ⥤ Cᵒᵖ) ⥤ Cᵒᵖ` (`CategoryTheory.Limits.limIsoOpColim`). It also records that `Cᵒᵖ` has countable
products when `C` has countable coproducts
(`CategoryTheory.Limits.hasCountableProducts_opposite`).
-/

public section

noncomputable section

namespace CategoryTheory.Limits

open Opposite

variable (C : Type*) [Category* C]

/-- The limit of a functor `F : J ⥤ Cᵒᵖ` is the opposite of the colimit of `F.leftOp : Jᵒᵖ ⥤ C`,
naturally in `F`. Its components are Mathlib's isomorphisms `limitRightOpIsoOpColimit F.leftOp`:
`F.leftOp.rightOp` is `F` by definition, and the values of the two functors at `F` are `limit F` and
`op (colimit F.leftOp)` by definition. -/
def limIsoOpColim (J : Type*) [Category* J] [HasColimitsOfShape Jᵒᵖ C] :
    (lim : (J ⥤ Cᵒᵖ) ⥤ Cᵒᵖ) ≅ (Functor.leftOpRightOpEquiv J C).inverse ⋙ colim.op :=
  NatIso.ofComponents (fun F ↦ limitRightOpIsoOpColimit F.leftOp) fun {F G} f ↦ by
    have hπ (j : J) : limMap f ≫ limit.π G.leftOp.rightOp j =
        limit.π F.leftOp.rightOp j ≫ f.app j := limMap_π f j
    have h : limMap f ≫ (limitRightOpIsoOpColimit G.leftOp).hom =
        (limitRightOpIsoOpColimit F.leftOp).hom ≫ (colimMap (NatTrans.leftOp f)).op :=
      Quiver.Hom.unop_inj <| colimit.hom_ext fun j ↦ Quiver.Hom.op_inj <| by simp [hπ]
    exact h

variable {C} {J : Type*} [Category* J] [HasColimitsOfShape Jᵒᵖ C]

/-- Under `limIsoOpColim`, the opposites of the inclusions in the colimit are the projections of the
limit. -/
@[simp]
lemma limIsoOpColim_hom_app_comp_ι (F : J ⥤ Cᵒᵖ) (j : Jᵒᵖ) :
    (limIsoOpColim C J).hom.app F ≫ (colimit.ι F.leftOp j).op = limit.π F j.unop :=
  limitRightOpIsoOpColimit_hom_comp_ι F.leftOp j

/-- The version of `limIsoOpColim_hom_app_comp_ι` for longer composites. -/
-- The attribute `reassoc` does not produce this statement: the target of the component of
-- `limIsoOpColim` is `op (colimit F.leftOp)` only after unfolding `Functor.leftOpRightOpEquiv`, so
-- `simp` cannot reassociate the composite.
@[simp]
lemma limIsoOpColim_hom_app_comp_ι_assoc (F : J ⥤ Cᵒᵖ) (j : Jᵒᵖ) {Z : Cᵒᵖ}
    (h : op (F.leftOp.obj j) ⟶ Z) :
    (limIsoOpColim C J).hom.app F ≫ (colimit.ι F.leftOp j).op ≫ h = limit.π F j.unop ≫ h :=
  limitRightOpIsoOpColimit_hom_comp_ι_assoc F.leftOp j h

/-- Under the inverse of `limIsoOpColim`, the projections of the limit are the opposites of the
inclusions in the colimit. -/
@[reassoc (attr := simp)]
lemma limIsoOpColim_inv_app_comp_π (F : J ⥤ Cᵒᵖ) (j : J) :
    (limIsoOpColim C J).inv.app F ≫ limit.π F j = (colimit.ι F.leftOp (op j)).op :=
  limitRightOpIsoOpColimit_inv_comp_π F.leftOp j

variable (C) in
/-- The opposite of a category with countable coproducts has countable products. -/
instance hasCountableProducts_opposite [HasCountableCoproducts C] : HasCountableProducts Cᵒᵖ where
  out _ _ := inferInstance

end CategoryTheory.Limits
