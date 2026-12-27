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

For a functor `F : J ⥤ Cᵒᵖ`, Mathlib identifies the colimit of `F.leftOp : Jᵒᵖ ⥤ C` with the
unopposite of the limit of `F` (`CategoryTheory.Limits.colimitLeftOpIsoUnopLimit`). This file reads
it as an isomorphism `limit F ≅ op (colimit F.leftOp)` in `Cᵒᵖ`
(`CategoryTheory.Limits.limitIsoOpColimitLeftOp`), and shows that it is natural in `F`, which gives
an isomorphism of functors `(J ⥤ Cᵒᵖ) ⥤ Cᵒᵖ` (`CategoryTheory.Limits.limIsoOpColim`). It also
records that `Cᵒᵖ` has countable products when `C` has countable coproducts
(`CategoryTheory.Limits.hasCountableProducts_opposite`).
-/

public section

noncomputable section

namespace CategoryTheory.Limits

open Opposite

variable (C : Type*) [Category* C]

section

variable {C} {J : Type*} [Category* J] (F : J ⥤ Cᵒᵖ) [HasLimit F]

/-- The limit of a functor `F : J ⥤ Cᵒᵖ` is the opposite of the colimit of `F.leftOp : Jᵒᵖ ⥤ C`.
For the naturality in `F` see `limIsoOpColim`. -/
def limitIsoOpColimitLeftOp : limit F ≅ op (colimit F.leftOp) :=
  (colimitLeftOpIsoUnopLimit F).op

/-- Under `limitIsoOpColimitLeftOp`, the opposites of the inclusions in the colimit are the
projections of the limit. -/
@[reassoc (attr := simp)]
lemma limitIsoOpColimitLeftOp_hom_comp_ι (j : Jᵒᵖ) :
    (limitIsoOpColimitLeftOp F).hom ≫ (colimit.ι F.leftOp j).op = limit.π F j.unop :=
  Quiver.Hom.unop_inj <| by simp [limitIsoOpColimitLeftOp]

/-- Under the inverse of `limitIsoOpColimitLeftOp`, the projections of the limit are the opposites
of the inclusions in the colimit. -/
@[reassoc (attr := simp)]
lemma limitIsoOpColimitLeftOp_inv_comp_π (j : J) :
    (limitIsoOpColimitLeftOp F).inv ≫ limit.π F j = (colimit.ι F.leftOp (op j)).op :=
  Quiver.Hom.unop_inj <| by simp [limitIsoOpColimitLeftOp]

end

/-- The limit of a functor `F : J ⥤ Cᵒᵖ` is the opposite of the colimit of `F.leftOp : Jᵒᵖ ⥤ C`,
naturally in `F`. Its components are the isomorphisms `limitIsoOpColimitLeftOp F`: the values of the
two functors at `F` are `limit F` and `op (colimit F.leftOp)` by definition. -/
def limIsoOpColim (J : Type*) [Category* J] [HasColimitsOfShape Jᵒᵖ C] :
    (lim : (J ⥤ Cᵒᵖ) ⥤ Cᵒᵖ) ≅ (Functor.leftOpRightOpEquiv J C).inverse ⋙ colim.op :=
  NatIso.ofComponents (fun F ↦ limitIsoOpColimitLeftOp F) fun {F G} f ↦ by
    have h : limMap f ≫ (limitIsoOpColimitLeftOp G).hom =
        (limitIsoOpColimitLeftOp F).hom ≫ (colimMap (NatTrans.leftOp f)).op :=
      Quiver.Hom.unop_inj <| colimit.hom_ext fun j ↦ Quiver.Hom.op_inj <| by simp
    exact h

variable {C} {J : Type*} [Category* J] [HasColimitsOfShape Jᵒᵖ C]

/-- Under `limIsoOpColim`, the opposites of the inclusions in the colimit are the projections of the
limit. -/
@[simp]
lemma limIsoOpColim_hom_app_comp_ι (F : J ⥤ Cᵒᵖ) (j : Jᵒᵖ) :
    (limIsoOpColim C J).hom.app F ≫ (colimit.ι F.leftOp j).op = limit.π F j.unop :=
  limitIsoOpColimitLeftOp_hom_comp_ι F j

/-- The version of `limIsoOpColim_hom_app_comp_ι` for longer composites. -/
-- The attribute `reassoc` does not produce this statement: the target of the component of
-- `limIsoOpColim` is `op (colimit F.leftOp)` only after unfolding `Functor.leftOpRightOpEquiv`, so
-- `simp` cannot reassociate the composite.
@[simp]
lemma limIsoOpColim_hom_app_comp_ι_assoc (F : J ⥤ Cᵒᵖ) (j : Jᵒᵖ) {Z : Cᵒᵖ}
    (h : op (F.leftOp.obj j) ⟶ Z) :
    (limIsoOpColim C J).hom.app F ≫ (colimit.ι F.leftOp j).op ≫ h = limit.π F j.unop ≫ h :=
  limitIsoOpColimitLeftOp_hom_comp_ι_assoc F j h

/-- Under the inverse of `limIsoOpColim`, the projections of the limit are the opposites of the
inclusions in the colimit. -/
@[reassoc (attr := simp)]
lemma limIsoOpColim_inv_app_comp_π (F : J ⥤ Cᵒᵖ) (j : J) :
    (limIsoOpColim C J).inv.app F ≫ limit.π F j = (colimit.ι F.leftOp (op j)).op :=
  limitIsoOpColimitLeftOp_inv_comp_π F j

variable (C) in
/-- The opposite of a category with countable coproducts has countable products. -/
instance hasCountableProducts_opposite [HasCountableCoproducts C] : HasCountableProducts Cᵒᵖ where
  out _ _ := inferInstance

end CategoryTheory.Limits
