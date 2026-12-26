/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Limits.Opposites
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products

/-!
# Exactness of limits in the opposite category

Limits of shape `J` in `Cᵒᵖ` are colimits of shape `Jᵒᵖ` in `C`
(`CategoryTheory.Limits.limIsoOpColim`), so the former are exact when the latter are
(`CategoryTheory.Limits.hasExactLimitsOfShape_opposite`). In particular countable products are
exact in `Cᵒᵖ` when countable coproducts are exact in `C`
(`CategoryTheory.Limits.countableAB4Star_opposite`). This lets one deduce statements about
coproducts from statements about products.
-/

public section

noncomputable section

namespace CategoryTheory.Limits

open Opposite

variable (C : Type*) [Category* C]

/-- The limit of a functor `F : J ⥤ Cᵒᵖ` is the opposite of the colimit of `F.leftOp : Jᵒᵖ ⥤ C`,
naturally in `F`: both functors are right adjoint to the constant functor. -/
def limIsoOpColim (J : Type*) [Category* J] [HasColimitsOfShape Jᵒᵖ C] :
    (lim : (J ⥤ Cᵒᵖ) ⥤ Cᵒᵖ) ≅ (Functor.leftOpRightOpEquiv J C).inverse ⋙ colim.op :=
  constLimAdj.rightAdjointUniq <|
    (colimConstAdj.op.comp (Functor.leftOpRightOpEquiv J C).toAdjunction).ofNatIsoLeft <|
      -- Both functors send `X` to the constant functor at `X`, so the components are identities.
      NatIso.ofComponents (fun X ↦ NatIso.ofComponents fun j ↦ Iso.refl _) fun f ↦ by
        ext j : 2
        exact (Category.comp_id f).trans (Category.id_comp f).symm

/-- Limits of shape `J` are exact in `Cᵒᵖ` when colimits of shape `Jᵒᵖ` are exact in `C`. -/
theorem hasExactLimitsOfShape_opposite (J : Type*) [Category* J] [HasColimitsOfShape Jᵒᵖ C]
    [HasExactColimitsOfShape Jᵒᵖ C] : HasExactLimitsOfShape J Cᵒᵖ where
  preservesFiniteColimits :=
    have := preservesFiniteColimits_op (colim : (Jᵒᵖ ⥤ C) ⥤ C)
    have := comp_preservesFiniteColimits (Functor.leftOpRightOpEquiv J C).inverse
      (colim : (Jᵒᵖ ⥤ C) ⥤ C).op
    preservesFiniteColimits_of_natIso (limIsoOpColim C J).symm

/-- The opposite of a category with countable coproducts has countable products. -/
instance hasCountableProducts_opposite [HasCountableCoproducts C] : HasCountableProducts Cᵒᵖ where
  out _ _ := inferInstance

/-- Countable products are exact in `Cᵒᵖ` when countable coproducts are exact in `C`. -/
instance countableAB4Star_opposite [HasCountableCoproducts C] [CountableAB4 C] :
    CountableAB4Star Cᵒᵖ where
  ofShape J _ :=
    have : HasColimitsOfShape (Discrete J)ᵒᵖ C :=
      hasColimitsOfShape_of_equivalence (Discrete.opposite J).symm
    have := HasExactColimitsOfShape.of_domain_equivalence C (Discrete.opposite J).symm
    hasExactLimitsOfShape_opposite C (Discrete J)

end CategoryTheory.Limits
