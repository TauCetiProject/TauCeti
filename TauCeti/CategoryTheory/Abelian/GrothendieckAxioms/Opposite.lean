/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import TauCeti.CategoryTheory.Limits.Opposites
import Mathlib.CategoryTheory.Limits.Preserves.Opposites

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

namespace CategoryTheory.Limits

variable (C : Type*) [Category* C]

/-- Limits of shape `J` are exact in `Cᵒᵖ` when colimits of shape `Jᵒᵖ` are exact in `C`. -/
theorem hasExactLimitsOfShape_opposite (J : Type*) [Category* J] [HasColimitsOfShape Jᵒᵖ C]
    [HasExactColimitsOfShape Jᵒᵖ C] : HasExactLimitsOfShape J Cᵒᵖ where
  preservesFiniteColimits :=
    have := preservesFiniteColimits_op (colim : (Jᵒᵖ ⥤ C) ⥤ C)
    have := comp_preservesFiniteColimits (Functor.leftOpRightOpEquiv J C).inverse
      (colim : (Jᵒᵖ ⥤ C) ⥤ C).op
    preservesFiniteColimits_of_natIso (limIsoOpColim C J).symm

/-- Countable products are exact in `Cᵒᵖ` when countable coproducts are exact in `C`. -/
instance countableAB4Star_opposite [HasCountableCoproducts C] [CountableAB4 C] :
    CountableAB4Star Cᵒᵖ where
  ofShape J _ :=
    have : HasColimitsOfShape (Discrete J)ᵒᵖ C :=
      hasColimitsOfShape_of_equivalence (Discrete.opposite J).symm
    have := HasExactColimitsOfShape.of_domain_equivalence C (Discrete.opposite J).symm
    hasExactLimitsOfShape_opposite C (Discrete J)

end CategoryTheory.Limits
