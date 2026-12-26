/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Finite products over a base

Let `P` be a property of morphisms that contains the identities and is stable under composition and
base change. Then the objects over `S` whose structure morphism has `P` are closed under finite
products in `Over S`
(`CategoryTheory.MorphismProperty.isClosedUnderFiniteProducts_overObj`).

Mathlib has the closure under pullbacks in `Over S`
(`CategoryTheory.Over.closedUnderLimitsOfShape_pullback`), which also needs a cancellation property.
Finite products do not need it, so the result applies to quasi-compact morphisms.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace CategoryTheory.MorphismProperty

/-- The objects over `S` whose structure morphism has `P` are closed under finite products. -/
instance isClosedUnderFiniteProducts_overObj {C : Type*} [Category* C] [HasPullbacks C]
    (P : MorphismProperty C) (S : C) [P.IsMultiplicative] [P.IsStableUnderBaseChange] :
    (P.overObj (X := S)).IsClosedUnderFiniteProducts := by
  let _ := Over.cartesianMonoidalCategory S
  have h : (P.overObj (X := S)).IsClosedUnderBinaryProducts := .mk' (by
    rintro _ ⟨F, hF⟩
    let e : F.obj ⟨.left⟩ ⊗ F.obj ⟨.right⟩ ≅ limit F :=
      IsLimit.conePointsIsoOfNatIso (tensorProductIsBinaryProduct (F.obj ⟨.left⟩) (F.obj ⟨.right⟩))
        (limit.isLimit F) (diagramIsoPair F).symm
    refine (P.overObj (X := S)).prop_of_iso e ?_
    -- The structure morphism of the product is the first projection followed by that of the factor.
    exact P.comp_mem _ _ (P.pullback_fst _ _ (hF ⟨.right⟩)) (hF ⟨.left⟩))
  exact .mk'

end CategoryTheory.MorphismProperty
