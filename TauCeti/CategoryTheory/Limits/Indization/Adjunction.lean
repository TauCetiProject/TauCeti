/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
public import Mathlib.CategoryTheory.Limits.Indization.Category

/-!
# The left adjoint of the embedding into the ind-category

If `E` has filtered colimits, the embedding `Ind.yoneda : E ⥤ Ind E` has a left adjoint, which
sends an ind-object to its colimit in `E`.

## Main results

* `CategoryTheory.Ind.isRightAdjoint_yoneda`: `Ind.yoneda` is a right adjoint.

## References

* M. Kashiwara, P. Schapira, *Categories and sheaves*, Section 6.3.
-/

public section

universe v u

open CategoryTheory Limits

namespace CategoryTheory.Ind

/-- If `E` has filtered colimits, the embedding of `E` into its ind-category has a left adjoint:
the colimit of an ind-object. -/
instance isRightAdjoint_yoneda {E : Type u} [Category.{v} E]
    [HasFilteredColimitsOfSize.{v, v} E] : (Ind.yoneda (C := E)).IsRightAdjoint := by
  refine Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top (top_unique fun A _ ↦ ?_)
  refine Functor.leftAdjointObjIsDefined_of_isColimit
    ((colimit.isColimit (A.presentation.F ⋙ Ind.yoneda)).extendIso
      (Ind.colimitPresentationCompYoneda A).hom) fun i ↦ ?_
  exact Functor.CorepresentableBy.isCorepresentable (X := A.presentation.F.obj i)
    { homEquiv := Ind.yoneda.fullyFaithful.homEquiv
      homEquiv_comp := fun _ _ ↦ Ind.yoneda.map_comp _ _ }

end CategoryTheory.Ind
