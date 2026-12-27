/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.EtaleChart.Basic
public import TauCeti.Algebra.Category.CommAlgCat.HodgePair.UnivPoint
public import TauCeti.CategoryTheory.ObjectProperty.Extensions

/-!
# Charting subfunctors on Hodge pairs

The dévissage step of the Künneth formula: for a charting subfunctor `V` of a functor of points
`F`, the restriction of `ℤ[V]` to Hodge pairs along the square-zero extensions lies in every
closed class that contains the free functors on the corepresentable functors. On a chart it is
`ℤ[h_R]` for the algebra `R` of the chart, whose coordinates are formally étale, so its
restriction is a free functor on a corepresentable functor of Hodge pairs.

## Main results

* `TauCeti.CommAlgCat.HodgePair.prop_sqZeroExt_free_of_isChartingSubfunctor`: `ℤ[V]` restricted to
  Hodge pairs lies in every closed class containing the free functors on corepresentable functors.

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6`, file
  `src/Lib/Cohomology/Hodge/Kunneth.lean` (declarations `New.Variety.cross_comp_eq_comp_cross`,
  `New.Variety.bijective_lerayHirsch_reprBy`, `New.Variety.kunneth`); Apache 2.0, Copyright 2026
  Anthropic, PBC. The statements are adapted from these declarations.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace TauCeti.CommAlgCat.HodgePair

open FunctorOfPoints

variable {k : Type u} [CommRing k]

/-- Restricted to Hodge pairs along the square-zero extensions, `ℤ[V]` for a charting subfunctor
`V` lies in every closed class that contains the free functors on all corepresentable functors. -/
theorem prop_sqZeroExt_free_of_isChartingSubfunctor {F : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u}
    {V : Subfunctor F} (hV : IsChartingSubfunctor V)
    (P : ObjectProperty (HodgePair.{u} k ⥤ AddCommGrpCat.{u})) [P.IsClosedClass]
    (hP : ∀ c : HodgePair.{u} k, P (coyoneda.obj (op c) ⋙ AddCommGrpCat.free)) :
    P (sqZeroExt ⋙ (V.whiskerLeft (opOp _)).toFunctor ⋙ AddCommGrpCat.free) := by
  let W := (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (sqZeroExt (k := k))
  have : PreservesFiniteLimits W := ⟨fun _ ↦ inferInstance⟩
  have : PreservesFiniteColimits W := ⟨fun _ ↦ inferInstance⟩
  refine hV.prop_free (P.inverseImage W) fun d c _ H e ↦ ?_
  let u := univPointCorepresentableBy
    (RingHom.FormallyEtale.aeval_comp_equiv c.etale_aeval.formallyEtale Equiv.ulift)
  exact P.prop_of_iso (Functor.isoWhiskerRight u.toIso AddCommGrpCat.free ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight e.toIso _)) (hP _)

end TauCeti.CommAlgCat.HodgePair
