/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Opposites
public import TauCeti.CategoryTheory.Pro.Basic
import TauCeti.CategoryTheory.Limits.Indization.Adjunction

/-!
# The limit of a pro-object, and flattening of pro-objects

If `C` has cofiltered limits, the constant pro-object functor `C ⥤ Pro C` has a right adjoint,
which sends a presented pro-object to the limit of its presentation. Since `Pro C` has cofiltered
limits, this applies to pro-objects of pro-objects and gives the flattening functor
`Pro (Pro C) ⥤ Pro C`. The adjoint is the opposite of the left adjoint of `Ind.yoneda`.

## Main definitions

* `TauCeti.Pro.limitFunctor`: the right adjoint of `Pro.const`, for `C` with cofiltered limits.
* `TauCeti.Pro.constAdj`: the adjunction `Pro.const ⊣ Pro.limitFunctor`.
* `TauCeti.Pro.limitFunctorObjMkIso`: the value on a presented pro-object is the limit of the
  presentation, under the same hypothesis on `C`. It is natural in the presentation
  (`TauCeti.Pro.limitFunctor_map_lim_map_comp_limitFunctorObjMkIso_hom`) and identifies the counit
  of `constAdj` with the canonical comparison (`TauCeti.Pro.constAdj_counit_app_mk_π`).
* `TauCeti.Pro.flatten`: the flattening functor `Pro (Pro C) ⥤ Pro C`.

## References

* P. Scholze, *Étale cohomology of diamonds*, proof of Lemma 7.11(i).
* M. Kashiwara, P. Schapira, *Categories and sheaves*, Section 6.3.
-/

public section

universe v u

open CategoryTheory Limits Opposite

namespace TauCeti.Pro

variable (C : Type u) [Category.{v} C]

section Limits

variable [HasCofilteredLimitsOfSize.{v, v} C]

/-- The **limit of a pro-object**, as a functor `Pro C ⥤ C`, for a category `C` with cofiltered
limits. -/
noncomputable def limitFunctor : Pro C ⥤ C :=
  (Ind.yoneda (C := Cᵒᵖ)).leftAdjoint.leftOp

/-- The constant pro-object functor is left adjoint to the limit of pro-objects. -/
noncomputable def constAdj : const (C := C) ⊣ limitFunctor C :=
  -- By definition `const` is `Ind.yoneda.rightOp`, and `rightOp.leftOp` returns `Ind.yoneda`.
  Adjunction.leftOp (G := (Ind.yoneda (C := Cᵒᵖ)).rightOp)
    (Adjunction.ofIsRightAdjoint (Ind.yoneda (C := Cᵒᵖ)))

variable {C}
variable {I : Type v} [SmallCategory I] [IsCofiltered I]

/-- The limit of the pro-object presented by a cofiltered diagram is the limit of the diagram. -/
noncomputable def limitFunctorObjMkIso (F : I ⥤ C) : (limitFunctor C).obj (mk F) ≅ limit F :=
  have := (constAdj C).rightAdjoint_preservesLimits.{v, v}
  (isLimitOfPreserves (limitFunctor C) (mkConeIsLimit F)).conePointsIsoOfNatIso (limit.isLimit F)
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F (asIso (constAdj C).unit).symm ≪≫
      F.rightUnitor)

/-- The projections of the limit of a presented pro-object are induced by the stage projections
of the pro-object. -/
@[reassoc (attr := simp)]
theorem limitFunctorObjMkIso_hom_π (F : I ⥤ C) (i : I) :
    (limitFunctorObjMkIso F).hom ≫ limit.π F i =
      (limitFunctor C).map (π F i) ≫ inv ((constAdj C).unit.app (F.obj i)) := by
  have := (constAdj C).rightAdjoint_preservesLimits.{v, v}
  rw [IsIso.eq_comp_inv, limitFunctorObjMkIso]
  refine (congrArg (· ≫ (constAdj C).unit.app (F.obj i))
    (IsLimit.conePointsIsoOfNatIso_hom_comp _ (limit.isLimit F) _ i)).trans ?_
  simp
  -- The two sides differ only in the vertex of `mkCone F`, which is `mk F` by `mkCone_pt`.
  rfl

/-- The identification of the limit of a presented pro-object with the limit of the presentation
is natural in the presentation. -/
@[reassoc (attr := simp)]
theorem limitFunctor_map_lim_map_comp_limitFunctorObjMkIso_hom {F G : I ⥤ C} (α : F ⟶ G) :
    (limitFunctor C).map (lim.map α) ≫ (limitFunctorObjMkIso G).hom =
      (limitFunctorObjMkIso F).hom ≫ limMap α := by
  refine limit.hom_ext fun i ↦ ?_
  have h := (constAdj C).unit.naturality (α.app i)
  simp only [Functor.id_map, Functor.comp_map] at h
  simp only [Category.assoc, limitFunctorObjMkIso_hom_π, limMap_π, limitFunctorObjMkIso_hom_π_assoc,
    ← Functor.map_comp_assoc, lim_map_π]
  rw [Functor.map_comp, Category.assoc]
  refine congrArg ((limitFunctor C).map (π F i) ≫ ·) ?_
  rw [IsIso.comp_inv_eq, Category.assoc, h, IsIso.inv_hom_id_assoc]

/-- The counit of `constAdj` at a presented pro-object is the canonical comparison from the
constant pro-object on the limit of the presentation: its stages are the limit projections. -/
@[reassoc (attr := simp)]
theorem constAdj_counit_app_mk_π (F : I ⥤ C) (i : I) :
    (constAdj C).counit.app (mk F) ≫ π F i =
      const.map (limitFunctorObjMkIso F).hom ≫ const.map (limit.π F i) := by
  rw [← Functor.map_comp, limitFunctorObjMkIso_hom_π, Functor.map_comp, Functor.map_inv,
    Adjunction.inv_map_unit, Adjunction.counit_naturality]

end Limits

/-- **Flattening of pro-objects**: the limit in `Pro C` of a pro-object of pro-objects. It is right
adjoint to the constant pro-object functor `Pro C ⥤ Pro (Pro C)` by `constAdj (Pro C)`. -/
noncomputable abbrev flatten : Pro (Pro C) ⥤ Pro C :=
  limitFunctor (Pro C)

end TauCeti.Pro
