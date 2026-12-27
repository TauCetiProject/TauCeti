/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import TauCeti.CategoryTheory.Pro.Basic

/-!
# The limit of a pro-object, and flattening of pro-objects

If `C` has cofiltered limits, the constant pro-object functor `C ⥤ Pro C` has a right adjoint,
which sends a presented pro-object to the limit of its presentation. Since `Pro C` has cofiltered
limits, this applies to pro-objects of pro-objects and gives the flattening functor
`Pro (Pro C) ⥤ Pro C`. Dually, if `E` has filtered colimits, `Ind.yoneda : E ⥤ Ind E` has a left
adjoint.

## Main definitions

* `TauCeti.Pro.limitFunctor`: the right adjoint of `Pro.const`, for `C` with cofiltered limits.
* `TauCeti.Pro.constAdj`: the adjunction `Pro.const ⊣ Pro.limitFunctor`.
* `TauCeti.Pro.limitFunctorObjMkIso`: the value on a presented pro-object is the limit of the
  presentation, under the same hypothesis on `C`.
* `TauCeti.Pro.flatten`: the flattening functor `Pro (Pro C) ⥤ Pro C`.

## References

* P. Scholze, *Étale cohomology of diamonds*, proof of Lemma 7.11(i).
* M. Kashiwara, P. Schapira, *Categories and sheaves*, Section 6.3.
-/

public section

universe v u

open CategoryTheory Limits Opposite

namespace CategoryTheory.Ind

/-- If `E` has filtered colimits, the embedding of `E` into its ind-category has a left adjoint:
the colimit of an ind-object. -/
instance isRightAdjoint_yoneda {E : Type u} [Category.{v} E]
    [HasFilteredColimitsOfSize.{v, v} E] : (Ind.yoneda (C := E)).IsRightAdjoint := by
  refine Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top (top_unique fun A _ ↦ ?_)
  let P := Ind.presentation A
  let c : Cocone (P.F ⋙ Ind.yoneda) :=
    { pt := A
      ι :=
        { app := fun i ↦ Ind.inclusion.fullyFaithful.preimage
            ((Ind.yonedaCompInclusion.hom.app (P.F.obj i)) ≫ P.ι.app i)
          naturality := fun i j f ↦ Ind.inclusion.fullyFaithful.map_injective (by
            have h := Ind.yonedaCompInclusion.hom.naturality (P.F.map f)
            have w := P.ι.naturality f
            dsimp at h w ⊢
            simp only [Functor.map_comp, Functor.FullyFaithful.map_preimage,
              Category.comp_id] at w ⊢
            rw [reassoc_of% h, w]) } }
  have hc : IsColimit c := isColimitOfReflects (Ind.inclusion E)
    ((IsColimit.precomposeHomEquiv (Functor.isoWhiskerLeft P.F Ind.yonedaCompInclusion.symm)
      _).toFun (IsColimit.ofIsoColimit P.isColimit (Cocone.ext (Iso.refl _) fun i ↦ by
        simp [c, Cocone.precompose, Functor.FullyFaithful.map_preimage])))
  refine Functor.leftAdjointObjIsDefined_of_isColimit hc fun i ↦ ?_
  exact Functor.CorepresentableBy.isCorepresentable (X := P.F.obj i)
    { homEquiv := Ind.yoneda.fullyFaithful.homEquiv
      homEquiv_comp := fun _ _ ↦ Ind.yoneda.map_comp _ _ }

end CategoryTheory.Ind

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
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦ (opEquiv _ _).trans
        (((Adjunction.ofIsRightAdjoint (Ind.yoneda (C := Cᵒᵖ))).homEquiv Y.unop (op X)).symm.trans
          (opEquiv _ (op X)))
      homEquiv_naturality_left_symm := fun f g ↦ Quiver.Hom.unop_inj
        ((Adjunction.ofIsRightAdjoint (Ind.yoneda (C := Cᵒᵖ))).homEquiv_naturality_right
          g.op f.op)
      homEquiv_naturality_right := fun f g ↦ Quiver.Hom.op_inj
        ((Adjunction.ofIsRightAdjoint (Ind.yoneda (C := Cᵒᵖ))).homEquiv_naturality_left_symm
          g.unop f.unop) }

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

end Limits

/-- **Flattening of pro-objects**: the limit in `Pro C` of a pro-object of pro-objects. It is right
adjoint to the constant pro-object functor `Pro C ⥤ Pro (Pro C)` by `constAdj (Pro C)`. -/
noncomputable abbrev flatten : Pro (Pro C) ⥤ Pro C :=
  limitFunctor (Pro C)

end TauCeti.Pro
