/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison

/-!
# Adjunctions and bijective Ext comparison maps for functors

For an adjunction `adj : φ ⊣ U` between categories `φ : C' ⥤ C` and `U : C ⥤ C'`, any source
functor `N' : C' ⥤ AddCommGrpCat` and coefficient functor `F : C ⥤ AddCommGrpCat`, restriction
along `U` followed by pushing forward along the counit `whiskerRight adj.counit F` yields a
comparison map `Extⁿ(N', φ ⋙ F) →+ Extⁿ(U ⋙ N', F)` whose two-sided inverse is restriction along
`φ` followed by pulling back along the unit `whiskerRight adj.unit N'`.

The two round-trip identities follow directly from `extComparison_extComparison`,
`extComparison_whiskerRight_comp`, and the adjunction triangle identities, giving:

* `CategoryTheory.Functor.extComparison_adjunction_unit_comp_counit` and
  `CategoryTheory.Functor.extComparison_adjunction_counit_comp_unit`
* `CategoryTheory.Functor.extComparisonAdjunctionEquiv`: `Extⁿ(N', φ ⋙ F) ≃+ Extⁿ(U ⋙ N', F)`
* `CategoryTheory.Functor.isExtComparisonBijective_of_adjunction_counit` and
  `CategoryTheory.Functor.isExtComparisonBijective_of_adjunction_unit`
* `CategoryTheory.Functor.bijective_extComparisonLinearMap_of_adjunction_counit`: bijectivity of
  the `S`-linear comparison map for module-valued coefficients `Φ : C ⥤ ModuleCat S`

## References

* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/Cohomology/Etale/BijectiveComparisons.lean`
  (`New.Variety.Comparison.isBijective_of_adj`), generalized from free abelian functors `ℤ[Y']`
  to arbitrary functors `N' : C' ⥤ AddCommGrpCat` and `ModuleCat S`-valued coefficients, with
  explicit two-sided inverses.
-/

public section

open CategoryTheory Abelian

universe t t' w v u v' u'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {φ : C' ⥤ C} {U : C ⥤ C'} (adj : φ ⊣ U)

/-- Composing the counit comparison along `U` with the unit comparison along `φ` is the identity on
`Extⁿ(N', φ ⋙ F)`. -/
theorem extComparison_adjunction_unit_comp_counit (N' : C' ⥤ AddCommGrpCat.{w})
    (F : C ⥤ AddCommGrpCat.{w}) (n : ℕ) (x : Ext.{t'} N' (φ ⋙ F) n) :
    extComparison.{t, t'} φ (𝟙 (φ ⋙ F))
        ((Functor.leftUnitor N').inv ≫ whiskerRight adj.unit N' ≫ (Functor.associator φ U N').hom)
        n
        (extComparison.{t', t} U
          ((Functor.associator U φ F).inv ≫ whiskerRight adj.counit F ≫ (Functor.leftUnitor F).hom)
          (𝟙 (U ⋙ N')) n x) = x := by
  rw [extComparison_extComparison]
  have hα : ((Functor.leftUnitor N').inv ≫ whiskerRight adj.unit N' ≫
        (Functor.associator φ U N').hom) ≫ φ.whiskerLeft (𝟙 (U ⋙ N')) =
      𝟙 N' ≫ whiskerRight adj.unit N' := by
    apply NatTrans.ext; funext c'; simp
  have hβ : whiskerRight adj.unit (φ ⋙ F) ≫
      (φ.whiskerLeft ((Functor.associator U φ F).inv ≫ whiskerRight adj.counit F ≫
        (Functor.leftUnitor F).hom) ≫ 𝟙 (φ ⋙ F)) = 𝟙 (φ ⋙ F) := by
    apply NatTrans.ext; funext c'
    simp [← Category.assoc, ← F.map_comp]
  rw [hα, ← extComparison_whiskerRight_comp adj.unit _ (𝟙 N') x, hβ, extComparison_id_apply,
    Ext.comp_mk₀_id, Ext.mk₀_id_comp]

/-- Composing the unit comparison along `φ` with the counit comparison along `U` is the identity on
`Extⁿ(U ⋙ N', F)`. -/
theorem extComparison_adjunction_counit_comp_unit (N' : C' ⥤ AddCommGrpCat.{w})
    (F : C ⥤ AddCommGrpCat.{w}) (n : ℕ) (y : Ext.{t} (U ⋙ N') F n) :
    extComparison.{t', t} U
        ((Functor.associator U φ F).inv ≫ whiskerRight adj.counit F ≫ (Functor.leftUnitor F).hom)
        (𝟙 (U ⋙ N')) n
        (extComparison.{t, t'} φ (𝟙 (φ ⋙ F))
          ((Functor.leftUnitor N').inv ≫ whiskerRight adj.unit N' ≫
            (Functor.associator φ U N').hom) n y) = y := by
  rw [extComparison_extComparison]
  have hβ : U.whiskerLeft (𝟙 (φ ⋙ F)) ≫ ((Functor.associator U φ F).inv ≫
        whiskerRight adj.counit F ≫ (Functor.leftUnitor F).hom) =
      whiskerRight adj.counit F ≫ 𝟙 F := by
    apply NatTrans.ext; funext c; simp
  have hα : (𝟙 (U ⋙ N') ≫ U.whiskerLeft ((Functor.leftUnitor N').inv ≫ whiskerRight adj.unit N' ≫
        (Functor.associator φ U N').hom)) ≫ whiskerRight adj.counit (U ⋙ N') =
      𝟙 (U ⋙ N') := by
    apply NatTrans.ext; funext c
    simp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, NatTrans.id_app,
      leftUnitor_inv_app, associator_hom_app, comp_map, Category.id_comp, Category.comp_id]
    rw [← N'.map_comp, adj.right_triangle_components]
    exact N'.map_id _
  rw [hβ, extComparison_whiskerRight_comp adj.counit (𝟙 F) _ y, hα, extComparison_id_apply,
    Ext.comp_mk₀_id, Ext.mk₀_id_comp]

/-- For an adjunction `adj : φ ⊣ U`, restriction along `U` followed by the counit gives an additive
equivalence `Extⁿ(N', φ ⋙ F) ≃+ Extⁿ(U ⋙ N', F)`. -/
noncomputable def extComparisonAdjunctionEquiv (N' : C' ⥤ AddCommGrpCat.{w})
    (F : C ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    Ext.{t'} N' (φ ⋙ F) n ≃+ Ext.{t} (U ⋙ N') F n where
  toFun := extComparison.{t', t} U
    ((Functor.associator U φ F).inv ≫ whiskerRight adj.counit F ≫ (Functor.leftUnitor F).hom)
    (𝟙 (U ⋙ N')) n
  invFun := extComparison.{t, t'} φ (𝟙 (φ ⋙ F))
    ((Functor.leftUnitor N').inv ≫ whiskerRight adj.unit N' ≫ (Functor.associator φ U N').hom) n
  left_inv := extComparison_adjunction_unit_comp_counit adj N' F n
  right_inv := extComparison_adjunction_counit_comp_unit adj N' F n
  map_add' x y := _root_.map_add (extComparison.{t', t} U
    ((Functor.associator U φ F).inv ≫ whiskerRight adj.counit F ≫ (Functor.leftUnitor F).hom)
    (𝟙 (U ⋙ N')) n) x y

/-- Evaluation of `extComparisonAdjunctionEquiv`. -/
@[simp] theorem extComparisonAdjunctionEquiv_apply (N' : C' ⥤ AddCommGrpCat.{w})
    (F : C ⥤ AddCommGrpCat.{w}) (n : ℕ) (x : Ext.{t'} N' (φ ⋙ F) n) :
    extComparisonAdjunctionEquiv.{t, t'} adj N' F n x =
      extComparison.{t', t} U
        ((Functor.associator U φ F).inv ≫ whiskerRight adj.counit F ≫ (Functor.leftUnitor F).hom)
        (𝟙 (U ⋙ N')) n x :=
  (rfl)

/-- Evaluation of the inverse of `extComparisonAdjunctionEquiv`. -/
@[simp] theorem extComparisonAdjunctionEquiv_symm_apply (N' : C' ⥤ AddCommGrpCat.{w})
    (F : C ⥤ AddCommGrpCat.{w}) (n : ℕ) (y : Ext.{t} (U ⋙ N') F n) :
    (extComparisonAdjunctionEquiv.{t, t'} adj N' F n).symm y =
      extComparison.{t, t'} φ (𝟙 (φ ⋙ F))
        ((Functor.leftUnitor N').inv ≫ whiskerRight adj.unit N' ≫
          (Functor.associator φ U N').hom) n y :=
  (rfl)

/-- For an adjunction `adj : φ ⊣ U`, restriction along `U` followed by the counit gives a bijective
Ext comparison `Extⁿ(N', φ ⋙ F) ≃ Extⁿ(U ⋙ N', F)` in every degree. -/
theorem isExtComparisonBijective_of_adjunction_counit (N' : C' ⥤ AddCommGrpCat.{w})
    (F : C ⥤ AddCommGrpCat.{w}) :
    IsExtComparisonBijective.{t', t} U
      ((Functor.associator U φ F).inv ≫ whiskerRight adj.counit F ≫ (Functor.leftUnitor F).hom)
      (𝟙 (U ⋙ N')) :=
  (isExtComparisonBijective_iff _ _ _).mpr fun n ↦
    (extComparisonAdjunctionEquiv.{t, t'} adj N' F n).bijective

/-- For an adjunction `adj : φ ⊣ U`, restriction along `φ` followed by pulling back along the unit
gives a bijective Ext comparison `Extⁿ(U ⋙ N', F) ≃ Extⁿ(N', φ ⋙ F)` in every degree. -/
theorem isExtComparisonBijective_of_adjunction_unit (N' : C' ⥤ AddCommGrpCat.{w})
    (F : C ⥤ AddCommGrpCat.{w}) :
    IsExtComparisonBijective.{t, t'} φ (𝟙 (φ ⋙ F))
      ((Functor.leftUnitor N').inv ≫ whiskerRight adj.unit N' ≫ (Functor.associator φ U N').hom) :=
  (isExtComparisonBijective_iff _ _ _).mpr fun n ↦
    (extComparisonAdjunctionEquiv.{t, t'} adj N' F n).symm.bijective

/-- For an adjunction `adj : φ ⊣ U` and module-valued coefficients `Φ : C ⥤ ModuleCat S`, the
counit linear comparison map on `ExtWithAction` is bijective in every degree. -/
theorem bijective_extComparisonLinearMap_of_adjunction_counit {S : Type*} [Ring S]
    (N' : C' ⥤ AddCommGrpCat.{w}) (Φ : C ⥤ ModuleCat.{w} S) (n : ℕ) :
    Function.Bijective (extComparisonLinearMap.{t', t} (φ := U)
      ((Functor.associator U φ Φ).inv ≫ whiskerRight adj.counit Φ ≫ (Functor.leftUnitor Φ).hom)
      (𝟙 (U ⋙ N')) n) := by
  have hcomp :
      (TauCeti.Abelian.ExtWithAction.toExt (moduleScalarAction Φ) :
          TauCeti.Abelian.ExtWithAction.{t} (moduleScalarAction Φ) (U ⋙ N') n → _) ∘
        extComparisonLinearMap.{t', t} (φ := U)
          ((Functor.associator U φ Φ).inv ≫ whiskerRight adj.counit Φ ≫ (Functor.leftUnitor Φ).hom)
          (𝟙 (U ⋙ N')) n =
        extComparison.{t', t} U ((Functor.associator U φ (moduleCoeff Φ)).inv ≫
          whiskerRight adj.counit (moduleCoeff Φ) ≫ (Functor.leftUnitor (moduleCoeff Φ)).hom)
          (𝟙 (U ⋙ N')) n ∘ TauCeti.Abelian.ExtWithAction.toExt (moduleScalarAction (φ ⋙ Φ)) := by
    funext x; simp only [Function.comp_apply, extComparisonLinearMap_apply]; rfl
  rw [← (TauCeti.Abelian.ExtWithAction.toExt (moduleScalarAction Φ)).bijective.of_comp_iff', hcomp]
  exact ((isExtComparisonBijective_iff _ _ _).mp
      (isExtComparisonBijective_of_adjunction_counit adj N' (moduleCoeff Φ)) n).comp
    (TauCeti.Abelian.ExtWithAction.toExt (moduleScalarAction (φ ⋙ Φ))).bijective

end CategoryTheory.Functor
