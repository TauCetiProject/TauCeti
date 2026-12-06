/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Adjunctions and bijective Ext comparison maps for functors

For an adjunction `adj : φ ⊣ U` between categories `φ : C' ⥤ C` and `U : C ⥤ C'`, whiskering on the
left produces an adjunction `adj.whiskerLeft` between restriction along `U` and restriction along
`φ` on `AddCommGrpCat`-valued functors. Combining this with Mathlib's `Adjunction.extEquiv` and
`CategoryTheory.Functor.isExtComparisonBijective_of_leftAdjoint_iso`, we identify the counit and
unit `extComparison` maps with `adj.whiskerLeft.extEquiv.symm` and `adj.whiskerLeft.extEquiv` and
deduce that both comparisons are bijective in every degree (including for `ModuleCat S`-valued
coefficients):

* `CategoryTheory.Adjunction.extComparison_unit_eq_whiskerLeft_extEquiv` and
  `CategoryTheory.Adjunction.extComparison_counit_eq_whiskerLeft_extEquiv_symm`
* `CategoryTheory.Adjunction.extComparisonEquiv`: `Extⁿ(N', φ ⋙ F) ≃+ Extⁿ(U ⋙ N', F)`
* `CategoryTheory.Adjunction.isExtComparisonBijective_counit` and
  `CategoryTheory.Adjunction.isExtComparisonBijective_unit`
* `CategoryTheory.Adjunction.bijective_extComparisonLinearMap_counit` and
  `CategoryTheory.Adjunction.bijective_extComparisonLinearMap_unit`

## References

* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/Cohomology/Etale/BijectiveComparisons.lean`
  (`New.Variety.Comparison.isBijective_of_adj`), generalized from free abelian functors `ℤ[Y']`
  to arbitrary functors `N' : C' ⥤ AddCommGrpCat` and `ModuleCat S`-valued coefficients, via
  `Adjunction.whiskerLeft` and `Adjunction.extEquiv`.
-/

public section

open CategoryTheory Abelian Functor

universe t t' w v u v' u'

namespace CategoryTheory.Adjunction

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {φ : C' ⥤ C} {U : C ⥤ C'} (adj : φ ⊣ U)

/-- The unit comparison map along `φ` agrees with `Adjunction.extEquiv` for `adj.whiskerLeft`. -/
theorem extComparison_unit_eq_whiskerLeft_extEquiv (N' : C' ⥤ AddCommGrpCat.{w})
    (F : C ⥤ AddCommGrpCat.{w}) (n : ℕ) (y : Ext.{t} (U ⋙ N') F n) :
    extComparison.{t, t'} φ (𝟙 (φ ⋙ F))
        ((Functor.leftUnitor N').inv ≫ whiskerRight adj.unit N' ≫
          (Functor.associator φ U N').hom) n y =
      (adj.whiskerLeft (C := AddCommGrpCat.{w})).extEquiv y := by
  rw [extComparison_apply, Adjunction.extEquiv_apply]
  have hunit : (Functor.leftUnitor N').inv ≫ whiskerRight adj.unit N' ≫
      (Functor.associator φ U N').hom =
      (adj.whiskerLeft (C := AddCommGrpCat.{w})).unit.app N' := by
    ext c'; simp
  simp [hunit, Ext.comp_mk₀_id]

/-- The counit comparison map along `U` agrees with `Adjunction.extEquiv.symm` for
`adj.whiskerLeft`. -/
theorem extComparison_counit_eq_whiskerLeft_extEquiv_symm (N' : C' ⥤ AddCommGrpCat.{w})
    (F : C ⥤ AddCommGrpCat.{w}) (n : ℕ) (x : Ext.{t'} N' (φ ⋙ F) n) :
    extComparison.{t', t} U
        ((Functor.associator U φ F).inv ≫ whiskerRight adj.counit F ≫ (Functor.leftUnitor F).hom)
        (𝟙 (U ⋙ N')) n x =
      (adj.whiskerLeft (C := AddCommGrpCat.{w})).extEquiv.symm x := by
  rw [extComparison_apply, Adjunction.extEquiv_symm_apply]
  have hcounit : (Functor.associator U φ F).inv ≫ whiskerRight adj.counit F ≫
      (Functor.leftUnitor F).hom =
      (adj.whiskerLeft (C := AddCommGrpCat.{w})).counit.app F := by
    ext c; simp
  simp [hcounit, Ext.mk₀_id_comp]

/-- For an adjunction `adj : φ ⊣ U`, restriction along `U` followed by the counit gives an additive
equivalence `Extⁿ(N', φ ⋙ F) ≃+ Extⁿ(U ⋙ N', F)`, obtained as the inverse of
`(adj.whiskerLeft).extEquiv`. -/
noncomputable def extComparisonEquiv (N' : C' ⥤ AddCommGrpCat.{w})
    (F : C ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    Ext.{t'} N' (φ ⋙ F) n ≃+ Ext.{t} (U ⋙ N') F n :=
  ((adj.whiskerLeft (C := AddCommGrpCat.{w})).extEquiv (X := N') (Y := F) (n := n)).symm

/-- Evaluation of `extComparisonEquiv`. -/
@[simp] theorem extComparisonEquiv_apply (N' : C' ⥤ AddCommGrpCat.{w})
    (F : C ⥤ AddCommGrpCat.{w}) (n : ℕ) (x : Ext.{t'} N' (φ ⋙ F) n) :
    adj.extComparisonEquiv.{t, t'} N' F n x =
      extComparison.{t', t} U
        ((Functor.associator U φ F).inv ≫ whiskerRight adj.counit F ≫ (Functor.leftUnitor F).hom)
        (𝟙 (U ⋙ N')) n x :=
  (adj.extComparison_counit_eq_whiskerLeft_extEquiv_symm N' F n x).symm

/-- Evaluation of the inverse of `extComparisonEquiv`. -/
@[simp] theorem extComparisonEquiv_symm_apply (N' : C' ⥤ AddCommGrpCat.{w})
    (F : C ⥤ AddCommGrpCat.{w}) (n : ℕ) (y : Ext.{t} (U ⋙ N') F n) :
    (adj.extComparisonEquiv.{t, t'} N' F n).symm y =
      extComparison.{t, t'} φ (𝟙 (φ ⋙ F))
        ((Functor.leftUnitor N').inv ≫ whiskerRight adj.unit N' ≫
          (Functor.associator φ U N').hom) n y :=
  (adj.extComparison_unit_eq_whiskerLeft_extEquiv N' F n y).symm

/-- For an adjunction `adj : φ ⊣ U`, restriction along `U` followed by the counit gives a bijective
Ext comparison `Extⁿ(N', φ ⋙ F) ≃ Extⁿ(U ⋙ N', F)` in every degree. -/
theorem isExtComparisonBijective_counit (N' : C' ⥤ AddCommGrpCat.{w})
    (F : C ⥤ AddCommGrpCat.{w}) :
    IsExtComparisonBijective.{t', t} U
      ((Functor.associator U φ F).inv ≫ whiskerRight adj.counit F ≫ (Functor.leftUnitor F).hom)
      (𝟙 (U ⋙ N')) :=
  (isExtComparisonBijective_iff _ _ _).mpr fun n ↦ by
    have hfun : ⇑(extComparison.{t', t} U
          ((Functor.associator U φ F).inv ≫ whiskerRight adj.counit F ≫
            (Functor.leftUnitor F).hom) (𝟙 (U ⋙ N')) n) =
        ⇑(adj.extComparisonEquiv.{t, t'} N' F n) :=
      funext (adj.extComparison_counit_eq_whiskerLeft_extEquiv_symm N' F n)
    rw [hfun]
    exact (adj.extComparisonEquiv.{t, t'} N' F n).bijective

/-- For an adjunction `adj : φ ⊣ U`, restriction along `φ` followed by pulling back along the unit
gives a bijective Ext comparison `Extⁿ(U ⋙ N', F) ≃ Extⁿ(N', φ ⋙ F)` in every degree. -/
theorem isExtComparisonBijective_unit (N' : C' ⥤ AddCommGrpCat.{w})
    (F : C ⥤ AddCommGrpCat.{w}) :
    IsExtComparisonBijective.{t, t'} φ (𝟙 (φ ⋙ F))
      ((Functor.leftUnitor N').inv ≫ whiskerRight adj.unit N' ≫ (Functor.associator φ U N').hom) :=
  isExtComparisonBijective_of_leftAdjoint_iso φ (adj.whiskerLeft (C := AddCommGrpCat.{w}))
    (Iso.refl (U ⋙ N')) (by ext c'; simp)

/-- For an adjunction `adj : φ ⊣ U` and module-valued coefficients `Φ : C ⥤ ModuleCat S`, the
counit linear comparison map on `ExtWithAction` is bijective in every degree. -/
theorem bijective_extComparisonLinearMap_counit {S : Type*} [Ring S]
    (N' : C' ⥤ AddCommGrpCat.{w}) (Φ : C ⥤ ModuleCat.{w} S) (n : ℕ) :
    Function.Bijective (extComparisonLinearMap.{t', t} (φ := U)
      ((Functor.associator U φ Φ).inv ≫ whiskerRight adj.counit Φ ≫ (Functor.leftUnitor Φ).hom)
      (𝟙 (U ⋙ N')) n) := by
  have hβ : moduleCoeffMap ((Functor.associator U φ Φ).inv ≫ whiskerRight adj.counit Φ ≫
        (Functor.leftUnitor Φ).hom) =
      (Functor.associator U φ (moduleCoeff Φ)).inv ≫ whiskerRight adj.counit (moduleCoeff Φ) ≫
        (Functor.leftUnitor (moduleCoeff Φ)).hom := by
    ext c; simp [moduleCoeffMap, moduleCoeff]
  rw [bijective_extComparisonLinearMap_iff, hβ]
  exact (adj.isExtComparisonBijective_counit N' (moduleCoeff Φ)).bijective n

/-- For an adjunction `adj : φ ⊣ U` and module-valued coefficients `Φ : C ⥤ ModuleCat S`, the
unit linear comparison map on `ExtWithAction` is bijective in every degree. -/
theorem bijective_extComparisonLinearMap_unit {S : Type*} [Ring S]
    (N' : C' ⥤ AddCommGrpCat.{w}) (Φ : C ⥤ ModuleCat.{w} S) (n : ℕ) :
    Function.Bijective (extComparisonLinearMap.{t, t'} (φ := φ) (𝟙 (φ ⋙ Φ))
      ((Functor.leftUnitor N').inv ≫ whiskerRight adj.unit N' ≫ (Functor.associator φ U N').hom)
      n) := by
  have hβ : moduleCoeffMap (𝟙 (φ ⋙ Φ)) = 𝟙 (φ ⋙ moduleCoeff Φ) := by
    ext c'; simp [moduleCoeffMap, moduleCoeff]
  rw [bijective_extComparisonLinearMap_iff, hβ]
  exact (adj.isExtComparisonBijective_unit N' (moduleCoeff Φ)).bijective n

end CategoryTheory.Adjunction
