/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import TauCeti.Algebra.Homology.Ext.Basic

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
* `CategoryTheory.Adjunction.isExtComparisonBijective_counit` and
  `CategoryTheory.Adjunction.isExtComparisonBijective_unit`
* `CategoryTheory.Adjunction.bijective_extComparisonLinearMap_counit` and
  `CategoryTheory.Adjunction.bijective_extComparisonLinearMap_unit`

The same equivalence `adj.whiskerLeft.extEquiv` gives vanishing criteria for `Extⁿ(N, F)`:

* `CategoryTheory.Adjunction.subsingleton_ext_of_isIso_map_unit`: for an adjunction `L ⊣ R` with
  `L : C ⥤ D`, if `N` is zero on the image of `R` and `F` inverts the unit `c ⟶ R (L c)`, then
  `Extⁿ(N, F)` is zero.
* `CategoryTheory.ObjectProperty.subsingleton_ext_of_existsUnique_fac`: the same statement for the
  inclusion of a full subcategory, in terms of a universal arrow out of each object.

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
        ((adj.whiskerLeft (C := AddCommGrpCat.{w})).unit.app N') n y =
      (adj.whiskerLeft (C := AddCommGrpCat.{w})).extEquiv y := by
  rw [extComparison_apply, Adjunction.extEquiv_apply]
  simp [Ext.comp_mk₀_id]

/-- The counit comparison map along `U` agrees with `Adjunction.extEquiv.symm` for
`adj.whiskerLeft`. -/
theorem extComparison_counit_eq_whiskerLeft_extEquiv_symm (N' : C' ⥤ AddCommGrpCat.{w})
    (F : C ⥤ AddCommGrpCat.{w}) (n : ℕ) (x : Ext.{t'} N' (φ ⋙ F) n) :
    extComparison.{t', t} U ((adj.whiskerLeft (C := AddCommGrpCat.{w})).counit.app F)
        (𝟙 (U ⋙ N')) n x =
      (adj.whiskerLeft (C := AddCommGrpCat.{w})).extEquiv.symm x := by
  rw [extComparison_apply, Adjunction.extEquiv_symm_apply]
  simp [Ext.mk₀_id_comp]

/-- For an adjunction `adj : φ ⊣ U`, restriction along `U` followed by the counit gives a bijective
Ext comparison `Extⁿ(N', φ ⋙ F) ≃ Extⁿ(U ⋙ N', F)` in every degree. -/
theorem isExtComparisonBijective_counit (N' : C' ⥤ AddCommGrpCat.{w})
    (F : C ⥤ AddCommGrpCat.{w}) :
    IsExtComparisonBijective.{t', t} U ((adj.whiskerLeft (C := AddCommGrpCat.{w})).counit.app F)
      (𝟙 (U ⋙ N')) :=
  (isExtComparisonBijective_iff _ _ _).mpr fun n ↦ by
    have hfun : ⇑(extComparison.{t', t} U
          ((adj.whiskerLeft (C := AddCommGrpCat.{w})).counit.app F) (𝟙 (U ⋙ N')) n) =
        ⇑((adj.whiskerLeft (C := AddCommGrpCat.{w})).extEquiv (X := N') (Y := F) (n := n)).symm :=
      funext (adj.extComparison_counit_eq_whiskerLeft_extEquiv_symm N' F n)
    rw [hfun]
    exact ((adj.whiskerLeft (C := AddCommGrpCat.{w})).extEquiv
      (X := N') (Y := F) (n := n)).symm.bijective

/-- For an adjunction `adj : φ ⊣ U`, restriction along `φ` followed by pulling back along the unit
gives a bijective Ext comparison `Extⁿ(U ⋙ N', F) ≃ Extⁿ(N', φ ⋙ F)` in every degree. -/
theorem isExtComparisonBijective_unit (N' : C' ⥤ AddCommGrpCat.{w})
    (F : C ⥤ AddCommGrpCat.{w}) :
    IsExtComparisonBijective.{t, t'} φ (𝟙 (φ ⋙ F))
      ((adj.whiskerLeft (C := AddCommGrpCat.{w})).unit.app N') :=
  isExtComparisonBijective_of_leftAdjoint_iso φ (adj.whiskerLeft (C := AddCommGrpCat.{w}))
    (Iso.refl (U ⋙ N')) (by simp)

/-- For an adjunction `adj : φ ⊣ U` and module-valued coefficients `Φ : C ⥤ ModuleCat S`, the
counit linear comparison map on `ExtWithAction` is bijective in every degree. -/
theorem bijective_extComparisonLinearMap_counit {S : Type*} [Ring S]
    (N' : C' ⥤ AddCommGrpCat.{w}) (Φ : C ⥤ ModuleCat.{w} S) (n : ℕ) :
    Function.Bijective (extComparisonLinearMap.{t', t} (φ := U)
      ((adj.whiskerLeft (C := ModuleCat.{w} S)).counit.app Φ) (𝟙 (U ⋙ N')) n) := by
  have hβ : moduleCoeffMap ((adj.whiskerLeft (C := ModuleCat.{w} S)).counit.app Φ) =
      (adj.whiskerLeft (C := AddCommGrpCat.{w})).counit.app (moduleCoeff Φ) := by
    ext c; simp [moduleCoeffMap, moduleCoeff]
  rw [bijective_extComparisonLinearMap_iff, hβ]
  exact (adj.isExtComparisonBijective_counit N' (moduleCoeff Φ)).bijective n

/-- For an adjunction `adj : φ ⊣ U` and module-valued coefficients `Φ : C ⥤ ModuleCat S`, the
unit linear comparison map on `ExtWithAction` is bijective in every degree. -/
theorem bijective_extComparisonLinearMap_unit {S : Type*} [Ring S]
    (N' : C' ⥤ AddCommGrpCat.{w}) (Φ : C ⥤ ModuleCat.{w} S) (n : ℕ) :
    Function.Bijective (extComparisonLinearMap.{t, t'} (φ := φ) (𝟙 (φ ⋙ Φ))
      ((adj.whiskerLeft (C := AddCommGrpCat.{w})).unit.app N') n) := by
  have hβ : moduleCoeffMap (𝟙 (φ ⋙ Φ)) = 𝟙 (φ ⋙ moduleCoeff Φ) := by
    ext c'; simp [moduleCoeffMap, moduleCoeff]
  rw [bijective_extComparisonLinearMap_iff, hβ]
  exact (adj.isExtComparisonBijective_unit N' (moduleCoeff Φ)).bijective n

end CategoryTheory.Adjunction

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- Let `L ⊣ R` be an adjunction with `L : C ⥤ D`. If `N` is zero on the image of `R` and `F`
inverts the unit of the adjunction, then `Extⁿ(N, F)` is zero for every `n`. -/
theorem Adjunction.subsingleton_ext_of_isIso_map_unit [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    {D : Type u'} [Category.{v'} D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {N F : C ⥤ AddCommGrpCat.{w}} (hN : ∀ d, Subsingleton (N.obj (R.obj d)))
    (hF : ∀ c, IsIso (F.map (adj.unit.app c))) (n : ℕ) :
    Subsingleton (Ext.{t} N F n) := by
  let := HasExt.standard (D ⥤ AddCommGrpCat.{w})
  have : IsIso (Functor.whiskerRight adj.unit F) :=
    have (c : C) : IsIso ((Functor.whiskerRight adj.unit F).app c) := hF c
    NatIso.isIso_of_isIso_app _
  let e : F ≅ ((Functor.whiskeringLeft C D AddCommGrpCat.{w}).obj L).obj (R ⋙ F) :=
    F.leftUnitor.symm ≪≫ asIso (Functor.whiskerRight adj.unit F) ≪≫ Functor.associator _ _ _
  have hZ : Limits.IsZero (((Functor.whiskeringLeft D C AddCommGrpCat.{w}).obj R).obj N) :=
    Functor.isZero _ fun d ↦ @AddCommGrpCat.isZero_of_subsingleton _ (hN d)
  have := TauCeti.subsingleton_ext_of_isZero_left hZ (R ⋙ F) n
  exact ((TauCeti.extAddEquivOfIso (Iso.refl N) e n).trans
    (adj.whiskerLeft AddCommGrpCat.{w}).extEquiv.symm).injective.subsingleton

/-- Let `P` be a property of objects of `C` such that each object `c` has a universal arrow
`c ⟶ c'` to an object satisfying `P`. If `N` is zero on the objects satisfying `P` and `F` inverts
these arrows, then `Extⁿ(N, F)` is zero for every `n`. -/
theorem ObjectProperty.subsingleton_ext_of_existsUnique_fac [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    (P : ObjectProperty C) {N F : C ⥤ AddCommGrpCat.{w}}
    (hN : ∀ c, P c → Subsingleton (N.obj c))
    (h : ∀ c, ∃ (c' : C) (η : c ⟶ c'), P c' ∧
      (∀ ⦃d : C⦄, P d → ∀ g : c ⟶ d, ∃! g' : c' ⟶ d, η ≫ g' = g) ∧ IsIso (F.map η)) (n : ℕ) :
    Subsingleton (Ext.{t} N F n) := by
  choose L η hL hη hF using h
  let e (c : C) (d : P.FullSubcategory) :
      ((⟨L c, hL c⟩ : P.FullSubcategory) ⟶ d) ≃ (c ⟶ P.ι.obj d) :=
    P.fullyFaithfulι.homEquiv.trans
      (Equiv.ofBijective (η c ≫ ·) ((Function.bijective_iff_existsUnique _).2 (hη c d.property)))
  have he (c : C) (d d' : P.FullSubcategory) (g : d ⟶ d') (g' : ⟨L c, hL c⟩ ⟶ d) :
      e c d' (g' ≫ g) = e c d g' ≫ P.ι.map g := by
    simp [e, Functor.FullyFaithful.homEquiv]
  refine (Adjunction.adjunctionOfEquivLeft e he).subsingleton_ext_of_isIso_map_unit
    (fun d ↦ hN _ d.property) (fun c ↦ ?_) n
  have : (Adjunction.adjunctionOfEquivLeft e he).unit.app c = η c := by
    rw [Adjunction.adjunctionOfEquivLeft_unit_app]
    simp [e, Functor.FullyFaithful.homEquiv]
  rw [this]
  exact hF c

end CategoryTheory
