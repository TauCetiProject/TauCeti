/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Adjunction
public import TauCeti.AlgebraicGeometry.Modules.Derived.Restrict
public import TauCeti.AlgebraicGeometry.Modules.Restriction.ExtensionByZero
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Shift
import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution

/-!
# Derived extension by zero

The exact extension-by-zero functor on module sheaves induces a fully faithful functor on
unbounded derived categories. Its right adjoint is derived restriction. The adjunction is
compatible with shifts, and its counit is invertible for the full open subscheme.

* [Stacks, Lemma 20.32.8](https://stacks.math.columbia.edu/tag/08BT).
-/

public noncomputable section

open CategoryTheory DerivedCategory

universe u w w'

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (U : X.Opens)
  [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} U.toScheme.Modules]

/-- Extension by zero on derived categories applies extension by zero to each term. -/
abbrev derivedExtendByZero : DerivedCategory U.toScheme.Modules ⥤ DerivedCategory X.Modules :=
  (extendByZero U).mapDerivedCategory

/-- Derived extension by zero is left adjoint to derived restriction to the open subscheme. -/
def derivedExtendByZeroAdjunction : derivedExtendByZero U ⊣ U.ι.derivedRestrict :=
  (extendByZeroAdjunction U).mapDerivedCategoryAdjunction.ofNatIsoRight
    (restrictFunctor U.ι).rightDerivedFunctorIsoMapDerivedCategory

instance : (derivedExtendByZeroAdjunction U).CommShift ℤ := by
  apply Adjunction.CommShift.mk'
  rw [derivedExtendByZeroAdjunction, Adjunction.ofNatIsoRight_unit]
  infer_instance

/-- Transposition under the derived extension-by-zero adjunction commutes with shifting the
source and target together. -/
@[reassoc]
lemma derivedExtendByZeroAdjunction_homEquiv_shift {A : DerivedCategory U.toScheme.Modules}
    {B : DerivedCategory X.Modules} (n : ℤ) (f : (derivedExtendByZero U).obj A ⟶ B) :
    (derivedExtendByZeroAdjunction U).homEquiv (A⟦n⟧) (B⟦n⟧)
        (((derivedExtendByZero U).commShiftIso n).hom.app A ≫ f⟦n⟧') ≫
      (U.ι.derivedRestrict.commShiftIso n).hom.app B =
      ((derivedExtendByZeroAdjunction U).homEquiv A B f)⟦n⟧' := by
  have h := (U.ι.derivedRestrict.commShiftIso n).hom.naturality f
  simp only [Functor.comp_map] at h
  simp only [Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
  rw [(derivedExtendByZeroAdjunction U).shift_unit_app, h]
  simp only [Category.assoc]

/-- On a representative in the homotopy category, the derived unit is induced by the
ordinary extension-by-zero unit. -/
@[reassoc]
lemma derivedExtendByZeroAdjunction_unit_app_Qh_fac
    (K : HomotopyCategory U.toScheme.Modules (.up ℤ)) :
    (derivedExtendByZeroAdjunction U).unit.app (Qh.obj K) ≫
        U.ι.derivedRestrict.map ((extendByZero U).mapDerivedCategoryFactorsh.hom.app K) =
      Qh.map (((extendByZeroAdjunction U).mapHomotopyCategory (.up ℤ)).unit.app K) ≫
        (restrictFunctor U.ι).mapDerivedCategoryFactorsh.inv.app
          (((extendByZero U).mapHomotopyCategory (.up ℤ)).obj K) := by
  let R := restrictFunctor U.ι
  let L := extendByZero U
  let e := R.rightDerivedFunctorIsoMapDerivedCategory
  have h := (extendByZeroAdjunction U).mapDerivedCategoryAdjunction_unit_fac_app K
  simp only [derivedExtendByZeroAdjunction, Adjunction.ofNatIsoRight_unit, NatTrans.comp_app,
    Functor.whiskerLeft_app]
  rw [Category.assoc, ← e.hom.naturality, reassoc_of% h]
  let K' := (L.mapHomotopyCategory (.up ℤ)).obj K
  exact congrArg (Qh.map (((extendByZeroAdjunction U).mapHomotopyCategory (.up ℤ)).unit.app K) ≫ ·)
    (R.comp_rightDerivedFunctorIsoMapDerivedCategory_hom_app K')

/-- The unit of derived extension by zero is invertible. -/
instance isIso_derivedExtendByZeroAdjunction_unit :
    IsIso (derivedExtendByZeroAdjunction U).unit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro E
  refine (NatTrans.isIso_app_iff_of_iso _ (Qh.objObjPreimageIso E)).1 ?_
  obtain ⟨K, hK⟩ := HomotopyCategory.quotient_obj_surjective (Qh.objPreimage E)
  rw [← hK]
  have : IsIso (((extendByZeroAdjunction U).mapHomologicalComplex (.up ℤ)).unit.app K) := by
    have (n : ℤ) : IsIso
        ((((extendByZeroAdjunction U).mapHomologicalComplex (.up ℤ)).unit.app K).f n) := by
      rw [Adjunction.mapHomologicalComplex_unit_app_f]
      infer_instance
    exact HomologicalComplex.Hom.isIso_of_components _
  have hu := derivedExtendByZeroAdjunction_unit_app_Qh_fac U ((HomotopyCategory.quotient _ _).obj K)
  rw [Adjunction.mapHomotopyCategory_unit_app] at hu
  exact IsIso.of_isIso_fac_right hu

/-- Derived extension by zero is fully faithful. -/
def fullyFaithfulDerivedExtendByZero : (derivedExtendByZero U).FullyFaithful :=
  (derivedExtendByZeroAdjunction U).fullyFaithfulLOfIsIsoUnit

variable [HasDerivedCategory.{w'} (⊤ : X.Opens).toScheme.Modules]

/-- Extending the restriction to the full open recovers the original derived object. -/
instance isIso_derivedExtendByZeroAdjunction_counit_top :
    IsIso (derivedExtendByZeroAdjunction (⊤ : X.Opens)).counit := by
  have : IsIso (⊤ : X.Opens).ι := X.topIso.isIso_hom
  have : (⊤ : X.Opens).ι.derivedRestrict.IsEquivalence := inferInstance
  infer_instance

end AlgebraicGeometry.Scheme.Modules
