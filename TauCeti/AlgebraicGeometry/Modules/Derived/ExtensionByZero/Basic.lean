/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Adjunction
public import TauCeti.AlgebraicGeometry.Modules.Derived.Restrict
public import TauCeti.AlgebraicGeometry.Modules.Restriction.ExtensionByZero.Basic
import Mathlib.CategoryTheory.Monad.Adjunction
import TauCeti.Algebra.Homology.DerivedCategory.Functoriality
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Shift
import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution

/-!
# Derived extension by zero

The exact extension-by-zero functor on module sheaves induces a fully faithful functor on
unbounded derived categories. Its right adjoint is derived restriction. The adjunction is
compatible with shifts, and its counit is invertible for the full open subscheme.

Restricting to an open and extending by zero is also computed termwise, as the endofunctor
`Scheme.Modules.derivedRestrictExtendByZero` of the ambient derived category. For nested opens the
comparison maps of module sheaves induce comparison maps of these endofunctors, for the full
open the endofunctor is isomorphic to the identity, and for the empty open its values are zero.

* [Stacks, Lemma 20.32.8](https://stacks.math.columbia.edu/tag/08BT).
-/

public noncomputable section

open CategoryTheory Limits DerivedCategory

universe u w w'

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

section Adjunction

variable (U : X.Opens)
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
    IsIso (derivedExtendByZeroAdjunction U).unit :=
  (derivedExtendByZeroAdjunction U).isIso_unit_of_iso
    (Functor.mapDerivedCategoryCompIso _ _ ≪≫
      NatIso.mapDerivedCategory (extendByZeroCompRestrictIso U) ≪≫
      Functor.mapDerivedCategoryIdIso _)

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

end Adjunction

section Nested

variable [HasDerivedCategory.{w} X.Modules] {U V W : X.Opens}

variable (U) in
/-- Derived restriction to an open followed by extension by zero, computed termwise as an
endofunctor of the ambient derived category. -/
abbrev derivedRestrictExtendByZero : DerivedCategory X.Modules ⥤
    DerivedCategory X.Modules :=
  (restrictExtendByZero U).mapDerivedCategory

variable (U) in
/-- The termwise endofunctor agrees with derived restriction followed by derived extension by
zero, independently of the derived-category model on the open. -/
def derivedRestrictCompDerivedExtendByZeroIso [HasDerivedCategory.{w'} U.toScheme.Modules] :
    U.ι.derivedRestrict ⋙ derivedExtendByZero U ≅ derivedRestrictExtendByZero U :=
  Functor.mapDerivedCategoryCompIso _ _

/-- On a complex, the comparison of `derivedRestrictCompDerivedExtendByZeroIso` composes the
identifications of the three derived functors with their termwise versions. -/
lemma derivedRestrictCompDerivedExtendByZeroIso_hom_app_Q_obj
    [HasDerivedCategory.{w'} U.toScheme.Modules] (K : CochainComplex X.Modules ℤ) :
    (derivedRestrictCompDerivedExtendByZeroIso U).hom.app (Q.obj K) =
      (derivedExtendByZero U).map ((restrictFunctor U.ι).mapDerivedCategoryFactors.hom.app K) ≫
        (extendByZero U).mapDerivedCategoryFactors.hom.app
          (((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).obj K) ≫
          (restrictExtendByZero U).mapDerivedCategoryFactors.inv.app K := by
  have : (Functor.mapHomologicalComplexCompIso (Iso.refl (restrictExtendByZero U))
      (.up ℤ)).hom.app K = 𝟙 _ :=
    NatTrans.congr_app (NatTrans.mapHomologicalComplex_id (.up ℤ) _) K
  simp [derivedRestrictCompDerivedExtendByZeroIso,
    Functor.mapDerivedCategoryCompIso_hom_app_Q_obj, this]

/-- Restriction to the empty open followed by extension by zero is zero. -/
lemma isZero_derivedRestrictExtendByZero_bot_obj (E : DerivedCategory X.Modules) :
    IsZero ((derivedRestrictExtendByZero (⊥ : X.Opens)).obj E) := by
  let F := restrictExtendByZero (⊥ : X.Opens)
  let K := Q.objPreimage E
  have hK : IsZero ((F.mapHomologicalComplex (.up ℤ)).obj K) := by
    rw [IsZero.iff_id_eq_zero]
    apply HomologicalComplex.hom_ext
    intro n
    exact ((extendByZero (⊥ : X.Opens)).map_isZero (isZero_restrict_bot (K.X n))).eq_of_src _ _
  exact (Q.map_isZero hK).of_iso
    (F.mapDerivedCategory.mapIso (Q.objObjPreimageIso E).symm ≪≫ F.mapDerivedCategoryFactors.app K)

/-- Restriction to the full open followed by extension by zero recovers the original object. -/
def derivedRestrictExtendByZeroTopIso :
    derivedRestrictExtendByZero (⊤ : X.Opens) ≅ 𝟭 (DerivedCategory X.Modules) :=
  NatIso.mapDerivedCategory (asIso (extendByZeroAdjunction (⊤ : X.Opens)).counit) ≪≫
    Functor.mapDerivedCategoryIdIso _

/-- The full-open isomorphism is induced by the counit of extension by zero from the full open. -/
lemma derivedRestrictExtendByZeroTopIso_hom :
    (derivedRestrictExtendByZeroTopIso (X := X)).hom =
      NatTrans.mapDerivedCategory (extendByZeroAdjunction (⊤ : X.Opens)).counit ≫
        (Functor.mapDerivedCategoryIdIso X.Modules).hom := by
  simp [derivedRestrictExtendByZeroTopIso]

/-- The inclusion of extended restrictions associated to a pair of nested opens. -/
abbrev derivedRestrictExtendByZeroMap (h : U ≤ V) :
    derivedRestrictExtendByZero U ⟶ derivedRestrictExtendByZero V :=
  (restrictExtendByZeroMap h).mapDerivedCategory

@[simp]
lemma derivedRestrictExtendByZeroMap_refl :
    derivedRestrictExtendByZeroMap (le_refl U) = 𝟙 _ := by
  simp [derivedRestrictExtendByZeroMap, NatTrans.mapDerivedCategory_id]

/-- The comparison for a chain of inclusions is the composite of the two comparisons. -/
@[reassoc (attr := simp)]
lemma derivedRestrictExtendByZeroMap_comp (h : U ≤ V) (k : V ≤ W) :
    derivedRestrictExtendByZeroMap h ≫ derivedRestrictExtendByZeroMap k =
      derivedRestrictExtendByZeroMap (h.trans k) := by
  simp only [derivedRestrictExtendByZeroMap, ← NatTrans.mapDerivedCategory_comp,
    restrictExtendByZeroMap_comp]

@[reassoc (attr := simp)]
lemma derivedRestrictExtendByZeroMap_app_comp (h : U ≤ V) (k : V ≤ W)
    (E : DerivedCategory X.Modules) :
    (derivedRestrictExtendByZeroMap h).app E ≫ (derivedRestrictExtendByZeroMap k).app E =
      (derivedRestrictExtendByZeroMap (h.trans k)).app E :=
  NatTrans.congr_app (derivedRestrictExtendByZeroMap_comp h k) E

/-- The comparison into the full open, followed by the full-open isomorphism, is induced by the
counit of extension by zero. -/
@[reassoc (attr := simp)]
lemma derivedRestrictExtendByZeroMap_app_comp_topIso_hom_app (U : X.Opens)
    (E : DerivedCategory X.Modules) :
    (derivedRestrictExtendByZeroMap (le_top : U ≤ ⊤)).app E ≫
        derivedRestrictExtendByZeroTopIso.hom.app E =
      (NatTrans.mapDerivedCategory (extendByZeroAdjunction U).counit).app E ≫
        (Functor.mapDerivedCategoryIdIso X.Modules).hom.app E := by
  rw [derivedRestrictExtendByZeroTopIso_hom, ← NatTrans.comp_app, ← Category.assoc,
    ← NatTrans.mapDerivedCategory_comp, restrictExtendByZeroMap_counit, NatTrans.comp_app]

end Nested

end AlgebraicGeometry.Scheme.Modules
