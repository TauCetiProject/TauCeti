/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Localization.Adjunction

/-!
# Adjunctions on homological complexes

An adjunction between functors preserving zero morphisms induces an adjunction on complexes
of any fixed shape. Its unit, counit and transposition of chain maps are computed degreewise.
In particular, applying this construction to extension and restriction of scalars gives the
adjunction on unbounded module complexes used to derive extension of scalars.

The construction on complexes uses Mathlib's `NatTrans.mapHomologicalComplex` for the unit
and counit; no exactness, boundedness or existence of homology is required.

An adjunction of additive functors also descends to homotopy categories
(`Adjunction.mapHomotopyCategory`) when the quotient functors localize at homotopy
equivalences. Its unit and counit are the images of those on complexes.
-/

public section

namespace CategoryTheory.Adjunction

open Limits HomologicalComplex

variable {C D : Type*} [Category* C] [Category* D]
  [HasZeroMorphisms C] [HasZeroMorphisms D]
  {F : C ⥤ D} {G : D ⥤ C} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  (adj : F ⊣ G) {ι : Type*} (c : ComplexShape ι)

/-- An adjunction of zero-preserving functors lifts degreewise to homological complexes. -/
def mapHomologicalComplex : F.mapHomologicalComplex c ⊣ G.mapHomologicalComplex c where
  unit := (Functor.mapHomologicalComplexIdIso C c).inv ≫
    adj.unit.mapHomologicalComplex c
  counit := adj.counit.mapHomologicalComplex c ≫
    (Functor.mapHomologicalComplexIdIso D c).hom
  left_triangle_components K := by
    ext i
    simp
  right_triangle_components K := by
    ext i
    simp

/-- The unit of the lifted adjunction is the original unit in each degree. -/
@[simp]
theorem mapHomologicalComplex_unit_app_f (K : HomologicalComplex C c) (i : ι) :
    ((adj.mapHomologicalComplex c).unit.app K).f i = adj.unit.app (K.X i) := by
  simp [mapHomologicalComplex]

/-- The counit of the lifted adjunction is the original counit in each degree. -/
@[simp]
theorem mapHomologicalComplex_counit_app_f (K : HomologicalComplex D c) (i : ι) :
    ((adj.mapHomologicalComplex c).counit.app K).f i = adj.counit.app (K.X i) := by
  simp [mapHomologicalComplex]

/-- Transposition of a chain map is transposition of its components. -/
@[simp]
theorem mapHomologicalComplex_homEquiv_f
    (K : HomologicalComplex C c) (L : HomologicalComplex D c)
    (f : (F.mapHomologicalComplex c).obj K ⟶ L) (i : ι) :
    ((adj.mapHomologicalComplex c).homEquiv K L f).f i =
      adj.homEquiv (K.X i) (L.X i) (f.f i) := by
  simp [homEquiv_unit]

/-- Inverse transposition of a chain map is inverse transposition of its components. -/
@[simp]
theorem mapHomologicalComplex_homEquiv_symm_f
    (K : HomologicalComplex C c) (L : HomologicalComplex D c)
    (f : K ⟶ (G.mapHomologicalComplex c).obj L) (i : ι) :
    (((adj.mapHomologicalComplex c).homEquiv K L).symm f).f i =
      (adj.homEquiv (K.X i) (L.X i)).symm (f.f i) := by
  simp [homEquiv_counit]

section Homotopy

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {L : C ⥤ D} {R : D ⥤ C} [L.Additive] (a : L ⊣ R) {ι : Type*} (c : ComplexShape ι)

variable [(HomotopyCategory.quotient C c).IsLocalization (homotopyEquivalences C c)]
  [(HomotopyCategory.quotient D c).IsLocalization (homotopyEquivalences D c)]

/-- An additive adjunction descends to homotopy categories when the quotients localize
at homotopy equivalences. -/
noncomputable def mapHomotopyCategory :
    letI := a.right_adjoint_additive
    L.mapHomotopyCategory c ⊣ R.mapHomotopyCategory c := by
  letI := a.right_adjoint_additive
  letI : CatCommSq (L.mapHomologicalComplex c) (HomotopyCategory.quotient _ _)
      (HomotopyCategory.quotient _ _) (L.mapHomotopyCategory c) :=
    ⟨(L.mapHomotopyCategoryFactors _).symm⟩
  letI : CatCommSq (R.mapHomologicalComplex c) (HomotopyCategory.quotient _ _)
      (HomotopyCategory.quotient _ _) (R.mapHomotopyCategory c) :=
    ⟨(R.mapHomotopyCategoryFactors _).symm⟩
  exact
  (a.mapHomologicalComplex c).localization (HomotopyCategory.quotient _ _)
    (homotopyEquivalences _ _) (HomotopyCategory.quotient _ _) (homotopyEquivalences _ _) _ _

/-- The unit of the adjunction on homotopy categories is the image of the unit on complexes. -/
@[simp]
lemma mapHomotopyCategory_unit_app (K : HomologicalComplex C c) :
    letI := a.right_adjoint_additive
    (a.mapHomotopyCategory c).unit.app ((HomotopyCategory.quotient C c).obj K) =
      (HomotopyCategory.quotient C c).map ((a.mapHomologicalComplex c).unit.app K) := by
  have := a.right_adjoint_additive
  have hL := (L.mapHomotopyCategoryFactors c).inv_hom_id_app K
  have hR := (R.mapHomotopyCategoryFactors c).inv_hom_id_app ((L.mapHomologicalComplex c).obj K)
  simp only [Functor.mapHomotopyCategoryFactors_hom_app, Category.comp_id] at hL hR
  simp [mapHomotopyCategory, hL, hR]

/-- The counit of the adjunction on homotopy categories is the image of the counit on
complexes. -/
@[simp]
lemma mapHomotopyCategory_counit_app (K : HomologicalComplex D c) :
    letI := a.right_adjoint_additive
    (a.mapHomotopyCategory c).counit.app ((HomotopyCategory.quotient D c).obj K) =
      (HomotopyCategory.quotient D c).map ((a.mapHomologicalComplex c).counit.app K) := by
  simp only [mapHomotopyCategory, localization_counit_app, Iso.symm_inv,
    Functor.mapHomotopyCategoryFactors_hom_app]
  exact (Functor.map_id _ _ =≫ _).trans ((Category.id_comp _).trans (Category.id_comp _))

end Homotopy

end CategoryTheory.Adjunction
