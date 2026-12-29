/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DG.ClosedCategory
public import TauCeti.CategoryTheory.DG.FullSubcategory
public import TauCeti.CategoryTheory.DG.HomotopyCategory

/-!
# Composition with closed morphisms of a DG category

A closed degree-zero morphism induces cochain maps of Hom complexes by precomposition and
postcomposition. The Leibniz rule ensures that these maps commute with the differential.
-/

public section

open CategoryTheory

namespace TauCeti

universe v u

variable {R : Type v} [CommRing R] {C : Type u} [DGCategory R C] {X Y Z : C}

/-- Postcomposition by a closed morphism as a cochain map of Hom complexes. -/
noncomputable def dgHomComplexPostcomp (X : C) (g : dgCycles R Y Z) :
    dgHomComplex R X Y ⟶ dgHomComplex R X Z :=
  eHomWhiskerLeft (CochainComplex (ModuleCat.{v} R) ℤ)
    (ForgetEnrichment.of _ X) (dgClosedHomOf R g.val g.property)

/-- The degreewise formula for postcomposition. -/
@[simp]
theorem dgHomComplexPostcomp_f_apply (X : C) (g : dgCycles R Y Z) (d : ℤ)
    (z : DGHom R d X Y) :
    ((dgHomComplexPostcomp X g).f d).hom z = dgComp R z g.val (add_zero d) := by
  have h := eHomWhiskerLeft_f_apply R (ForgetEnrichment.of _ X)
    (dgClosedHomOf R g.val g.property) d z
  rw [dgClosedHom_dgClosedHomOf] at h
  exact h

/-- In degree-zero homology, postcomposition by a closed morphism induces postcomposition
by its class in the DG homotopy category. -/
@[simp]
theorem homologyMap_dgHomComplexPostcomp_apply (f : DGHom R 0 Y Z) (hf : f ∈ dgCycles R Y Z)
    (g : DGHomotopyCategory.of R X ⟶ DGHomotopyCategory.of R Y) :
    (HomologicalComplex.homologyMap (dgHomComplexPostcomp X ⟨f, hf⟩) 0).hom g =
      g ≫ DGHomotopyCategory.homOf R f hf := by
  obtain ⟨g, hg, rfl⟩ := DGHomotopyCategory.exists_homOf_eq R g
  rw [DGHomotopyCategory.homOf_comp, DGHomotopyCategory.homOf_def,
    homologyMap_dgHomotopyClass, DGHomotopyCategory.homOf_def]
  congr 1
  rw [dgCompZero_def]
  exact dgHomComplexPostcomp_f_apply _ ⟨f, hf⟩ 0 g

/-- Precomposition by a closed morphism as a cochain map of Hom complexes. -/
noncomputable def dgHomComplexPrecomp (f : dgCycles R X Y) (Z : C) :
    dgHomComplex R Y Z ⟶ dgHomComplex R X Z :=
  eHomWhiskerRight (CochainComplex (ModuleCat.{v} R) ℤ)
    (dgClosedHomOf R f.val f.property) (ForgetEnrichment.of _ Z)

/-- The degreewise formula for precomposition. -/
@[simp]
theorem dgHomComplexPrecomp_f_apply (f : dgCycles R X Y) (Z : C) (d : ℤ)
    (z : DGHom R d Y Z) :
    ((dgHomComplexPrecomp f Z).f d).hom z = dgComp R f.val z (zero_add d) := by
  have h := eHomWhiskerRight_f_apply R (dgClosedHomOf R f.val f.property)
    (ForgetEnrichment.of _ Z) d z
  rw [dgClosedHom_dgClosedHomOf] at h
  exact h

/-- In degree-zero homology, precomposition by a closed morphism induces precomposition
by its class in the DG homotopy category. -/
@[simp]
theorem homologyMap_dgHomComplexPrecomp_apply (f : DGHom R 0 X Y) (hf : f ∈ dgCycles R X Y)
    (g : DGHomotopyCategory.of R Y ⟶ DGHomotopyCategory.of R Z) :
    (HomologicalComplex.homologyMap (dgHomComplexPrecomp ⟨f, hf⟩ Z) 0).hom g =
      DGHomotopyCategory.homOf R f hf ≫ g := by
  obtain ⟨g, hg, rfl⟩ := DGHomotopyCategory.exists_homOf_eq R g
  rw [DGHomotopyCategory.homOf_comp, DGHomotopyCategory.homOf_def,
    homologyMap_dgHomotopyClass, DGHomotopyCategory.homOf_def]
  congr 1
  rw [dgCompZero_def]
  exact dgHomComplexPrecomp_f_apply ⟨f, hf⟩ _ 0 g

namespace DGFullSubcategory

variable {P : C → Prop} {X Y Z : DGFullSubcategory P}

/-- Postcomposition in a full DG subcategory is ambient postcomposition. -/
theorem dgHomComplexPostcomp_eq (X : DGFullSubcategory P) (g : dgCycles R Y Z)
    (g' : dgCycles R Y.obj Z.obj) (hg : g.val = g'.val) :
    dgHomComplexPostcomp X g = dgHomComplexPostcomp X.obj g' := by
  ext d : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rw [dgHomComplexPostcomp_f_apply, dgHomComplexPostcomp_f_apply, DGFullSubcategory.dgComp_eq, hg]

/-- Precomposition in a full DG subcategory is ambient precomposition. -/
theorem dgHomComplexPrecomp_eq (f : dgCycles R X Y) (Z : DGFullSubcategory P)
    (f' : dgCycles R X.obj Y.obj) (hf : f.val = f'.val) :
    dgHomComplexPrecomp f Z = dgHomComplexPrecomp f' Z.obj := by
  ext d : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rw [dgHomComplexPrecomp_f_apply, dgHomComplexPrecomp_f_apply, DGFullSubcategory.dgComp_eq, hf]

end DGFullSubcategory

end TauCeti
