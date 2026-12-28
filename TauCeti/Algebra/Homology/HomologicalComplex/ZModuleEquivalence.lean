/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# Homology under the equivalence between abelian groups and integer modules

The equivalence preserves the underlying sets of homology groups up to natural isomorphism.
-/

public section

universe u

open CategoryTheory

namespace HomologicalComplex

variable {ι : Type*} {c : ComplexShape ι}

/-- The natural isomorphism between the underlying sets of the homology in degree `j` of a
complex of abelian groups, computed over `ℤ` and computed in abelian groups. -/
noncomputable def intModHomologyIso (j : ι) :
    (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).inv.mapHomologicalComplex c ⋙
      homologyFunctor (ModuleCat.{u} ℤ) c j ⋙
      CategoryTheory.forget _ ≅
      homologyFunctor AddCommGrpCat.{u} c j ⋙ CategoryTheory.forget _ :=
  Functor.isoWhiskerRight
      ((forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).inv.mapHomologicalComplexCompHomologyFunctorIso
        c j)
      (CategoryTheory.forget _) ≪≫
    Functor.isoWhiskerLeft (homologyFunctor AddCommGrpCat.{u} c j)
      (Functor.isoWhiskerRight (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).asEquivalence.counitIso
        (CategoryTheory.forget AddCommGrpCat))

/-- The forward map applies the homology comparison followed by the counit. -/
@[simp]
lemma intModHomologyIso_hom_app_apply (j : ι) (K : HomologicalComplex AddCommGrpCat.{u} c)
    (x : (((forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).inv.mapHomologicalComplex c).obj
      K).homology j) :
    ConcreteCategory.hom (C := Type u)
      (X := ToType ((((forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).inv.mapHomologicalComplex c).obj
        K).homology j))
      (Y := ToType (K.homology j)) ((intModHomologyIso j).hom.app K) x =
      (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).asEquivalence.counitIso.hom.app (K.homology j)
        ((Functor.mapHomologicalComplexCompHomologyFunctorIso
          (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).inv
          c j).hom.app K x) := by
  -- Unfold the composite to expose the counit and homology comparison on elements.
  unfold intModHomologyIso
  rfl

/-- The inverse applies the inverse counit followed by the inverse homology comparison. -/
@[simp]
lemma intModHomologyIso_inv_app_apply (j : ι) (K : HomologicalComplex AddCommGrpCat.{u} c)
    (x : K.homology j) :
    ConcreteCategory.hom (C := Type u)
      (Y := ToType ((((forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).inv.mapHomologicalComplex c).obj
        K).homology j))
      (X := ToType (K.homology j)) ((intModHomologyIso j).inv.app K) x =
      ((forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).inv.mapHomologicalComplexCompHomologyFunctorIso
        c j).inv.app K
        ((forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).asEquivalence.counitIso.inv.app
          (K.homology j) x) := by
  -- Unfold the composite to expose the counit and homology comparison on elements.
  unfold intModHomologyIso
  rfl

end HomologicalComplex
