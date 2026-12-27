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

/-- The homology of a complex of abelian groups does not change when it is read over `ℤ`. -/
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

end HomologicalComplex
