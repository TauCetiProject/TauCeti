/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.Category.Grp.Basic

/-!
# Trivial homomorphisms and natural transformations

Composing a homomorphism of commutative groups with a trivial homomorphism on either side
gives the trivial homomorphism.
The trivial homomorphisms between the values of two functors to `CommGrpCat`
form a natural transformation.
-/

public section

open CategoryTheory

namespace TauCeti.CommGrpCat

universe u

variable {A B C : _root_.CommGrpCat.{u}}

/-- Postcomposition of the trivial homomorphism is trivial. -/
@[simp]
theorem one_comp (k : B ⟶ C) : (1 : A ⟶ B) ≫ k = 1 := by
  ext x
  simp only [_root_.CommGrpCat.comp_apply, _root_.CommGrpCat.one_apply, map_one]

/-- Precomposition of the trivial homomorphism is trivial. -/
@[simp]
theorem comp_one (k : A ⟶ B) : k ≫ (1 : B ⟶ C) = 1 := by
  ext x
  simp only [_root_.CommGrpCat.comp_apply, _root_.CommGrpCat.one_apply]

/-- The natural transformation between two commutative group-valued functors whose
components are trivial homomorphisms. -/
def trivialNatTrans {J : Type*} [Category* J] (F G : J ⥤ _root_.CommGrpCat.{u}) : F ⟶ G where
  app _ := 1
  naturality _ _ _ := by simp only [comp_one, one_comp]

/-- Every component of the trivial natural transformation is the trivial homomorphism. -/
@[simp]
theorem trivialNatTrans_app {J : Type*} [Category* J] (F G : J ⥤ _root_.CommGrpCat.{u}) (j : J) :
    (trivialNatTrans F G).app j = 1 := (rfl)

end TauCeti.CommGrpCat
