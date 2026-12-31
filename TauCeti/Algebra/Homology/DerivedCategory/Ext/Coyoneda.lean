/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.CategoryTheory.Linear.Yoneda

/-!
# `Ext` groups as a shifted coyoneda functor

For an object `Z` of an abelian category `C`, the functor `Extⁿ(Z, -)` is the composite of
placing an object in degree zero, shifting by `n` in the derived category, and applying the
additive coyoneda functor of `Z` placed in degree zero.
-/

public section

open CategoryTheory Functor DerivedCategory

universe w v u

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C] [HasExt.{w} C]

/-- The functor `Extⁿ(Z, -)` is the coyoneda functor of `Z[0]` applied to `-[0]` shifted
by `n` in the derived category. -/
noncomputable def extFunctorObjIsoPreadditiveCoyoneda (Z : C) (n : ℕ) :
    extFunctorObj Z n ≅ singleFunctor C 0 ⋙ shiftFunctor _ (n : ℤ) ⋙
      preadditiveCoyoneda.obj (Opposite.op ((singleFunctor C 0).obj Z)) := by
  refine NatIso.ofComponents (fun _ ↦ Ext.homAddEquiv.toAddCommGrpIso) ?_
  intro S T f
  ext x
  exact (Ext.hom_comp_singleFunctor_map_shift x f).symm

/-- The comparison sends an `Ext` class to its underlying shifted morphism. This is not a
`simp` lemma: `simp` rewrites the types in its left-hand side. -/
lemma extFunctorObjIsoPreadditiveCoyoneda_hom_app_apply (Z : C) (n : ℕ) {X : C}
    (x : Ext Z X n) :
    (extFunctorObjIsoPreadditiveCoyoneda Z n).hom.app X x = x.hom := by
  rfl

/-- The inverse comparison sends a shifted morphism to its `Ext` class. This is not a `simp`
lemma: `simp` rewrites the types in its left-hand side. -/
lemma extFunctorObjIsoPreadditiveCoyoneda_inv_app_apply (Z : C) (n : ℕ) {X : C}
    (x : (singleFunctor C 0).obj Z ⟶ ((singleFunctor C 0).obj X)⟦(n : ℤ)⟧) :
    (extFunctorObjIsoPreadditiveCoyoneda Z n).inv.app X x = Ext.homAddEquiv.symm x := by
  rfl

section Linear

variable (R : Type*) [CommRing R] [Linear R C]

/-- The linear Ext functor is shifted linear coyoneda from the degree-zero source. -/
noncomputable def linearExtFunctorObjIsoShiftLinearCoyoneda (Z : C) (n : ℕ) :
    linearExtFunctorObj R Z n ≅ singleFunctor C 0 ⋙ shiftFunctor _ (n : ℤ) ⋙
      (linearCoyoneda R _).obj (Opposite.op ((singleFunctor C 0).obj Z)) :=
  NatIso.ofComponents
    (fun F ↦ (Ext.homLinearEquiv (R := R) (X := Z) (Y := F) (n := n)).toModuleIso)
    (by
      intro F G f
      ext x
      exact (Ext.hom_comp_singleFunctor_map_shift x f).symm)

/-- The linear comparison sends an Ext class to its shifted morphism. -/
lemma linearExtFunctorObjIsoShiftLinearCoyoneda_hom_app_apply (Z : C) (n : ℕ) {F : C}
    (x : Ext Z F n) :
    (linearExtFunctorObjIsoShiftLinearCoyoneda R Z n).hom.app F x = x.hom := (rfl)

end Linear

end CategoryTheory.Abelian
