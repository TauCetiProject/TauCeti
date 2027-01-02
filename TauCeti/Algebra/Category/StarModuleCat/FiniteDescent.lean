/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.StarModuleCat.ComplexDescent
public import TauCeti.Algebra.Category.FGModuleCat.Basic

/-!
# Finite-dimensional descent from complex to real vector spaces

Taking the fixed vectors of a conjugate-linear involution preserves dimension and
restricts complex descent to an equivalence on finite-dimensional objects.
-/

public section

open CategoryTheory

universe u

namespace TauCeti

/-- Real points and complexification are inverse on the finite-dimensional subcategories. -/
@[expose, simps! functor_map_hom inverse_map_hom unitIso_hom_app_hom unitIso_inv_app_hom
  counitIso_hom_app_hom counitIso_inv_app_hom] noncomputable def finiteComplexDescent :
    ((ModuleCat.isFG ℂ).inverseImage
      (forget₂ (StarModuleCat.{u} ℂ) (ModuleCat ℂ))).FullSubcategory ≌ FGModuleCat.{u} ℝ :=
  complexDescent.symm.congrFullSubcategory (by
    funext V
    exact propext (finite_realPointsFunctor_obj_iff V))

end TauCeti

open TauCeti

/-- The descended object is the real space of fixed vectors. -/
@[simp] theorem CategoryTheory.ObjectProperty.FullSubcategory.finiteComplexDescent_functor_obj (V :
    ((ModuleCat.isFG ℂ).inverseImage
      (forget₂ (StarModuleCat.{u} ℂ) (ModuleCat ℂ))).FullSubcategory) :
    (finiteComplexDescent.functor.obj V).obj = realPointsFunctor.obj V.obj := (rfl)

/-- The inverse equips the complexification with its canonical involution. -/
@[simp] theorem FGModuleCat.finiteComplexDescent_inverse_obj (W : FGModuleCat.{u} ℝ) :
    (finiteComplexDescent.inverse.obj W).obj = complexificationFunctor.obj W.obj := (rfl)
