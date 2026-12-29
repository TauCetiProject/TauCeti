/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.StarModuleCat.ComplexDescent
public import TauCeti.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.ObjectProperty.Equivalence
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Finite-dimensional descent from complex to real vector spaces

Taking the fixed vectors of a conjugate-linear involution preserves dimension and
restricts complex descent to an equivalence on finite-dimensional objects.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u

namespace TauCeti

/-- Taking the real fixed vectors preserves the dimension, including infinite cardinals. -/
theorem rank_realPointsFunctor_obj (V : StarModuleCat.{u} ℂ) :
    Module.rank ℝ (realPointsFunctor.obj V) = Module.rank ℂ V := by
  let e := (forget₂ (StarModuleCat ℂ) (ModuleCat ℂ)).mapIso V.complexificationRealPointsIso
  have h : Module.rank ℂ (ℂ ⊗[ℝ] realPointsFunctor.obj V) = Module.rank ℂ V :=
    e.toLinearEquiv.rank_eq
  simpa only [Module.rank_baseChange, Cardinal.lift_uzero] using h

/-- The real dimension of the fixed vectors equals the complex dimension of the space. -/
@[simp] theorem finrank_realPointsFunctor_obj (V : StarModuleCat.{u} ℂ) :
    Module.finrank ℝ (realPointsFunctor.obj V) = Module.finrank ℂ V :=
  congrArg Cardinal.toNat (rank_realPointsFunctor_obj V)

/-- A complex vector space with conjugation is finite-dimensional precisely when its
real space of fixed vectors is finite-dimensional. -/
@[simp] theorem finite_realPointsFunctor_obj_iff (V : StarModuleCat.{u} ℂ) :
    Module.Finite ℝ (realPointsFunctor.obj V) ↔ Module.Finite ℂ V := by
  rw [← Module.rank_lt_aleph0_iff, ← Module.rank_lt_aleph0_iff, rank_realPointsFunctor_obj]

/-- Real points and complexification are inverse on the finite-dimensional subcategories. -/
@[expose] noncomputable def finiteComplexDescent :
    ((ModuleCat.isFG ℂ).inverseImage
      (forget₂ (StarModuleCat.{u} ℂ) (ModuleCat ℂ))).FullSubcategory ≌ FGModuleCat.{u} ℝ :=
  complexDescent.symm.congrFullSubcategory (by
    funext V
    exact propext (finite_realPointsFunctor_obj_iff V))

/-- The descended object is the real space of fixed vectors. -/
@[simp] theorem finiteComplexDescent_functor_obj (V :
    ((ModuleCat.isFG ℂ).inverseImage
      (forget₂ (StarModuleCat.{u} ℂ) (ModuleCat ℂ))).FullSubcategory) :
    (finiteComplexDescent.functor.obj V).obj = realPointsFunctor.obj V.obj := (rfl)

/-- The inverse equips the complexification with its canonical involution. -/
@[simp] theorem finiteComplexDescent_inverse_obj (W : FGModuleCat.{u} ℝ) :
    (finiteComplexDescent.inverse.obj W).obj = complexificationFunctor.obj W.obj := (rfl)

end TauCeti
