/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.Monoidal
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.Homology.TotalComplex.Basic
public import TauCeti.CategoryTheory.Monoidal.TensorZeroDivisor

/-!
# Tensor zero-divisors in complexes of vector spaces

A pair of nonzero components of chain maps gives a nonzero map on the corresponding
summands of the total tensor product. This works for ordinary complexes, before passing
to homotopy classes, and needs only the two tensor products in the statement.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open TauCeti
open scoped TensorProduct

universe u

/-- Over a field, contracting one output against a linear functional detects the other. -/
theorem ModuleCat.noTensorZeroDivisorsHom (k : Type u) [Field k] :
    NoTensorZeroDivisorsHom (ModuleCat.{u} k) := by
  refine noTensorZeroDivisorsHom_iff.mpr ?_
  intro X Y Z W f g h
  refine or_iff_not_imp_left.mpr fun hf => ?_
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! he
    exact hf (by ext x; exact he x)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hx
  ext z
  have hz : f x ⊗ₜ[k] g z = 0 := by
    rw [← ModuleCat.MonoidalCategory.tensorHom_tmul, h]
    rfl
  have := congrArg ((TensorProduct.lid k W).toLinearMap ∘ₗ φ.rTensor W) hz
  simpa [hφ] using this

namespace HomologicalComplex

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
  [(curriedTensor C).Additive] [∀ X : C, ((curriedTensor C).obj X).Additive]
  {I : Type*} [AddMonoid I] [DecidableEq I] {c : ComplexShape I} [c.TensorSigns]
  {X Y Z W : HomologicalComplex C c} [HasTensor X Z] [HasTensor Y W]

/-- Tensoring two nonzero maps of complexes gives a nonzero map whenever this holds
in the coefficient category. -/
theorem tensorHom_ne_zero (hC : NoTensorZeroDivisorsHom C)
    {f : X ⟶ Y} {g : Z ⟶ W} (hf : f ≠ 0) (hg : g ≠ 0) : tensorHom f g ≠ 0 := by
  intro h
  have component {A B : HomologicalComplex C c} {u : A ⟶ B} (hu : u ≠ 0) :
      ∃ i, u.f i ≠ 0 := by
    by_contra! he
    exact hu (hom_ext _ _ he)
  obtain ⟨i, hi⟩ := component hf
  obtain ⟨j, hj⟩ := component hg
  apply hj
  apply Or.resolve_left _ hi
  apply noTensorZeroDivisorsHom_iff.mp hC (f.f i) (g.f j)
  apply zero_of_comp_mono (ιTensorObj Y W i j (i + j) rfl)
  rw [tensorHom_def, Category.assoc]
  have e := ι_mapBifunctorMap f g (curriedTensor C) c i j (i + j) rfl
  unfold tensorHom at h
  rw [h, zero_f, comp_zero] at e
  exact e.symm

/-- In particular, the tensor product of nonzero complexes of vector spaces is nonzero. -/
theorem not_isZero_tensorObj {k : Type u} [Field k]
    {A B : HomologicalComplex (ModuleCat.{u} k) c} [HasTensor A B]
    (hA : ¬ IsZero A) (hB : ¬ IsZero B) : ¬ IsZero (tensorObj A B) := by
  intro h
  exact tensorHom_ne_zero (ModuleCat.noTensorZeroDivisorsHom k)
    (mt (IsZero.iff_id_eq_zero A).mpr hA) (mt (IsZero.iff_id_eq_zero B).mpr hB)
    (h.eq_of_src _ _)

end HomologicalComplex
