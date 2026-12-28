/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import TauCeti.LinearAlgebra.TensorProduct.Separation
public import TauCeti.CategoryTheory.Monoidal.TensorZeroDivisor.Basic

/-!
# Tensor products of linear maps over a field

The monoidal category of vector spaces has no tensor zero-divisors on morphisms.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open TauCeti
open scoped TensorProduct

universe u

/-- Over a field the tensor product of two nonzero linear maps is nonzero. -/
theorem ModuleCat.noTensorZeroDivisorsHom (k : Type u) [Field k] :
    NoTensorZeroDivisorsHom (ModuleCat.{u} k) := by
  refine noTensorZeroDivisorsHom_iff.mpr ?_
  intro X Y Z W f g h
  refine or_iff_not_imp_left.mpr fun hf => ?_
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! he
    exact hf (by ext x; exact he x)
  ext z
  by_contra hz
  apply tmul_ne_zero (R := k) hx hz
  rw [← ModuleCat.MonoidalCategory.tensorHom_tmul, h]
  -- The concrete zero morphism on the tensor carrier evaluates to zero by definition.
  rfl
