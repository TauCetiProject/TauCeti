/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Comparing short complexes using the kernel of the second map

A commuting square on the last two objects extends to a map of short complexes when
the first map in the target exhibits a kernel. In particular this gives comparison
maps into short exact sequences in an abelian category.
-/

public noncomputable section

namespace CategoryTheory.ShortComplex

open Limits

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    (T : ShortComplex C) {S : ShortComplex C}

variable (hT : IsLimit (KernelFork.ofι T.f T.zero)) (τ₂ : S.X₂ ⟶ T.X₂) (τ₃ : S.X₃ ⟶ T.X₃)
    (comm₂₃ : τ₂ ≫ T.g = S.g ≫ τ₃)

/-- Complete a commuting right square by lifting its left component through the kernel. -/
def homOfIsLimitKernelFork : S ⟶ T := by
  have hz : (S.f ≫ τ₂) ≫ T.g = 0 := by
    rw [Category.assoc, comm₂₃, ← Category.assoc, S.zero, zero_comp]
  exact homMk (hT.lift (KernelFork.ofι _ hz)) τ₂ τ₃ (Fork.IsLimit.lift_ι _) comm₂₃

@[simp] theorem homOfIsLimitKernelFork_τ₂ :
    (T.homOfIsLimitKernelFork hT τ₂ τ₃ comm₂₃).τ₂ = τ₂ := (rfl)

@[simp] theorem homOfIsLimitKernelFork_τ₃ :
    (T.homOfIsLimitKernelFork hT τ₂ τ₃ comm₂₃).τ₃ = τ₃ := (rfl)

end CategoryTheory.ShortComplex
