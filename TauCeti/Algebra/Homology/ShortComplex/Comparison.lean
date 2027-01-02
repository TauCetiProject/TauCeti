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

/-- Extend a commuting right square to a morphism of short complexes by factoring
`S.f ≫ τ₂` through the kernel `T.f`. -/
def homOfIsLimitKernelFork : S ⟶ T := by
  let a : Arrow.mk S.g ⟶ Arrow.mk T.g := Arrow.homMk' τ₂ τ₃ comm₂₃
  let s := KernelFork.ofι S.f S.zero
  exact homMk (s.mapOfIsLimit hT a) τ₂ τ₃ (s.mapOfIsLimit_ι hT a) comm₂₃

@[simp] theorem homOfIsLimitKernelFork_τ₂ :
    (T.homOfIsLimitKernelFork hT τ₂ τ₃ comm₂₃).τ₂ = τ₂ := (rfl)

@[simp] theorem homOfIsLimitKernelFork_τ₃ :
    (T.homOfIsLimitKernelFork hT τ₂ τ₃ comm₂₃).τ₃ = τ₃ := (rfl)

end CategoryTheory.ShortComplex
