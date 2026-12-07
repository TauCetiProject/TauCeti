/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Monomorphisms and kernels into preadditive categories

A functor to a preadditive category that preserves zero morphisms and kernels preserves
monomorphisms (`CategoryTheory.Functor.preservesMonomorphisms_of_preservesKernels`). In
particular, a monomorphism of functors to a preadditive category with equalizers is a
monomorphism at each object (`CategoryTheory.NatTrans.mono_app_of_hasEqualizers`).
-/

public section

open CategoryTheory Limits

namespace CategoryTheory

variable {C : Type*} [Category* C] {D : Type*} [Category* D] [Preadditive D]

/-- A functor to a preadditive category that preserves zero morphisms and kernels preserves
monomorphisms: it sends the zero kernel of a monomorphism to a zero kernel. -/
theorem Functor.preservesMonomorphisms_of_preservesKernels {E : Type*} [Category* E]
    [HasZeroMorphisms E] [HasKernels E] (F : E ⥤ D) [F.PreservesZeroMorphisms]
    [∀ {X Y : E} (f : X ⟶ Y), PreservesLimit (parallelPair f 0) F] :
    F.PreservesMonomorphisms where
  preserves f _ :=
    Preadditive.mono_of_isZero_kernel' _ (KernelFork.mapIsLimit _ (kernelIsKernel f) F)
      (F.map_isZero (isZero_kernel_of_mono f))

/-- A monomorphism of functors to a preadditive category with equalizers is a monomorphism at
each object: evaluation preserves kernels. -/
theorem NatTrans.mono_app_of_hasEqualizers [HasEqualizers D] {F G : C ⥤ D} (i : F ⟶ G)
    [Mono i] (Y : C) : Mono (i.app Y) :=
  have := Functor.preservesMonomorphisms_of_preservesKernels ((evaluation C D).obj Y)
  inferInstanceAs (Mono (((evaluation C D).obj Y).map i))

end CategoryTheory
