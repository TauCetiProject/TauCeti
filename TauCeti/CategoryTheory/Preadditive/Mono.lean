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
# Functors to preadditive categories preserving monomorphisms or epimorphisms

A functor to a preadditive category that preserves zero morphisms and kernels preserves
monomorphisms, if its source has kernels
(`CategoryTheory.Functor.preservesMonomorphisms_of_preservesKernels`). Dually, one that preserves
zero morphisms and cokernels preserves epimorphisms, if its source has cokernels
(`CategoryTheory.Functor.preservesEpimorphisms_of_preservesCokernels`). Mathlib's
`CategoryTheory.NormalEpiCategory.preservesMonomorphisms_of_preservesKernels` and
`CategoryTheory.NormalMonoCategory.preservesEpimorphisms_of_preservesCokernels` assume normality
of the target instead of preadditivity.

In particular, a monomorphism of functors to a preadditive category with equalizers is a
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

/-- A functor to a preadditive category that preserves zero morphisms and cokernels preserves
epimorphisms: it sends the zero cokernel of an epimorphism to a zero cokernel. -/
theorem Functor.preservesEpimorphisms_of_preservesCokernels {E : Type*} [Category* E]
    [HasZeroMorphisms E] [HasCokernels E] (F : E ⥤ D) [F.PreservesZeroMorphisms]
    [∀ {X Y : E} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) F] :
    F.PreservesEpimorphisms where
  preserves f _ :=
    Preadditive.epi_of_isZero_cokernel' _ (CokernelCofork.mapIsColimit _ (cokernelIsCokernel f) F)
      (F.map_isZero (isZero_cokernel_of_epi f))

/-- A monomorphism of functors to a preadditive category with equalizers is a monomorphism at
each object: evaluation preserves kernels. -/
theorem NatTrans.mono_app_of_hasEqualizers [HasEqualizers D] {F G : C ⥤ D} (i : F ⟶ G)
    [Mono i] (Y : C) : Mono (i.app Y) :=
  have := Functor.preservesMonomorphisms_of_preservesKernels ((evaluation C D).obj Y)
  inferInstanceAs (Mono (((evaluation C D).obj Y).map i))

end CategoryTheory
