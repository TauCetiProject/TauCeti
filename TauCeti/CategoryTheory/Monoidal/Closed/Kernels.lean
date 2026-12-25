/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.CategoryTheory.Monoidal.Closed.Basic

/-!
# Internal Hom and cokernel presentations

In a braided closed category with zero morphisms, internal Hom in its first variable takes a
cokernel presentation to a kernel. In particular, a finite free presentation of a module
sheaf expresses its internal Hom as a kernel between internal Homs from finite free sheaves.

The construction uses Mathlib's preservation of limits by
`MonoidalClosed.internalHom.flip.obj` and the opposite of a cokernel cofork.

For a short complex `S`, the precompositions form a short complex
`CategoryTheory.ShortComplex.ihomShortComplex`. In an abelian category, if `S` is exact and its
second map is an epimorphism, then this complex is short exact as soon as precomposition with the
first map of `S` is an epimorphism
(`CategoryTheory.ShortComplex.Exact.ihomShortComplex_shortExact`).
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite

namespace TauCeti

noncomputable section

variable {C : Type*} [Category* C] [HasZeroMorphisms C]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalClosed C]
  {A B M : C} (f : A ⟶ B) (g : B ⟶ M) (w : f ≫ g = 0)
  (h : IsColimit (CokernelCofork.ofπ g w)) (N : C)

include w in
/-- Precomposition reverses a zero composite into a zero composite of internal Hom maps. -/
@[reassoc (attr := simp)]
theorem pre_app_comp_pre_app_eq_zero : (pre g).app N ≫ (pre f).app N = 0 := by
  rw [← NatTrans.comp_app, ← pre_map, w, pre_app_zero]

/-- Internal Hom turns a cokernel presentation into a kernel presentation, by precomposition.
No projectivity or finiteness condition is needed. -/
def isLimitKernelForkPreOfIsColimit :
    IsLimit (KernelFork.ofι ((pre g).app N)
      (f := (pre f).app N) (pre_app_comp_pre_app_eq_zero f g w N)) :=
  KernelFork.mapIsLimit _ (CokernelCofork.IsColimit.ofπOp g w h) (internalHom.flip.obj N)

/-- The internal Hom from the cokernel term of a presentation is canonically the kernel of
precomposition with its relation map. -/
def ihomIsoKernelOfIsColimit [HasKernel ((pre f).app N)] :
    (ihom M).obj N ≅ kernel ((pre f).app N) :=
  (isLimitKernelForkPreOfIsColimit f g w h N).conePointUniqueUpToIso (limit.isLimit _)

/-- The kernel inclusion is precomposition with the presentation's quotient map. -/
@[reassoc (attr := simp)]
theorem ihomIsoKernelOfIsColimit_hom_ι [HasKernel ((pre f).app N)] :
    (ihomIsoKernelOfIsColimit f g w h N).hom ≫ kernel.ι ((pre f).app N) =
      (pre g).app N :=
  (isLimitKernelForkPreOfIsColimit f g w h N).conePointUniqueUpToIso_hom_comp
    (limit.isLimit _) WalkingParallelPair.zero

-- The body is exposed so that the terms of the sequence are visible to its users.
/-- The complex `[X₃, N] ⟶ [X₂, N] ⟶ [X₁, N]` of precompositions with the maps of a short complex
`X₁ ⟶ X₂ ⟶ X₃`. -/
@[expose, implicit_reducible, simps X₁ X₂ X₃ f g]
def _root_.CategoryTheory.ShortComplex.ihomShortComplex (S : ShortComplex C) (N : C) :
    ShortComplex C :=
  ShortComplex.mk ((pre S.g).app N) ((pre S.f).app N)
    (pre_app_comp_pre_app_eq_zero S.f S.g S.zero N)

end

/-- In an abelian category, if `X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` is exact and precomposition `[X₂, N] ⟶ [X₁, N]`
with `X₁ ⟶ X₂` is an epimorphism, then `0 ⟶ [X₃, N] ⟶ [X₂, N] ⟶ [X₁, N] ⟶ 0` is short exact. -/
theorem _root_.CategoryTheory.ShortComplex.Exact.ihomShortComplex_shortExact
    {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [BraidedCategory C]
    [MonoidalClosed C] {S : ShortComplex C} (hS : S.Exact) [Epi S.g] (N : C)
    [Epi ((pre S.f).app N)] : (S.ihomShortComplex N).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _
    (isLimitKernelForkPreOfIsColimit S.f S.g S.zero hS.gIsCokernel N)
  mono_f := MonoidalClosed.mono_pre_app S.g N
  epi_g := inferInstanceAs (Epi ((pre S.f).app N))

end TauCeti
