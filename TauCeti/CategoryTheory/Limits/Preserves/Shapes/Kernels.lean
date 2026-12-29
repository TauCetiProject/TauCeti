/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Kernels and cokernels under a functor preserving them

For a functor `F` preserving the kernel of `f`, the value of `F` on `kernel f` is the kernel of
`F.map f` (Mathlib's `PreservesKernel.iso`), so it vanishes when `F.map f` is a monomorphism;
dually for cokernels. If `F` sends a short complex `S` to a short exact one in a balanced
preadditive category, then `F` sends the comparison map `S.X₁ ⟶ kernel S.g` to an isomorphism.

In preadditive categories the coequalizer of `f` and `g` is the cokernel of `f - g`, so an additive
functor that preserves this cokernel preserves the coequalizer. This refines Mathlib's
`CategoryTheory.Functor.preservesCoequalizer_of_preservesCokernels`, which assumes that the functor
preserves all cokernels; the proof follows the same reduction to the cokernel of `f - g`.

## Main results

* `CategoryTheory.Functor.mapParallelPairZeroIso`: a functor preserving zero morphisms
  preserves zero parallel pairs, with identity components.
* `CategoryTheory.Functor.isZero_obj_kernel_of_mono_map`: `F.obj (kernel f)` vanishes if
  `F.map f` is a monomorphism.
* `CategoryTheory.Functor.isZero_obj_cokernel_of_epi_map`: `F.obj (cokernel f)` vanishes if
  `F.map f` is an epimorphism.
* `CategoryTheory.Functor.isIso_map_kernelLift_of_shortExact`: `F.map (kernel.lift S.g S.f _)`
  is an isomorphism if `S.map F` is short exact.
* `CategoryTheory.Functor.preservesColimit_parallelPair_of_sub`: an additive functor that preserves
  the cokernel of `f - g` preserves the coequalizer of `f` and `g`.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D]

section HasZeroMorphisms

variable [HasZeroMorphisms C] [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- A zero-preserving functor takes the parallel pair `(f, 0)` to `(F.map f, 0)`. -/
def mapParallelPairZeroIso {X Y : C} (f : X ⟶ Y) :
    parallelPair f 0 ⋙ F ≅ parallelPair (F.map f) 0 :=
  parallelPair.ext (Iso.refl _) (Iso.refl _) (by simp) (by simp)

@[simp]
lemma mapParallelPairZeroIso_hom_app_zero {X Y : C} (f : X ⟶ Y) :
    (F.mapParallelPairZeroIso f).hom.app WalkingParallelPair.zero = 𝟙 (F.obj X) := by
  unfold mapParallelPairZeroIso
  rfl

@[simp]
lemma mapParallelPairZeroIso_hom_app_one {X Y : C} (f : X ⟶ Y) :
    (F.mapParallelPairZeroIso f).hom.app WalkingParallelPair.one = 𝟙 (F.obj Y) := by
  unfold mapParallelPairZeroIso
  rfl

@[simp]
lemma mapParallelPairZeroIso_inv_app_zero {X Y : C} (f : X ⟶ Y) :
    (F.mapParallelPairZeroIso f).inv.app WalkingParallelPair.zero = 𝟙 (F.obj X) := by
  unfold mapParallelPairZeroIso
  rfl

@[simp]
lemma mapParallelPairZeroIso_inv_app_one {X Y : C} (f : X ⟶ Y) :
    (F.mapParallelPairZeroIso f).inv.app WalkingParallelPair.one = 𝟙 (F.obj Y) := by
  unfold mapParallelPairZeroIso
  rfl

/-- If `F` preserves the kernel of `f` and `F.map f` is a monomorphism, then `F` sends the kernel
of `f` to a zero object. -/
lemma isZero_obj_kernel_of_mono_map {X Y : C} (f : X ⟶ Y) [HasKernel f]
    [PreservesLimit (parallelPair f 0) F] [Mono (F.map f)] : IsZero (F.obj (Limits.kernel f)) :=
  (isZero_kernel_of_mono (F.map f)).of_iso (PreservesKernel.iso F f)

/-- If `F` preserves the cokernel of `f` and `F.map f` is an epimorphism, then `F` sends the
cokernel of `f` to a zero object. -/
lemma isZero_obj_cokernel_of_epi_map {X Y : C} (f : X ⟶ Y) [HasCokernel f]
    [PreservesColimit (parallelPair f 0) F] [Epi (F.map f)] : IsZero (F.obj (cokernel f)) :=
  (isZero_cokernel_of_epi (F.map f)).of_iso (PreservesCokernel.iso F f)

end HasZeroMorphisms

section Balanced

variable [HasZeroMorphisms C] [Preadditive D] [Balanced D] (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- If `F` preserves the kernel of `S.g` and sends the short complex `S` to a short exact one in a
balanced preadditive category, then `F` sends the comparison map `S.X₁ ⟶ kernel S.g` to an
isomorphism. -/
lemma isIso_map_kernelLift_of_shortExact {S : ShortComplex C} [HasKernel S.g]
    [PreservesLimit (parallelPair S.g 0) F] (hS : (S.map F).ShortExact) :
    IsIso (F.map (kernel.lift S.g S.f S.zero)) := by
  -- after the comparison iso, this is the comparison map of the short exact sequence `S.map F`
  have := hS.exact.hasHomology
  have : HasKernel (S.map F).g := inferInstanceAs (HasKernel (F.map S.g))
  have : Mono (S.map F).f := hS.mono_f
  have : Mono (kernel.lift (S.map F).g (S.map F).f (S.map F).zero) :=
    mono_of_mono_fac (kernel.lift_ι _ _ _)
  have : Epi (kernel.lift (S.map F).g (S.map F).f (S.map F).zero) :=
    ShortComplex.Exact.epi_kernelLift (S := S.map F) hS.exact
  have : IsIso (kernel.lift (S.map F).g (S.map F).f (S.map F).zero) := isIso_of_mono_of_epi _
  have : IsIso (F.map (kernel.lift S.g S.f S.zero) ≫ kernelComparison S.g F) := by
    rw [map_lift_kernelComparison S.g F S.zero]
    exact this
  exact IsIso.of_isIso_comp_right _ (kernelComparison S.g F)

end Balanced

section Preadditive

variable [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]

/-- An additive functor that preserves the cokernel of `f - g` preserves the coequalizer of `f` and
`g`. -/
theorem preservesColimit_parallelPair_of_sub {X Y : C} (f g : X ⟶ Y)
    [PreservesColimit (parallelPair (f - g) 0) F] : PreservesColimit (parallelPair f g) F where
  preserves {c : Cofork f g} hc := by
    have hc' : IsColimit (Cofork.ofπ c.π c.condition) := hc.ofIsoColimit (Cofork.isoCoforkOfπ c)
    have hF := CokernelCofork.mapIsColimit _ (Preadditive.isColimitCokernelCoforkOfCofork hc') F
    refine (preservesColimit_of_preserves_colimit_cocone hc'
      ((isColimitMapCoconeCoforkEquiv F c.condition).symm
        (Cofork.IsColimit.mk' _ fun s ↦ ?_))).preserves hc
    have hs : F.map (f - g) ≫ s.π = 0 := by
      rw [F.map_sub, Preadditive.sub_comp, s.condition, sub_self]
    obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' hF s.π hs
    exact ⟨l, hl, fun {m} hm ↦ Cofork.IsColimit.hom_ext hF (hm.trans hl.symm)⟩

end Preadditive

end CategoryTheory.Functor
