/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Faithfulness of conservative functors

A functor that reflects isomorphisms is faithful if it preserves an equalizer for each pair of
morphisms it identifies. The dual criterion uses coequalizers. For an additive functor it suffices
that
every morphism that it kills has a kernel which it preserves, or every such morphism has a cokernel
which it preserves. No other kernel or cokernel is needed, so the criterion applies to categories
that are not abelian, such as categories of flat objects.

## Main results

* `CategoryTheory.Functor.faithful_of_hasEqualizer_of_map_eq`: the equalizer criterion.
* `CategoryTheory.Functor.faithful_of_hasCoequalizer_of_map_eq`: the coequalizer criterion.

* `CategoryTheory.Functor.faithful_of_hasKernel_of_map_eq_zero`: an additive functor that reflects
  isomorphisms is faithful if each morphism that it kills has a kernel and it preserves this kernel.
* `CategoryTheory.Functor.faithful_of_hasCokernel_of_map_eq_zero`: the same with cokernels.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VI.7.
-/

public section

namespace CategoryTheory.Functor

open Limits

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) [F.ReflectsIsomorphisms]

/-- A functor that reflects isomorphisms is faithful if each pair of morphisms that it identifies
has an equalizer and the functor preserves this equalizer. -/
theorem faithful_of_hasEqualizer_of_map_eq
    (h : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), F.map f = F.map g →
      HasEqualizer f g ∧ PreservesLimit (parallelPair f g) F) : F.Faithful where
  map_injective {X Y} f g hfg := by
    obtain ⟨_, _⟩ := h f g hfg
    have : IsIso (F.map (equalizer.ι f g)) :=
      isIso_limit_cone_parallelPair_of_eq hfg (isLimitOfHasEqualizerOfPreservesLimit F f g)
    have := isIso_of_reflects_iso (equalizer.ι f g) F
    exact (cancel_epi (equalizer.ι f g)).mp (equalizer.condition f g)

/-- A functor that reflects isomorphisms is faithful if each pair of morphisms that it identifies
has a coequalizer and the functor preserves this coequalizer. -/
theorem faithful_of_hasCoequalizer_of_map_eq
    (h : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), F.map f = F.map g →
      HasCoequalizer f g ∧ PreservesColimit (parallelPair f g) F) : F.Faithful where
  map_injective {X Y} f g hfg := by
    obtain ⟨_, _⟩ := h f g hfg
    have : IsIso (F.map (coequalizer.π f g)) :=
      isIso_colimit_cocone_parallelPair_of_eq hfg
        (isColimitOfHasCoequalizerOfPreservesColimit F f g)
    have := isIso_of_reflects_iso (coequalizer.π f g) F
    exact (cancel_mono (coequalizer.π f g)).mp (coequalizer.condition f g)

variable [Preadditive C] [Preadditive D] [F.Additive]

/-- An additive functor that reflects isomorphisms is faithful if each morphism that it kills has a
kernel and the functor preserves this kernel. -/
theorem faithful_of_hasKernel_of_map_eq_zero
    (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), F.map f = 0 →
      HasKernel f ∧ PreservesLimit (parallelPair f 0) F) : F.Faithful := by
  apply faithful_of_hasEqualizer_of_map_eq F
  intro X Y f g hfg
  obtain ⟨_, _⟩ := h (f - g) (by rw [F.map_sub, hfg, sub_self])
  refine ⟨Preadditive.hasEqualizer_of_hasKernel f g, ?_⟩
  apply preservesLimit_of_preserves_limit_cone
    (Preadditive.isLimitForkOfKernelFork (kernelIsKernel (f - g)))
  refine (isLimitMapConeForkEquiv F (f := f) (g := g) (h := kernel.ι (f - g))
    (by rw [← sub_eq_zero, ← Preadditive.comp_sub, kernel.condition])).symm ?_
  have hk := KernelFork.mapIsLimit _ (kernelIsKernel (f - g)) F
  exact Preadditive.isLimitForkOfKernelFork
    (KernelFork.isLimitOfIsLimitOfIff' hk (F.map f - F.map g) (by simp [F.map_sub]))

/-- An additive functor that reflects isomorphisms is faithful if each morphism that it kills has a
cokernel and the functor preserves this cokernel. -/
theorem faithful_of_hasCokernel_of_map_eq_zero
    (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), F.map f = 0 →
      HasCokernel f ∧ PreservesColimit (parallelPair f 0) F) : F.Faithful := by
  apply faithful_of_hasCoequalizer_of_map_eq F
  intro X Y f g hfg
  obtain ⟨_, _⟩ := h (f - g) (by rw [F.map_sub, hfg, sub_self])
  refine ⟨Preadditive.hasCoequalizer_of_hasCokernel f g, ?_⟩
  apply preservesColimit_of_preserves_colimit_cocone
    (Preadditive.isColimitCoforkOfCokernelCofork (cokernelIsCokernel (f - g)))
  refine (isColimitMapCoconeCoforkEquiv F (f := f) (g := g) (h := cokernel.π (f - g))
    (by rw [← sub_eq_zero, ← Preadditive.sub_comp, cokernel.condition])).symm ?_
  have hk := CokernelCofork.mapIsColimit _ (cokernelIsCokernel (f - g)) F
  exact Preadditive.isColimitCoforkOfCokernelCofork
    (CokernelCofork.isColimitOfIsColimitOfIff' hk (F.map f - F.map g) (by simp [F.map_sub]))

end CategoryTheory.Functor
