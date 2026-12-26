/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Conservative additive functors that are faithful

An additive functor that reflects isomorphisms need not be faithful. It is faithful as soon as
every morphism that it kills has a kernel which it preserves, or every such morphism has a cokernel
which it preserves. No other kernel or cokernel is needed, so the criterion applies to categories
that are not abelian, such as categories of flat objects.

## Main results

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

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D] (F : C ⥤ D)
  [F.Additive] [F.ReflectsIsomorphisms]

/-- An additive functor that reflects isomorphisms is faithful if each morphism that it kills has a
kernel and the functor preserves this kernel. -/
theorem faithful_of_hasKernel_of_map_eq_zero
    (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), F.map f = 0 →
      HasKernel f ∧ PreservesLimit (parallelPair f 0) F) : F.Faithful where
  map_injective {X Y} f g hfg := by
    have hzero : F.map (f - g) = 0 := by rw [F.map_sub, hfg, sub_self]
    obtain ⟨_, _⟩ := h _ hzero
    have : IsIso (F.map (kernel.ι (f - g))) :=
      KernelFork.IsLimit.isIso_ι _ (KernelFork.mapIsLimit _ (kernelIsKernel (f - g)) F) hzero
    have := isIso_of_reflects_iso (kernel.ι (f - g)) F
    exact sub_eq_zero.mp (zero_of_epi_comp _ (kernel.condition (f - g)))

/-- An additive functor that reflects isomorphisms is faithful if each morphism that it kills has a
cokernel and the functor preserves this cokernel. -/
theorem faithful_of_hasCokernel_of_map_eq_zero
    (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), F.map f = 0 →
      HasCokernel f ∧ PreservesColimit (parallelPair f 0) F) : F.Faithful where
  map_injective {X Y} f g hfg := by
    have hzero : F.map (f - g) = 0 := by rw [F.map_sub, hfg, sub_self]
    obtain ⟨_, _⟩ := h _ hzero
    have : IsIso (F.map (cokernel.π (f - g))) :=
      CokernelCofork.IsColimit.isIso_π _
        (CokernelCofork.mapIsColimit _ (cokernelIsCokernel (f - g)) F) hzero
    have := isIso_of_reflects_iso (cokernel.π (f - g)) F
    exact sub_eq_zero.mp (zero_of_comp_mono _ (cokernel.condition (f - g)))

end CategoryTheory.Functor
