/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monad.Monadicity
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import TauCeti.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Coequalizers of split pairs from split cokernels

Let `F : C ⥤ D` be an additive functor. A pair `f, g` in `C` is `F`-split if its image under `F`
has a split coequalizer. In this case the cokernel of `F (f - g)` is a split epimorphism. Consider
the morphisms `u` in `C` for which the cokernel of `F u` is a split epimorphism. If these `u` have
cokernels, then all `F`-split pairs have coequalizers. If `F` preserves the cokernels of these `u`,
then `F` preserves the coequalizers of all `F`-split pairs. If both hold and `F` reflects
isomorphisms, then `F` reflects these coequalizers. These are the conditions on split pairs in
Beck's monadicity theorem. The category `C` need not have other cokernels.

## Main results

* `CategoryTheory.Monad.hasCoequalizerOfIsSplitPair_of_hasCokernel`: coequalizers of `F`-split
  pairs exist if the cokernels above exist.
* `CategoryTheory.Monad.preservesColimitOfIsSplitPair_of_preservesCokernel`: `F` preserves the
  coequalizers of `F`-split pairs if it preserves the cokernels above.
* `CategoryTheory.Monad.reflectsColimitOfIsSplitPair_of_preservesCokernel`: `F` reflects the
  coequalizers of `F`-split pairs if the cokernels above exist and are preserved and `F` reflects
  isomorphisms.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VI.7.
-/

public section

namespace CategoryTheory

open Limits

universe v

variable {C D : Type*} [Category.{v} C] [Category.{v} D] [Preadditive C] [Preadditive D] (F : C ⥤ D)
  [F.Additive]

namespace Monad

/-- The image of the difference of an `F`-split pair has a cokernel that is a split epimorphism. -/
private theorem exists_isColimit_and_isSplitEpi {X Y : C} (f g : X ⟶ Y) [F.IsSplitPair f g] :
    ∃ c : CokernelCofork (F.map (f - g)), Nonempty (IsColimit c) ∧ IsSplitEpi c.π := by
  obtain ⟨Z, π, ⟨q⟩⟩ := HasSplitCoequalizer.splittable (f := F.map f) (g := F.map g)
  rw [F.map_sub]
  exact ⟨_, ⟨Preadditive.isColimitCokernelCoforkOfCofork q.isCoequalizer⟩,
    IsSplitEpi.mk' ⟨q.rightSection, q.rightSection_π⟩⟩

/-- Let `F` be an additive functor such that each morphism `u` for which the cokernel of `F u` is a
split epimorphism has a cokernel. Then all `F`-split pairs have coequalizers. -/
theorem hasCoequalizerOfIsSplitPair_of_hasCokernel
    (h : ∀ ⦃X Y : C⦄ (u : X ⟶ Y) (c : CokernelCofork (F.map u)), IsColimit c →
      IsSplitEpi c.π → HasCokernel u) :
    HasCoequalizerOfIsSplitPair F where
  out f g _ := by
    obtain ⟨c, ⟨hc⟩, hπ⟩ := exists_isColimit_and_isSplitEpi F f g
    have := h (f - g) c hc hπ
    exact Preadditive.hasCoequalizer_of_hasCokernel f g

/-- Let `F` be an additive functor that preserves the cokernel of each morphism `u` for which the
cokernel of `F u` is a split epimorphism. Then `F` preserves the coequalizers of all `F`-split
pairs. The cokernels and coequalizers in `C` need not exist. -/
theorem preservesColimitOfIsSplitPair_of_preservesCokernel
    (h : ∀ ⦃X Y : C⦄ (u : X ⟶ Y) (c : CokernelCofork (F.map u)), IsColimit c →
      IsSplitEpi c.π → PreservesColimit (parallelPair u 0) F) :
    PreservesColimitOfIsSplitPair F where
  out f g _ := by
    obtain ⟨c, ⟨hc⟩, hπ⟩ := exists_isColimit_and_isSplitEpi F f g
    have := h (f - g) c hc hπ
    exact F.preservesColimit_parallelPair_of_sub f g

/-- Let `F` be an additive functor that reflects isomorphisms, such that each morphism `u` for which
the cokernel of `F u` is a split epimorphism has a cokernel that `F` preserves. Then `F` reflects
the coequalizers of all `F`-split pairs. -/
theorem reflectsColimitOfIsSplitPair_of_preservesCokernel [F.ReflectsIsomorphisms]
    (h : ∀ ⦃X Y : C⦄ (u : X ⟶ Y) (c : CokernelCofork (F.map u)), IsColimit c →
      IsSplitEpi c.π → HasCokernel u ∧ PreservesColimit (parallelPair u 0) F) :
    ReflectsColimitOfIsSplitPair F where
  out f g _ := by
    have := (hasCoequalizerOfIsSplitPair_of_hasCokernel F fun _ _ u c hc hπ ↦
      (h u c hc hπ).1).out f g
    have := (preservesColimitOfIsSplitPair_of_preservesCokernel F fun _ _ u c hc hπ ↦
      (h u c hc hπ).2).out f g
    exact reflectsColimit_of_reflectsIsomorphisms (parallelPair f g) F

end Monad

end CategoryTheory
