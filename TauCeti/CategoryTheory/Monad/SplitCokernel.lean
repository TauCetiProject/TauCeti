/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Monad.Monadicity
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Coequalizers of split pairs from split cokernels

Let `F : C ⥤ D` be an additive functor. A pair `f, g` in `C` is `F`-split if its image under `F`
has a split coequalizer. In this case the cokernel of `F (f - g)` is a split epimorphism. So if `C`
has, and `F` preserves, the cokernel of each morphism `u` for which the cokernel of `F u` is a split
epimorphism, then `C` has and `F` preserves the coequalizers of all `F`-split pairs. If `F` also
reflects isomorphisms, it reflects these coequalizers. These are the conditions on split pairs in
Beck's monadicity theorem. The category `C` need not have other cokernels.

## Main results

* `CategoryTheory.Functor.preservesColimit_parallelPair_of_sub`: an additive functor that preserves
  the cokernel of `f - g` preserves the coequalizer of `f` and `g`.
* `CategoryTheory.Monad.hasCoequalizerOfIsSplitPair_of_isSplitEpi`,
  `CategoryTheory.Monad.preservesColimitOfIsSplitPair_of_isSplitEpi` and
  `CategoryTheory.Monad.reflectsColimitOfIsSplitPair_of_isSplitEpi`: under the condition above on
  split cokernels, coequalizers of `F`-split pairs exist, are preserved, and are reflected when `F`
  reflects isomorphisms.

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

/-- An additive functor that preserves the cokernel of `f - g` preserves the coequalizer of `f` and
`g`. -/
theorem Functor.preservesColimit_parallelPair_of_sub {X Y : C} (f g : X ⟶ Y)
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

namespace Monad

variable (h : ∀ ⦃X Y : C⦄ (u : X ⟶ Y) (c : CokernelCofork (F.map u)), IsColimit c →
  IsSplitEpi c.π → HasCokernel u ∧ PreservesColimit (parallelPair u 0) F)

include h

/-- The condition on split cokernels applies to the difference of an `F`-split pair. -/
private theorem hasCokernel_sub_and_preservesColimit {X Y : C} (f g : X ⟶ Y)
    [F.IsSplitPair f g] :
    HasCokernel (f - g) ∧ PreservesColimit (parallelPair (f - g) 0) F := by
  obtain ⟨Z, π, ⟨q⟩⟩ := HasSplitCoequalizer.splittable (f := F.map f) (g := F.map g)
  have w : F.map (f - g) ≫ π = 0 := by
    rw [F.map_sub, Preadditive.sub_comp, q.condition, sub_self]
  refine h (f - g) (CokernelCofork.ofπ π w)
    (CokernelCofork.IsColimit.ofπ π w (fun k _ ↦ q.rightSection ≫ k) (fun k hk ↦ ?_)
      fun k _ m hm ↦ ?_) (IsSplitEpi.mk' ⟨q.rightSection, q.rightSection_π⟩)
  · rw [F.map_sub, Preadditive.sub_comp, sub_eq_zero] at hk
    rw [← Category.assoc, ← q.leftSection_top, Category.assoc, hk, ← Category.assoc,
      q.leftSection_bottom, Category.id_comp]
  · rw [← hm, ← Category.assoc, q.rightSection_π, Category.id_comp]

/-- Let `F` be an additive functor such that each morphism `u` for which the cokernel of `F u` is a
split epimorphism has a cokernel that `F` preserves. Then all `F`-split pairs have coequalizers. -/
theorem hasCoequalizerOfIsSplitPair_of_isSplitEpi : HasCoequalizerOfIsSplitPair F where
  out f g _ := by
    have := (hasCokernel_sub_and_preservesColimit F h f g).1
    exact Preadditive.hasCoequalizer_of_hasCokernel f g

/-- Let `F` be an additive functor such that each morphism `u` for which the cokernel of `F u` is a
split epimorphism has a cokernel that `F` preserves. Then `F` preserves the coequalizers of all
`F`-split pairs. -/
theorem preservesColimitOfIsSplitPair_of_isSplitEpi : PreservesColimitOfIsSplitPair F where
  out f g _ := by
    have := (hasCokernel_sub_and_preservesColimit F h f g).2
    exact F.preservesColimit_parallelPair_of_sub f g

/-- Let `F` be an additive functor that reflects isomorphisms, such that each morphism `u` for which
the cokernel of `F u` is a split epimorphism has a cokernel that `F` preserves. Then `F` reflects
the coequalizers of all `F`-split pairs. -/
theorem reflectsColimitOfIsSplitPair_of_isSplitEpi [F.ReflectsIsomorphisms] :
    ReflectsColimitOfIsSplitPair F where
  out f g _ := by
    have := (hasCoequalizerOfIsSplitPair_of_isSplitEpi F h).out f g
    have := (preservesColimitOfIsSplitPair_of_isSplitEpi F h).out f g
    exact reflectsColimit_of_reflectsIsomorphisms (parallelPair f g) F

end Monad

end CategoryTheory
