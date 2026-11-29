/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.WeakLimits.WeakKernels
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Weak kernels via projective covers

A full subcategory `D` of a category `C` with weak kernels has weak kernels whenever every object
of `D` is projective in `C` and every object of `C` receives an epimorphism from an object of `D`
(`CategoryTheory.Functor.hasWeakKernels_of_projective_of_exists_epi`). Covering the weak kernel in
`C` by an object of `D` produces a weak kernel in `D`, since morphisms from objects of `D` lift
along the epimorphic cover by projectivity.
-/

public section

namespace CategoryTheory.Functor

open CategoryTheory.Limits

/-- If `F : D ⥤ C` is a fully faithful, zero-morphism-preserving functor into a category `C` with
weak kernels, every object in the image of `F` is projective in `C`, and every object of `C`
receives an epimorphism from `F.obj X` for some `X : D`, then `D` has weak kernels. -/
theorem hasWeakKernels_of_projective_of_exists_epi
    {D : Type*} [Category* D] {C : Type*} [Category* C]
    [HasZeroMorphisms D] [HasZeroMorphisms C]
    (F : D ⥤ C) [F.Full] [F.Faithful] [F.PreservesZeroMorphisms] [HasWeakKernels C]
    (hproj : ∀ X : D, Projective (F.obj X))
    (hepi : ∀ Y : C, ∃ (X : D) (q : F.obj X ⟶ Y), Epi q) :
    HasWeakKernels D where
  hasWeakLimit {P Q} f := by
    let k : weakKernel (F.map f) ⟶ F.obj P := weakKernel.ι (F.map f)
    obtain ⟨W, q, hq⟩ := hepi (weakKernel (F.map f))
    let w : W ⟶ P := F.preimage (q ≫ k)
    have hwf : w ≫ f = 0 := F.map_injective <| by
      rw [F.map_comp, F.map_preimage, Category.assoc, weakKernel.condition, comp_zero, F.map_zero]
    refine HasWeakLimit.mk ⟨KernelFork.ofι w hwf, Fork.IsWeakLimit.mk' _ fun s ↦ ?_⟩
    have hs : F.map s.ι ≫ F.map f = 0 := by
      rw [← F.map_comp, KernelFork.condition, F.map_zero]
    let u : F.obj s.pt ⟶ weakKernel (F.map f) := weakKernel.lift (F.map f) (F.map s.ι) hs
    have : Projective (F.obj s.pt) := hproj s.pt
    let v : F.obj s.pt ⟶ F.obj W := Projective.factorThru u q
    refine ⟨F.preimage v, F.map_injective ?_⟩
    rw [F.map_comp, F.map_preimage, KernelFork.ι_ofι, F.map_preimage, ← Category.assoc,
      Projective.factorThru_comp]
    exact weakKernel.lift_ι (F.map f) (F.map s.ι) hs

end CategoryTheory.Functor
