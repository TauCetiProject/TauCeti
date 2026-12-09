/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Kernels under functors to modules

For a functor `F : C ⥤ ModuleCat R` preserving the kernel of a morphism `f`, the fibre of
`kernel f` maps onto the kernel of the linear map `F.map f`: every element killed by `F.map f`
is the image of an element of `F.obj (kernel f)` under `F.map (kernel.ι f)`. Similarly, when a map
`g` induces an isomorphism onto the kernel of `f`, every element killed by `f` comes from `g`.

## Main results

* `CategoryTheory.Functor.exists_map_kernel_ι_eq`: an element killed by `F.map f` comes from the
  fibre of `kernel f`.
* `CategoryTheory.Functor.map_map_apply_eq_zero`: on values, `F.map g` kills the image of
  `F.map f` when `f ≫ g = 0`.
* `ModuleCat.exists_apply_eq_of_isIso_kernelLift`: when the map `T ⟶ kernel f` induced by `g` is
  an isomorphism, every element killed by `f` is in the image of `g`.
-/

public section

namespace CategoryTheory.Functor

open Limits

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {R : Type*} [Ring R]

/-- For a functor to modules preserving the kernel of `f`, an element killed by `F.map f` comes
from the fibre of the kernel of `f`. -/
theorem exists_map_kernel_ι_eq (F : C ⥤ ModuleCat R) [F.PreservesZeroMorphisms] {P Y : C}
    (f : P ⟶ Y) [HasKernel f] [PreservesLimit (parallelPair f 0) F] (x : F.obj P)
    (hx : (F.map f).hom x = 0) : ∃ y, (F.map (kernel.ι f)).hom y = x :=
  ⟨(PreservesKernel.iso F f).inv.hom ((ModuleCat.kernelIsoKer (F.map f)).inv.hom ⟨x, hx⟩), by
    rw [← ModuleCat.comp_apply, PreservesKernel.iso_inv_ι,
      ModuleCat.kernelIsoKer_inv_kernel_ι_apply]⟩

/-- For a functor to modules preserving zero morphisms, `F.map g` kills the image of `F.map f`
when `f ≫ g = 0`. -/
theorem map_map_apply_eq_zero (F : C ⥤ ModuleCat R) [F.PreservesZeroMorphisms] {A B Y : C}
    {f : A ⟶ B} {g : B ⟶ Y} (h : f ≫ g = 0) (u : F.obj A) :
    (F.map g).hom ((F.map f).hom u) = 0 := by
  rw [← ModuleCat.comp_apply, ← F.map_comp, h]
  simp

end CategoryTheory.Functor

namespace ModuleCat

open CategoryTheory Limits

variable {R : Type*} [Ring R]

/-- If the map `T ⟶ kernel f` induced by `g : T ⟶ A` with `g ≫ f = 0` is an isomorphism, every
element killed by `f` is in the image of `g`. -/
theorem exists_apply_eq_of_isIso_kernelLift {A B T : ModuleCat R} (f : A ⟶ B) (g : T ⟶ A)
    [HasKernel f] (w : g ≫ f = 0) [IsIso (kernel.lift f g w)] (x : A) (hx : f x = 0) :
    ∃ s : T, g s = x := by
  refine ⟨inv (kernel.lift f g w) ((kernelIsoKer f).inv ⟨x, hx⟩), ?_⟩
  have h (y : T) : g y = kernel.ι f (kernel.lift f g w y) := by
    rw [← ConcreteCategory.comp_apply, kernel.lift_ι]
  rw [h, ← ConcreteCategory.comp_apply _ (kernel.lift f g w), IsIso.inv_hom_id,
    ConcreteCategory.id_apply]
  exact congrArg Subtype.val ((kernelIsoKer f).inv_hom_id_apply ⟨x, hx⟩)

end ModuleCat
