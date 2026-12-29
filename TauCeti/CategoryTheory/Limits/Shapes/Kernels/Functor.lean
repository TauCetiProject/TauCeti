/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The kernel functor of a natural transformation

The kernels of the components of a natural transformation `α : F ⟶ G` between functors `C ⥤ D` form
a functor `X ↦ ker (α_X)`, and their inclusions are natural.

## Main definitions

* `CategoryTheory.NatTrans.kernelFunctor α`: the functor `X ↦ ker (α_X)`. It is additive if `F` is.
* `CategoryTheory.NatTrans.kernelFunctorι α`: its inclusion into `F`.
* `CategoryTheory.NatTrans.isLimitKernelFunctor α X`: the inclusion at `X` is a kernel of `α_X`.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.NatTrans

variable {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}

section

variable [HasZeroMorphisms D] [HasKernels D] (α : F ⟶ G)

/-- The functor `X ↦ ker (α_X : F X ⟶ G X)` for a natural transformation `α : F ⟶ G`. -/
@[expose, simps, implicit_reducible]
noncomputable def kernelFunctor : C ⥤ D where
  obj X := kernel (α.app X)
  map f := kernel.map (α.app _) (α.app _) (F.map f) (G.map f) (α.naturality f).symm

/-- The kernel inclusions `ker (α_X) ⟶ F X`, as a natural transformation. -/
noncomputable def kernelFunctorι : α.kernelFunctor ⟶ F where
  app X := kernel.ι (α.app X)
  naturality _ _ _ := kernel.lift_ι _ _ _

@[simp]
theorem kernelFunctorι_app (X : C) : α.kernelFunctorι.app X = kernel.ι (α.app X) :=
  (rfl)

@[reassoc]
theorem kernelFunctorι_app_comp_app (X : C) : α.kernelFunctorι.app X ≫ α.app X = 0 := by
  rw [kernelFunctorι_app, kernel.condition]

@[reassoc (attr := simp)]
theorem kernelFunctorι_comp : α.kernelFunctorι ≫ α = 0 :=
  NatTrans.ext (funext α.kernelFunctorι_app_comp_app)

instance mono_kernelFunctorι_app (X : C) : Mono (α.kernelFunctorι.app X) := by
  rw [kernelFunctorι_app]
  exact equalizer.ι_mono

/-- The inclusion `ker (α_X) ⟶ F X` is a kernel of `α_X`. -/
noncomputable def isLimitKernelFunctor (X : C) :
    IsLimit (KernelFork.ofι (α.kernelFunctorι.app X) (α.kernelFunctorι_app_comp_app X)) :=
  IsLimit.ofIsoLimit (kernelIsKernel (α.app X))
    (Fork.ext (Iso.refl _) ((Category.id_comp _).trans (α.kernelFunctorι_app X)))

end

/-- Taking the kernels of a natural transformation out of an additive functor is additive. -/
instance additive_kernelFunctor [Preadditive C] [Preadditive D] [HasKernels D] [F.Additive]
    (α : F ⟶ G) : α.kernelFunctor.Additive where
  map_add {X Y} f g := by
    rw [← cancel_mono (kernel.ι (α.app Y))]
    simp only [← α.kernelFunctorι_app, Preadditive.add_comp, α.kernelFunctorι.naturality,
      Functor.map_add, Preadditive.comp_add]

end CategoryTheory.NatTrans
