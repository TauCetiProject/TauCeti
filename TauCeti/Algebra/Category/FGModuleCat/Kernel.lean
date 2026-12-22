/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Kernels of maps of finitely generated modules

Over a left noetherian ring the forgetful functor to all modules preserves
kernels. The resulting comparison with the linear kernel intertwines the maps
on kernels induced by a commutative square.
-/

public section

open CategoryTheory Limits

universe u v

namespace FGModuleCat

variable {R : Type u} [Ring R] [IsNoetherianRing R]
  {X Y X' Y' : FGModuleCat.{v} R}

/-- Identify the categorical kernel with the kernel of the underlying linear map. -/
noncomputable def kernelLinearEquiv (f : X ⟶ Y) :
    ↑(kernel f) ≃ₗ[R] LinearMap.ker f.hom.hom :=
  (PreservesKernel.iso (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)) f ≪≫
    ModuleCat.kernelIsoKer f.hom).toLinearEquiv

/-- Under the comparison, the kernel arrow is the submodule inclusion. -/
@[simp]
theorem coe_kernelLinearEquiv_apply (f : X ⟶ Y) (x : ↑(kernel f)) :
    (kernelLinearEquiv f x).val = (kernel.ι f).hom.hom x := by
  have he := ModuleCat.kernelIsoKer_hom_ker_subtype f.hom
  let U := forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)
  -- Precompose the kernel inclusion formula with the comparison for the forgetful functor.
  have hc := congrArg ((PreservesKernel.iso U f).hom ≫ ·) he
  rw [← Category.assoc, PreservesKernel.iso_hom] at hc
  -- Evaluating the composite iso as a linear equivalence applies its two homs in order.
  -- The final subtype map is definitionally the coercion out of the linear kernel.
  exact congrArg (fun g ↦ g.hom x) (hc.trans (kernelComparison_comp_ι f U))

/-- Applying the kernel inclusion after the inverse comparison forgets the proof
of membership in the linear kernel. -/
@[simp]
theorem kernel_ι_kernelLinearEquiv_symm_apply (f : X ⟶ Y) (x : LinearMap.ker f.hom.hom) :
    (kernel.ι f).hom.hom ((kernelLinearEquiv f).symm x) = x.val := by
  rw [← coe_kernelLinearEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Comparison with the linear kernel is natural in a commutative square. -/
theorem kernelLinearEquiv_map (f : X ⟶ Y) (g : X' ⟶ Y') (a : X ⟶ X') (b : Y ⟶ Y')
    (w : f ≫ b = a ≫ g) (x : ↑(kernel f)) :
    (kernelLinearEquiv g ((kernel.map f g a b w).hom.hom x)).val =
      a.hom.hom (kernelLinearEquiv f x).val := by
  rw [coe_kernelLinearEquiv_apply, coe_kernelLinearEquiv_apply]
  have he : kernel.map f g a b w ≫ kernel.ι g = kernel.ι f ≫ a := by
    simp [kernel.map]
  exact congrArg (fun k ↦ k.hom.hom x) he

end FGModuleCat
