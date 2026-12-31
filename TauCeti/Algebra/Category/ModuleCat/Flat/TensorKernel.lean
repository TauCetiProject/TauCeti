/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Category.ModuleCat.Kernels
import TauCeti.LinearAlgebra.TensorProduct.TensorKer

/-!
# Tensoring a kernel with arbitrary coefficients

If the image and cokernel of a map are flat, tensoring preserves its kernel.

Adapted from Richard Eager’s unpublished Lean formalization of Grassmannians.
-/

public section

open CategoryTheory Limits MonoidalCategory

universe u

namespace ModuleCat

variable {R : Type u} [CommRing R] {X Y : ModuleCat.{u} R} (f : X ⟶ Y)
  [Module.Flat R (LinearMap.range f.hom)] [Module.Flat R (Y ⧸ LinearMap.range f.hom)]

/-- Tensoring on the left preserves a kernel if the image and cokernel are flat. -/
theorem preservesLimit_tensorLeft_of_flat_range_of_flat_quotient (M : ModuleCat.{u} R) :
    PreservesLimit (parallelPair f 0) (tensorLeft M) := by
  refine preservesLimit_of_preserves_limit_cone (kernelIsLimit f) ?_
  refine (isLimitMapConeForkEquiv' (tensorLeft M)
    (KernelFork.condition (kernelCone f))).symm ?_
  refine isLimitKernelFork _ _ ?_ ?_
  all_goals simp only [tensorLeft, curriedTensor_obj_map, hom_whiskerLeft, kernelCone,
    KernelFork.ι_ofι, hom_ofHom]
  · exact LinearMap.exact_lTensor_of_flat_quotient_range M
      (LinearMap.exact_subtype_ker_map f.hom)
  · exact (LinearMap.injective_tensorKer_iff R M f.hom).mp
      (LinearMap.bijective_tensorKer_of_flat R M f.hom).injective

end ModuleCat
