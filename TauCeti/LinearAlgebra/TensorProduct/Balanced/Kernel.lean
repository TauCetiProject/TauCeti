/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic

/-!
# Kernels of split maps after tensoring on the right

A pseudo-inverse gives a projection onto the kernel. Tensoring that projection
shows that the new kernel is spanned by pure tensors from the original kernel.
This applies to a tuple of adjacent multiplication maps even if it is not surjective.

Adapted from the unpublished SemisimpleKernel by The Tau Ceti contributors.
-/

public section

namespace TauCeti.BalancedTensorProduct

variable (k : Type*) {S M N : Type*} (V : Type*) [CommRing k] [Semiring S]
  [AddCommGroup M] [Module k M] [Module Sᵐᵒᵖ M]
  [AddCommGroup N] [Module k N] [Module Sᵐᵒᵖ N]
  [AddCommGroup V] [Module k V] [Module S V]
  [LinearMap.CompatibleSMul M N k Sᵐᵒᵖ] [LinearMap.CompatibleSMul N M k Sᵐᵒᵖ]

/-- Tensoring a map admitting a pseudo-inverse carries its kernel to the span of the
corresponding pure tensors. No flatness assumption on the second factor is required. -/
theorem ker_rTensor_of_comp_comp_eq_self (f : M →ₗ[Sᵐᵒᵖ] N) (g : N →ₗ[Sᵐᵒᵖ] M)
    (hg : f ∘ₗ g ∘ₗ f = f) :
    (rTensor k V f).ker = Submodule.map₂ (mk k S) (f.restrictScalars k).ker ⊤ := by
  let K := Submodule.map₂ (mk k S (N := V)) (f.restrictScalars k).ker ⊤
  have rem_mem (z : BalancedTensorProduct k S M V) :
      z - rTensor k V g (rTensor k V f z) ∈ K := by
    induction z using induction_on with
    | ht m v =>
      rw [rTensor_tmul, rTensor_tmul, ← sub_tmul, ← mk_apply]
      refine Submodule.apply_mem_map₂ _ (LinearMap.mem_ker.2 ?_) Submodule.mem_top
      rw [LinearMap.restrictScalars_apply, map_sub]
      exact sub_eq_zero.mpr (LinearMap.congr_fun hg m).symm
    | ha x y hx hy =>
      simpa only [map_add, add_sub_add_comm] using K.add_mem hx hy
  refine le_antisymm (fun z hz => ?_) (Submodule.map₂_le.2 ?_)
  · simpa only [LinearMap.mem_ker.1 hz, map_zero, sub_zero] using rem_mem z
  · intro m hm v _
    rw [LinearMap.mem_ker, LinearMap.restrictScalars_apply] at hm
    rw [LinearMap.mem_ker, mk_apply, rTensor_tmul, hm, zero_tmul]

end TauCeti.BalancedTensorProduct
