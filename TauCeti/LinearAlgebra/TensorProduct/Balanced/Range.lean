/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic
public import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Images of maps tensored on the right

The range of `f ⊗ 1` is the span of pure tensors whose first factor lies in the
range of `f`. Over a semisimple ring every injection splits and
hence remains injective after tensoring. Together these facts let us compute
successive intersections of subspaces in a balanced tensor product.

Adapted from KoszulInducedWords and KoszulInducedStrands by The Tau Ceti contributors.
-/

public section

namespace TauCeti.BalancedTensorProduct

variable (k : Type*) {S M P : Type*} (N : Type*) [CommRing k]

section

variable [Semiring S]
  [AddCommGroup M] [Module k M] [Module Sᵐᵒᵖ M]
  [AddCommGroup P] [Module k P] [Module Sᵐᵒᵖ P]
  [AddCommGroup N] [Module k N] [Module S N] [LinearMap.CompatibleSMul M P k Sᵐᵒᵖ]

/-- The range of `f ⊗ 1` is spanned by pure tensors from the range of `f`. -/
theorem range_rTensor (f : M →ₗ[Sᵐᵒᵖ] P) :
    (rTensor k N f).range = Submodule.map₂ (mk k S) (f.restrictScalars k).range ⊤ := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    induction z using BalancedTensorProduct.induction_on with
    | ht w v =>
      rw [rTensor_tmul, ← mk_apply]
      exact Submodule.apply_mem_map₂ _ ⟨w, rfl⟩ Submodule.mem_top
    | ha x y hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  · refine Submodule.map₂_le.2 ?_
    rintro _ ⟨w, rfl⟩ v _
    refine ⟨tmul k S w v, ?_⟩
    rw [rTensor_tmul, mk_apply, LinearMap.restrictScalars_apply]

end

variable [Ring S]
  [AddCommGroup M] [Module k M] [Module Sᵐᵒᵖ M]
  [AddCommGroup P] [Module k P] [Module Sᵐᵒᵖ P]
  [AddCommGroup N] [Module k N] [Module S N] [LinearMap.CompatibleSMul M P k Sᵐᵒᵖ]

/-- An injection into a semisimple module stays injective after tensoring. -/
theorem rTensor_injective_of_isSemisimpleModule [IsSemisimpleModule Sᵐᵒᵖ P]
    [LinearMap.CompatibleSMul P M k Sᵐᵒᵖ]
    (f : M →ₗ[Sᵐᵒᵖ] P) (hf : Function.Injective f) : Function.Injective (rTensor k N f) := by
  obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property f hf (LinearMap.id (R := Sᵐᵒᵖ))
  apply Function.LeftInverse.injective (g := rTensor k N r)
  intro z
  induction z using BalancedTensorProduct.induction_on with
  | ht w v =>
    rw [rTensor_tmul, rTensor_tmul, ← LinearMap.comp_apply, hr, LinearMap.id_apply]
  | ha x y hx hy => simp only [map_add, hx, hy]

end TauCeti.BalancedTensorProduct
