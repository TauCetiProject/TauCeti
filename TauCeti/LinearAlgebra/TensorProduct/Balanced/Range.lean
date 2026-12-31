/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Images of balanced tensor maps

The range of `f ⊗ g` is spanned by pure tensors with factors in the respective
ranges. If the range of an injection `f` is complemented, in particular if the
target is semisimple, then `f ⊗ 1` is injective provided the ground scalars are
compatible in both directions. This allows us to tensor the splitting as well
as the original map.

Adapted from KoszulInducedWords and KoszulInducedStrands by The Tau Ceti contributors.
-/

public section

namespace TauCeti.BalancedTensorProduct

open MulOpposite

variable (k : Type*) {S M P : Type*} (N : Type*) [CommRing k]

section

variable [Semiring S]
  [AddCommGroup M] [Module k M] [Module Sᵐᵒᵖ M]
  [AddCommGroup P] [Module k P] [Module Sᵐᵒᵖ P]
  [AddCommGroup N] [Module k N] [Module S N]

variable {k N} in
/-- The image of a balanced tensor map is spanned by tensors from the two images. -/
theorem range_map {Q : Type*} [AddCommGroup Q] [Module k Q] [Module S Q]
    (f : M →ₗ[k] P) (g : N →ₗ[k] Q)
    (hf : ∀ (s : S) m, f (op s • m) = op s • f m)
    (hg : ∀ (s : S) n, g (s • n) = s • g n) :
    (map f g hf hg).range = Submodule.map₂ (mk k S) f.range g.range := by
  have hcomp : (map f g hf hg).comp (mkQ k S) = (mkQ k S).comp (TensorProduct.map f g) := by
    apply TensorProduct.ext'
    intro m n
    simp only [LinearMap.comp_apply, mkQ_tmul, map_tmul, TensorProduct.map_tmul]
  rw [← LinearMap.range_comp_of_range_eq_top (map f g hf hg)
    (LinearMap.range_eq_top.mpr (mkQ_surjective k S (M := M) (N := N))),
    hcomp, LinearMap.range_comp, TensorProduct.range_map, Submodule.map_map₂, mk_def]

/-- The range of `f ⊗ 1` is spanned by pure tensors from the range of `f`. -/
theorem range_rTensor [LinearMap.CompatibleSMul M P k Sᵐᵒᵖ] (f : M →ₗ[Sᵐᵒᵖ] P) :
    (rTensor k N f).range = Submodule.map₂ (mk k S) (f.restrictScalars k).range ⊤ := by
  rw [rTensor_eq_map]
  simpa only [LinearMap.range_id] using
    range_map (f.restrictScalars k) (LinearMap.id : N →ₗ[k] N)
      (fun s m ↦ f.map_smul (op s) m) (fun _ _ ↦ rfl)

end

variable [Ring S]
  [AddCommGroup M] [Module k M] [Module Sᵐᵒᵖ M]
  [AddCommGroup P] [Module k P] [Module Sᵐᵒᵖ P]
  [AddCommGroup N] [Module k N] [Module S N]
  [LinearMap.CompatibleSMul M P k Sᵐᵒᵖ] [LinearMap.CompatibleSMul P M k Sᵐᵒᵖ]

/-- An injection with complemented image stays injective after tensoring on the right
when the ground scalars are compatible in both directions. -/
theorem rTensor_injective_of_isComplemented (f : M →ₗ[Sᵐᵒᵖ] P)
    (hf : Function.Injective f) (hc : IsComplemented f.range) :
    Function.Injective (rTensor k N f) := by
  obtain ⟨q, hq⟩ := hc
  refine LinearMap.injective_of_comp_eq_id _ (rTensor k N (f.linearProjOfIsCompl q hf hq)) ?_
  apply BalancedTensorProduct.hom_ext
  intro m n
  simp

/-- An injection into a semisimple module stays injective after tensoring on the right
when the ground scalars are compatible in both directions. -/
theorem rTensor_injective_of_isSemisimpleModule [IsSemisimpleModule Sᵐᵒᵖ P]
    (f : M →ₗ[Sᵐᵒᵖ] P) (hf : Function.Injective f) : Function.Injective (rTensor k N f) :=
  rTensor_injective_of_isComplemented k N f hf (exists_isCompl f.range)

end TauCeti.BalancedTensorProduct
