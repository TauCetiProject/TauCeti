/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.Flat.Basic

/-!
# Faithfulness of the unit of scalar extension on flat modules

An injective ring map stays injective after tensoring with a flat module.
-/

public section

open TensorProduct
open scoped ChangeOfRings

namespace ModuleCat.ExtendScalars

/-- The canonical map into the extension of a flat module along an injection is injective. -/
theorem one_tmul_injective {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (M : ModuleCat R) [Module.Flat R M] :
    Function.Injective fun m : M ↦ (1 : S) ⊗ₜ[R, f] m := by
  let : Algebra R S := f.toAlgebra
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := M)
    (Algebra.linearMap R S) hf
  intro m₁ m₂ h
  exact (TensorProduct.lid R M).symm.injective <| hinj <| by
    simpa only [LinearMap.rTensor_tmul, TensorProduct.lid_symm_apply, Algebra.linearMap_apply,
      map_one] using h

end ModuleCat.ExtendScalars
