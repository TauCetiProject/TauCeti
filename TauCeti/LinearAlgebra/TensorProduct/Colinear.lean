/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Linear maps that commute with coactions after an injective change of coefficients

Let `ρM : M → M ⊗ B` and `ρN : N → N ⊗ B` be linear maps, and let `g : B → B'` be a linear map such
that `N ⊗ g` is injective, for instance an injective map if `N` is flat, or a map with a linear
retraction. Then a linear map `u : M → N` commutes with `ρM` and `ρN` exactly when it commutes with
their composites with `g`. For comodules, this says that corestriction along such a morphism of
coalgebras is full; see `TauCeti.ComoduleCat.full_corestrict_of_lTensor_injective`.

## Main results

* `LinearMap.lTensor_comp_comp_eq_rTensor_comp_iff`: the equivalence of the two conditions.
-/

public section

open scoped TensorProduct

/-- Let `g : B → B'` be a linear map such that `N ⊗ g` is injective. A linear map `u : M → N`
commutes with `ρM : M → M ⊗ B` and `ρN : N → N ⊗ B` exactly when it commutes with their composites
with `g`. -/
theorem LinearMap.lTensor_comp_comp_eq_rTensor_comp_iff {k B B' M N : Type*} [CommSemiring k]
    [AddCommMonoid B] [Module k B] [AddCommMonoid B'] [Module k B'] [AddCommMonoid M] [Module k M]
    [AddCommMonoid N] [Module k N] {g : B →ₗ[k] B'} (hg : Function.Injective (g.lTensor N))
    {ρM : M →ₗ[k] M ⊗[k] B} {ρN : N →ₗ[k] N ⊗[k] B} {u : M →ₗ[k] N} :
    (g.lTensor N ∘ₗ ρN) ∘ₗ u = u.rTensor B' ∘ₗ g.lTensor M ∘ₗ ρM ↔
      ρN ∘ₗ u = u.rTensor B ∘ₗ ρM := by
  rw [← LinearMap.comp_assoc ρM, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
    LinearMap.comp_assoc, LinearMap.comp_assoc, LinearMap.cancel_left hg]
