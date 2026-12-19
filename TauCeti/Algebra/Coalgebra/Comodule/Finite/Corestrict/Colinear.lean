/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.RingTheory.Flat.Basic

/-!
# Colinearity after an injective pushforward

Let `k` be a commutative ring and let `g : B →ₗ[k] B'` be an injective `k`-linear map.
Let `N` be a flat `k`-module.
Let `ρM : M → M ⊗ B` and `ρN : N → N ⊗ B` be `k`-linear maps.
A `k`-linear map `u : M → N` that is colinear after the pushforward along `g` is colinear.

The file uses only the linear data of the maps `ρM` and `ρN`.
It does not use the counit, the coassociativity law or any coalgebra structure.

## Main definitions

None.

## Main results

* `LinearMap.colinear_of_colinear_lTensor`: colinearity after the pushforward along `g`
  implies colinearity.

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra* (1969),
  Proposition 2.19.
-/

public section

open scoped TensorProduct

variable {k : Type*} [CommRing k] {B B' : Type*}
  [AddCommGroup B] [Module k B] [AddCommGroup B'] [Module k B']

/-- Colinearity after the pushforward along an injective map implies colinearity.
Let `g : B → B'` be injective and let `N` be flat over `k`.
Let `ρM : M → M ⊗ B` and `ρN : N → N ⊗ B` be `k`-linear.
If `u : M → N` satisfies `(id ⊗ g) ∘ ρN ∘ u = (u ⊗ id) ∘ (id ⊗ g) ∘ ρM`,
then `ρN ∘ u = (u ⊗ id) ∘ ρM`. -/
theorem LinearMap.colinear_of_colinear_lTensor {M N : Type*} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] [Module.Flat k N]
    (g : B →ₗ[k] B') (hg : Function.Injective g)
    (ρM : M →ₗ[k] M ⊗[k] B) (ρN : N →ₗ[k] N ⊗[k] B) (u : M →ₗ[k] N)
    (h : TensorProduct.map (LinearMap.id : N →ₗ[k] N) g ∘ₗ ρN ∘ₗ u =
      TensorProduct.map u (LinearMap.id : B' →ₗ[k] B') ∘ₗ
        TensorProduct.map (LinearMap.id : M →ₗ[k] M) g ∘ₗ ρM) :
    ρN ∘ₗ u = TensorProduct.map u (LinearMap.id : B →ₗ[k] B) ∘ₗ ρM := by
  have hinj : Function.Injective (TensorProduct.map (LinearMap.id : N →ₗ[k] N) g) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := N) g hg
  apply LinearMap.ext
  intro x
  apply hinj
  have hx := congrArg (fun φ : M →ₗ[k] N ⊗[k] B' => φ x) h
  simpa only [LinearMap.comp_apply, TensorProduct.map_map, LinearMap.id_comp,
    LinearMap.comp_id] using hx

end
