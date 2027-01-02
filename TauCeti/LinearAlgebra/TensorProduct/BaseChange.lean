/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Maps out of a scalar extension

Let `e : S ⊗_R M ≃ M'` and `e' : S ⊗_R P ≃ P'` be `S`-linear isomorphisms, `f : M → P` an `R`-linear
map and `g : M' → P'` an `S`-linear map. If `e` and `e'` carry the scalar extension of `f` to `g`,
as can be checked on pure tensors, then their inverses carry `g` to the scalar extension of `f`.

Let `ε : S → R` be a homomorphism of `R`-algebras. A map out of `S ⊗_R M` which is semilinear over
`ε` depends only on the reduction along `ε` of its argument, an element of `M`.

## Main results

* `LinearEquiv.symm_apply_apply_eq_baseChange`: `e'.symm (g y) = f.baseChange S (e.symm y)`.
* `LinearMap.apply_eq_apply_one_tmul_lid_rTensor`: `f u = f (1 ⊗ ū)` for a semilinear map `f` over
  `ε`, where `ū` is the reduction of `u` along `ε`.
-/

public section

open TensorProduct

namespace LinearEquiv

variable {R S M P M' P' : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [AddCommMonoid P] [Module R P]
  [AddCommMonoid M'] [Module S M'] [AddCommMonoid P'] [Module S P']

/-- If the isomorphisms `e : S ⊗_R M ≃ M'` and `e' : S ⊗_R P ≃ P'` carry `s ⊗ x ↦ s ⊗ f x` to
`g : M' → P'`, then their inverses carry `g` to the scalar extension of `f`. -/
theorem symm_apply_apply_eq_baseChange (e : S ⊗[R] M ≃ₗ[S] M') (e' : S ⊗[R] P ≃ₗ[S] P')
    (f : M →ₗ[R] P) (g : M' →ₗ[S] P') (h : ∀ s x, e' (s ⊗ₜ f x) = g (e (s ⊗ₜ x))) (y : M') :
    e'.symm (g y) = f.baseChange S (e.symm y) := by
  obtain ⟨z, rfl⟩ := e.surjective y
  rw [symm_apply_eq, symm_apply_apply]
  induction z using TensorProduct.inductionOn with
  | tmul s x => rw [LinearMap.baseChange_tmul, h]
  | add z z' hz hz' => simp only [map_add, hz, hz']

end LinearEquiv

/-- A map `f` out of a scalar extension `S ⊗ M`, semilinear over a homomorphism of algebras
`ε : S → R`, depends only on the reduction of its argument along `ε`. -/
theorem LinearMap.apply_eq_apply_one_tmul_lid_rTensor {R S M N : Type*} [CommSemiring R]
    [Semiring S] [Algebra R S] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    {ε : S →ₐ[R] R} (f : S ⊗[R] M →ₛₗ[(ε : S →+* R)] N) (u : S ⊗[R] M) :
    f u = f (1 ⊗ₜ TensorProduct.lid R M (ε.toLinearMap.rTensor M u)) := by
  induction u with
  | add u v hu hv => simp only [map_add, tmul_add, hu, hv]
  | tmul s m =>
    have h (t : S) : f (t ⊗ₜ m) = ε t • f (1 ⊗ₜ m) := by
      simpa [smul_tmul'] using f.map_smulₛₗ t (1 ⊗ₜ m)
    have h' : (1 : S) ⊗ₜ[R] (ε s • m) = algebraMap R S (ε s) ⊗ₜ[R] m := by
      rw [← smul_tmul, Algebra.algebraMap_eq_smul_one]
    simp [h', h s, h (algebraMap R S (ε s))]
