/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Inverses of isomorphisms out of a scalar extension

Let `e : S ⊗_R M ≃ M'` and `e' : S ⊗_R P ≃ P'` be `S`-linear isomorphisms, `f : M → P` an `R`-linear
map and `g : M' → P'` an `S`-linear map. If `e` and `e'` carry the scalar extension of `f` to `g`,
as can be checked on pure tensors, then their inverses carry `g` to the scalar extension of `f`.

## Main results

* `LinearEquiv.symm_apply_apply_eq_baseChange`: `e'.symm (g y) = f.baseChange S (e.symm y)`.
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
