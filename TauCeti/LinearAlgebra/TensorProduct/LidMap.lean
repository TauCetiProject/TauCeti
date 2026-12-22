/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Contracting one factor of a tensor product after a map of both factors

A functional `φ` on `M'` contracts the first factor of `M' ⊗ N'`. After a map `f ⊗ g` from
`M ⊗ N`, this contraction is the one by the functional `φ ∘ f` on `M`, followed by `g`.

## Main results

* `TensorProduct.lid_rTensor_map`: `(φ ⊗ 1) ((f ⊗ g) t) = g ((φ ∘ f ⊗ 1) t)`.
-/

public section

namespace TensorProduct

/-- Contracting the first factor by `φ` after applying `f ⊗ g` is contracting it by `φ ∘ f` and
then applying `g`. -/
theorem lid_rTensor_map {R M N M' N' : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']
    (φ : M' →ₗ[R] R) (f : M →ₗ[R] M') (g : N →ₗ[R] N') (t : M ⊗[R] N) :
    TensorProduct.lid R N' (φ.rTensor N' (TensorProduct.map f g t)) =
      g (TensorProduct.lid R N ((φ ∘ₗ f).rTensor N t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul m n => simp
  | add a b ha hb => simp only [map_add, ha, hb]

end TensorProduct
