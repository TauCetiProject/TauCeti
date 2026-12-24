/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Exchanging the factors of an iterated left tensor product

Tensoring a linear map `f : M → N` on the left with `P` and then with `Q` gives a map
`Q ⊗ (P ⊗ M) → Q ⊗ (P ⊗ N)`. The equivalence `TensorProduct.leftComm`, which exchanges the two
outer factors, identifies it with the map obtained by tensoring with `Q` first and then with `P`
(`LinearMap.lTensor_lTensor_eq_leftComm`). So properties invariant under linear equivalences, such
as injectivity, can be checked in either order.
-/

public section

open TensorProduct

namespace LinearMap

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- Tensoring `f` on the left with `P` and then with `Q` agrees with tensoring with `Q` and then
with `P`, up to exchanging the factors `P` and `Q`. -/
theorem lTensor_lTensor_eq_leftComm (f : M →ₗ[R] N) (P Q : Type*) [AddCommMonoid P] [Module R P]
    [AddCommMonoid Q] [Module R Q] :
    (f.lTensor P).lTensor Q = (TensorProduct.leftComm R P Q N).toLinearMap ∘ₗ
      (f.lTensor Q).lTensor P ∘ₗ (TensorProduct.leftComm R Q P M).toLinearMap := by
  ext; simp

end LinearMap
