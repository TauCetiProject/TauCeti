/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Base change of finite sums of linear maps

Extension of scalars `f ↦ f.baseChange A` along an `R`-algebra `A` is additive: Mathlib packages
it as the `R`-linear map `LinearMap.baseChangeHom`. This file records the consequence for finite
sums, `(∑ i ∈ s, f i).baseChange A = ∑ i ∈ s, (f i).baseChange A`, in the form used to base change
identities between sums of composites of linear maps, such as the relations of hypercubes of chain
complexes.

## Main results

* `LinearMap.baseChange_sum`: base change commutes with finite sums of linear maps.
-/

public section

/-- Base change commutes with finite sums of linear maps. -/
@[simp]
theorem LinearMap.baseChange_sum {R A M N κ : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] (s : Finset κ)
    (f : κ → M →ₗ[R] N) : (∑ i ∈ s, f i).baseChange A = ∑ i ∈ s, (f i).baseChange A :=
  map_sum (LinearMap.baseChangeHom R A M N) f s
