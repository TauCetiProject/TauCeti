/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Hom
public import Mathlib.LinearAlgebra.Pi

/-!
# Products of semilinear maps

A family of semilinear maps with a common scalar homomorphism acts coordinatewise
on dependent products. In particular this constructs the Frobenius of a product of
isocrystals.
-/

public section

namespace LinearMap

variable {R S ι : Type*} [Semiring R] [Semiring S] {σ : R →+* S}
  {M N : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  [∀ i, AddCommMonoid (N i)] [∀ i, Module S (N i)] (f : ∀ i, M i →ₛₗ[σ] N i)

/-- The semilinear analogue of `LinearMap.piMap` for a family with a common scalar map. -/
@[expose]
def piMapSemilinear : (∀ i, M i) →ₛₗ[σ] (∀ i, N i) where
  __ := AddMonoidHom.piMap fun i ↦ (f i).toAddMonoidHom
  map_smul' a x := funext fun i ↦ map_smulₛₗ (f i) a (x i)

@[simp]
theorem piMapSemilinear_apply (x : ∀ i, M i) (i : ι) :
    piMapSemilinear f x i = f i (x i) := (rfl)

end LinearMap
