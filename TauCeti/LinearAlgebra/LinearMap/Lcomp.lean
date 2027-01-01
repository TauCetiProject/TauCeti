/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Precomposition of linear maps

Precomposition reverses composition, also when the Hom spaces carry a second scalar action.
-/

public section

namespace LinearMap

variable {R M N P : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
  [Module R M] [Module R N] [Module R P]

/-- Precomposition by a composite is the composite of the two precompositions in reverse order. -/
theorem lcomp_comp (S D : Type*) [Semiring S] [AddCommMonoid D] [Module R D] [Module S D]
    [SMulCommClass R S D] (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    lcomp S D (g ∘ₗ f) = lcomp S D f ∘ₗ lcomp S D g := by
  ext φ x
  simp only [lcomp_apply, comp_apply]

end LinearMap
