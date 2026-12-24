/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace

/-!
# The trace of a product with a rank-one endomorphism

For a linear form `f` on a module `M₁` and a vector `x` of a module `M`, the linear map
`f.smulRight x` from `M₁` to `M` is `y ↦ f y • x`. Its composition with a linear map `g` out of
`M` is the linear map `f.smulRight (g x)`. In particular the product of an endomorphism `A` of a
finite free module with the endomorphism `f.smulRight x` has trace `f (A x)`.

## Main results

* `LinearMap.comp_smulRight`: the composition `g ∘ₗ f.smulRight x` is `f.smulRight (g x)`.
* `LinearMap.trace_mul_smulRight`: the trace of `A * f.smulRight x` is `f (A x)`.
-/

public section

namespace LinearMap

/-- The composition of a linear map `g` with the linear map `y ↦ f y • x` is the linear map
`y ↦ f y • g x`. -/
theorem comp_smulRight {R M₁ M N : Type*} [Semiring R] [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] (g : M →ₗ[R] N)
    (f : M₁ →ₗ[R] R) (x : M) : g ∘ₗ f.smulRight x = f.smulRight (g x) :=
  LinearMap.ext fun y ↦ by rw [comp_apply, smulRight_apply, smulRight_apply, map_smul]

/-- On a finite free module, the trace of the product of an endomorphism `A` with the endomorphism
`y ↦ f y • x` is `f (A x)`. -/
@[simp]
theorem trace_mul_smulRight {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] (A : Module.End R M) (f : M →ₗ[R] R) (x : M) :
    trace R M (A * f.smulRight x) = f (A x) := by
  rw [Module.End.mul_eq_comp, comp_smulRight, trace_smulRight]

end LinearMap
