/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
import TauCeti.LinearAlgebra.LinearMap.Comp

/-!
# The trace of a product with a rank-one endomorphism

For a linear form `f` on a module `M` and a vector `x` of `M`, the endomorphism `f.smulRight x`
of `M` is `y ↦ f y • x`. On a finite free module, the product of an endomorphism `A` with
`f.smulRight x` has trace `f (A x)`.

## Main results

* `LinearMap.trace_mul_smulRight`: the trace of `A * f.smulRight x` is `f (A x)`.
-/

public section

namespace LinearMap

/-- On a finite free module, the trace of the product of an endomorphism `A` with the endomorphism
`y ↦ f y • x` is `f (A x)`. -/
@[simp]
theorem trace_mul_smulRight {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] (A : Module.End R M) (f : M →ₗ[R] R) (x : M) :
    trace R M (A * f.smulRight x) = f (A x) := by
  rw [Module.End.mul_eq_comp, comp_smulRight, trace_smulRight]

end LinearMap
