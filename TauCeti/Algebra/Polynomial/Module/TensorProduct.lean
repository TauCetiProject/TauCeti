/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Module.TensorProduct

/-!
# Values of the equivalence between `R[X] ⊗[R] M` and the polynomial module

Mathlib identifies `R[X] ⊗[R] M` with the polynomial module `M[X] = PolynomialModule R M`
(`PolynomialModule.polynomialTensorProductLEquivPolynomialModule`). This file records its value on
pure tensors.

## Main results

* `PolynomialModule.polynomialTensorProductLEquivPolynomialModule_tmul`: the equivalence sends
  `p ⊗ m` to `p` acting on the constant `m`.
-/

public section

open Polynomial TensorProduct

namespace PolynomialModule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The equivalence `R[X] ⊗[R] M ≃ M[X]` sends `p ⊗ m` to `p` acting on the constant `m`. -/
@[simp]
theorem polynomialTensorProductLEquivPolynomialModule_tmul (p : R[X]) (m : M) :
    polynomialTensorProductLEquivPolynomialModule R M (p ⊗ₜ m) = p • single R 0 m :=
  -- The equivalence is by definition the base change of `m ↦ single R 0 m`.
  LinearMap.liftBaseChange_tmul ..

end PolynomialModule
