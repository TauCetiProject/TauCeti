/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Defs

/-!
# Pure tensors with a scalar in one factor

In `R ⊗[R] M` and `M ⊗[R] R` a pure tensor can be written with `1` in the factor `R`.
-/

public section

open scoped TensorProduct

namespace TensorProduct

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- In `R ⊗[R] M`, the scalars in both factors of a pure tensor move to the right factor. -/
theorem tmul_smul_eq_one_tmul (r s : R) (m : M) :
    r ⊗ₜ[R] (s • m) = (1 : R) ⊗ₜ[R] ((r * s) • m) := by
  rw [mul_smul, ← smul_tmul r (1 : R), smul_eq_mul, mul_one]

/-- In `M ⊗[R] R`, the scalars in both factors of a pure tensor move to the left factor. -/
theorem smul_tmul_eq_tmul_one (r s : R) (m : M) :
    (s • m) ⊗ₜ[R] r = ((r * s) • m) ⊗ₜ[R] (1 : R) := by
  rw [mul_smul, smul_tmul r (s • m) (1 : R), smul_eq_mul, mul_one]

end TensorProduct
