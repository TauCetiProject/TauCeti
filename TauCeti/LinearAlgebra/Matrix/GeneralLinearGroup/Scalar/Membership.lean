/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Entrywise membership for scalar invertible matrices

When a unit belongs to a subset containing zero, every entry of its scalar matrix belongs to that
subset. This proves entrywise integrality for a scalar in a subring.
-/

public section

namespace Matrix.GeneralLinearGroup

/-- A zero-containing subset that contains the scalar also contains every matrix entry. -/
theorem coe_scalar_apply_mem {ι R S : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    [SetLike S R] [ZeroMemClass S R] {s : S} {a : Rˣ} (ha : (a : R) ∈ s) (i j : ι) :
    (scalar ι a : Matrix ι ι R) i j ∈ s := by
  rw [coe_scalar, Matrix.scalar_apply]
  exact Set.mem_matrix.1 ((Matrix.diagonal_mem_matrix_iff (zero_mem s)).2 fun _ ↦ ha) i j

end Matrix.GeneralLinearGroup
