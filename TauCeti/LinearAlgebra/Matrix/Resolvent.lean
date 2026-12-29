/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Matrix resolvents

`Matrix.resolvent_eq_nonsing_inv` expresses the algebra resolvent of a square matrix `A`
as the matrix inverse `(z • 1 - A)⁻¹`, even when the shifted matrix is singular.
-/

public section

namespace Matrix

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The matrix resolvent is the nonsingular inverse of the shifted matrix. -/
theorem resolvent_eq_nonsing_inv {R S : Type*} [CommSemiring R] [CommRing S] [Algebra R S]
    (A : Matrix m m S) (z : R) : resolvent A z = (z • 1 - A)⁻¹ := by
  rw [resolvent, Algebra.algebraMap_eq_smul_one, nonsing_inv_eq_ringInverse]

end Matrix
