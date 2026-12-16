/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Positive scalar multiples of positive (semi)definite matrices

Mathlib's `Matrix.PosSemidef.smul` and `Matrix.PosDef.smul` show that a nonnegative, respectively
positive, scalar multiple of a positive semidefinite, respectively positive definite, matrix keeps
that property. Over `ℝ` or `ℂ` a positive scalar can be cancelled again, so both become iffs.

## Main results

* `Matrix.posSemidef_smul_iff_of_pos`, `Matrix.posDef_smul_iff_of_pos`: a positive scalar
  multiple of a matrix is positive semidefinite, or positive definite, exactly when the matrix is.
-/

public section

open scoped ComplexOrder

namespace Matrix

variable {𝕜 ι : Type*} [RCLike 𝕜] {A : Matrix ι ι 𝕜} {r : 𝕜}

/-- Multiplying a matrix by a positive scalar `r` does not change whether it is positive
semidefinite. -/
theorem posSemidef_smul_iff_of_pos (hr : 0 < r) : (r • A).PosSemidef ↔ A.PosSemidef := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul hr.le⟩
  simpa [smul_smul, inv_mul_cancel₀ hr.ne'] using h.smul (RCLike.inv_pos.mpr hr).le

/-- Multiplying a matrix by a positive scalar `r` does not change whether it is positive
definite. -/
theorem posDef_smul_iff_of_pos (hr : 0 < r) : (r • A).PosDef ↔ A.PosDef := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul hr⟩
  simpa [smul_smul, inv_mul_cancel₀ hr.ne'] using h.smul (RCLike.inv_pos.mpr hr)

end Matrix
