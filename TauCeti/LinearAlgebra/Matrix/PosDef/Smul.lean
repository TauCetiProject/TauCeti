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
Conversely, a positive definite matrix on a nonempty index type determines the sign of a real
scalar whose multiple of it is positive semidefinite.

## Main results

* `Matrix.posSemidef_smul_iff_of_pos`, `Matrix.posDef_smul_iff_of_pos`: a positive scalar
  multiple of a matrix is positive semidefinite, or positive definite, exactly when the matrix is.
* `Matrix.PosDef.posSemidef_smul_iff`: on a nonempty index type, a real multiple `c • P` of a
  positive definite matrix is positive semidefinite exactly when `0 ≤ c`.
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

/-- On a nonempty index type, a real multiple `c • P` of a positive definite matrix `P` is positive
semidefinite exactly when `0 ≤ c`. -/
theorem PosDef.posSemidef_smul_iff [Nonempty ι] {P : Matrix ι ι 𝕜} (hP : P.PosDef) {c : ℝ} :
    (c • P).PosSemidef ↔ 0 ≤ c := by
  refine ⟨fun h ↦ ?_, fun hc ↦ hP.posSemidef.smul hc⟩
  -- A diagonal entry of `c • P` is `c` times the positive diagonal entry of `P`.
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h1 := (RCLike.nonneg_iff.1 (h.diag_nonneg (i := i))).1
  rw [Matrix.smul_apply, RCLike.smul_re] at h1
  exact nonneg_of_mul_nonneg_left h1 (RCLike.pos_iff.1 hP.diag_pos).1

end Matrix
