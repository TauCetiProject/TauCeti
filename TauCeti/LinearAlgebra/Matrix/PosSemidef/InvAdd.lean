/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef

/-!
# The determinant of `(A⁻¹)* + A`

For `A ∈ GL_p(ℂ)`, `conj (det ((A⁻¹)* + A)) · det A = det (1 + A* A)` is a nonnegative real
number.

## Main results

* `Matrix.conj_det_conjTranspose_inv_add_mul_det_nonneg`:
  `0 ≤ conj (det ((A⁻¹)* + A)) · det A`.

## References

Part of `New.Space.Splitting.realMultiplier_mul_det_div_norm_nonneg` in
`src/Lib/Weil/MixedModel/ThetaInvariance.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open ComplexOrder
open scoped ComplexConjugate

namespace Matrix

variable {p : Type*} [Fintype p] [DecidableEq p]

/-- For `A ∈ GL_p(ℂ)`, `conj (det ((A⁻¹)* + A)) · det A` is a nonnegative real number. -/
theorem conj_det_conjTranspose_inv_add_mul_det_nonneg (A : GL p ℂ) :
    0 ≤ conj ((↑A⁻¹ : Matrix p p ℂ)ᴴ + A).det * (A : Matrix p p ℂ).det := by
  -- `conj det((A⁻¹)* + A) · det A = det(1 + A* A)`.
  have hdet : conj ((↑A⁻¹ : Matrix p p ℂ)ᴴ + A).det * (A : Matrix p p ℂ).det =
      (1 + (A : Matrix p p ℂ)ᴴ * A).det := by
    rw [← Complex.star_def, ← det_conjTranspose, ← det_mul, conjTranspose_add,
      conjTranspose_conjTranspose, Matrix.add_mul, Units.inv_mul]
  rw [hdet]
  exact (PosSemidef.one.add (posSemidef_conjTranspose_mul_self _)).det_nonneg

end Matrix
