/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Hadamard's inequality for `Zᴴ * Z`

Over `𝕜 = ℝ` or `ℂ`, the real part of `det (Mᴴ * M)` for a square matrix `M` is `‖det M‖ ^ 2`, and
for a rectangular matrix `Z` the real part of `det (Zᴴ * Z)` is at most the product of the squared
column norms of `Z`. The bound is `Matrix.PosSemidef.re_det_le_prod_re_diag` applied to the
positive-semidefinite matrix `Zᴴ * Z`, whose diagonal entries are those squared column norms.

## Main results

* `Matrix.re_det_conjTranspose_mul_self`: `re (det (Mᴴ * M)) = ‖det M‖ ^ 2`.
* `Matrix.re_det_conjTranspose_mul_self_le_prod`: Hadamard's inequality
  `re (det (Zᴴ * Z)) ≤ ∏ j, ∑ i, ‖Z i j‖ ^ 2`.

## References

Adapted from the private lemma `re_det_gram_le_prod_col_norm_sq` in
`src/New/OneLift/ComparisonOperator/LineCoordinates.lean` of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
which descends from <https://github.com/lsernau/grh-lean>. Here it is generalised from `ℂ` to
`[RCLike 𝕜]` and derived from `Matrix.PosSemidef.re_det_le_prod_re_diag`.
-/

public section

open scoped ComplexOrder

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Over `ℝ` or `ℂ`, the real part of `det (Mᴴ * M)` is `‖det M‖ ^ 2`. -/
theorem re_det_conjTranspose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n 𝕜) : RCLike.re (Mᴴ * M).det = ‖M.det‖ ^ 2 := by
  rw [det_mul, det_conjTranspose, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
    RCLike.ofReal_re]

/-- **Hadamard's inequality** for `Zᴴ * Z`: the real part of its determinant is at most the
product over the columns of `Z` of their squared norms. -/
theorem re_det_conjTranspose_mul_self_le_prod {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (Z : Matrix m n 𝕜) :
    RCLike.re (Zᴴ * Z).det ≤ ∏ j, ∑ i, ‖Z i j‖ ^ 2 := by
  refine (posSemidef_conjTranspose_mul_self Z).re_det_le_prod_re_diag.trans_eq ?_
  simp [Matrix.mul_apply, RCLike.conj_mul]

end Matrix
