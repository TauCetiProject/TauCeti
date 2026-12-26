/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The rank of the Gram matrix of a bilinear form

For a bilinear form `B` on a finite-dimensional vector space `V`, the rank of the Gram matrix
`(B(bᵢ, bⱼ))` in a basis `b` is the dimension of the quotient of `V` by the left radical
`ker B = {x | B x = 0}`. In particular it does not depend on the basis.

## Main results

* `LinearMap.BilinForm.finrank_quotient_ker_eq_rank_toMatrix`: `dim (V ⧸ ker B)` is the rank of the
  Gram matrix of `B`.
-/

public section

namespace LinearMap.BilinForm

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]

/-- **The rank of the Gram matrix** of a bilinear form `B` in a basis is the dimension of the
quotient by the left radical `ker B`. -/
theorem finrank_quotient_ker_eq_rank_toMatrix (B : LinearMap.BilinForm K V)
    (b : Module.Basis ι K V) :
    Module.finrank K (V ⧸ LinearMap.ker B) = (LinearMap.BilinForm.toMatrix b B).rank := by
  -- The transpose of the Gram matrix is the matrix of `B : V → V*` in `b` and its dual basis.
  have h : (LinearMap.BilinForm.toMatrix b B).transpose = LinearMap.toMatrix b b.dualBasis B := by
    ext i j
    simp [LinearMap.toMatrix_apply, LinearMap.BilinForm.toMatrix_apply]
  rw [(LinearMap.quotKerEquivRange B).finrank_eq, ← Matrix.rank_transpose, h,
    Matrix.rank_eq_finrank_range_toLin _ b.dualBasis b, Matrix.toLin_toMatrix]

end LinearMap.BilinForm
