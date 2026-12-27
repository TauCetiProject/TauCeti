/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# Orthonormal columns of a matrix

A matrix has orthonormal columns exactly when its Gram matrix is the identity.
-/

public section

namespace Matrix

/-- The columns of a matrix are orthonormal exactly when their Gram matrix is the identity. -/
theorem orthonormal_toLp_col_iff {𝕜 : Type*} [RCLike 𝕜] {ι κ : Type*}
    [DecidableEq ι] [Fintype κ] {S : Matrix κ ι 𝕜} :
    Orthonormal 𝕜 (fun j => WithLp.toLp 2 (S.col j)) ↔ Sᴴ * S = 1 := by
  rw [EuclideanSpace.orthonormal_toLp_iff_star_dotProduct]
  constructor
  · intro h
    ext i j
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply,
      Matrix.col_apply, Matrix.one_apply] using h i j
  · intro h i j
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply,
      Matrix.col_apply, Matrix.one_apply] using
      congrFun (congrFun h i) j

end Matrix
