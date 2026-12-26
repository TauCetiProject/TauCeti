/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# Orthonormal columns of a matrix

Every column of a matrix with orthonormal columns has norm one.
-/

public section

namespace Matrix

/-- Every column of a matrix with orthonormal columns has Euclidean norm one. -/
theorem norm_toLp_col_eq_one_of_conjTranspose_mul_self
    {𝕜 : Type*} [RCLike 𝕜] {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    {S : Matrix κ ι 𝕜} (hS : Sᴴ * S = 1) (j : ι) :
    ‖WithLp.toLp 2 (S.col j)‖ = 1 := by
  classical
  exact (EuclideanSpace.orthonormal_toLp_iff_star_dotProduct (u := S.col) |>.2
    (fun a b => (congrFun (congrFun hS a) b).trans Matrix.one_apply)).1 j

end Matrix
