/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EuclideanLin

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
  -- Restrict to one column without requiring `ι` itself to be finite.
  let T : Matrix κ (Fin 1) 𝕜 := fun i _ => S i j
  have hT : Tᴴ * T = 1 := by
    ext i l
    fin_cases i
    fin_cases l
    have h := congrFun (congrFun hS j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq]
    change (∑ x : κ, star (S x j) * S x j) = 1
    simpa [T, Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have h := Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self hT
    (Pi.single (0 : Fin 1) 1)
  rw [Matrix.mulVec_single_one] at h
  have hcol : T.col 0 = S.col j := by
    ext i
    rfl
  rw [hcol, PiLp.toLp_single, PiLp.norm_single, norm_one] at h
  exact h

end Matrix
