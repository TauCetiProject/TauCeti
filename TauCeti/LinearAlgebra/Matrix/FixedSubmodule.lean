/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FixedSubmodule
public import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Fixed spaces of square matrices

Subtracting the identity expresses the fixed space as a kernel. Its dimension
therefore depends only on the rank of the difference and is unchanged by
extension of scalars.
-/

public section

open Module

namespace Matrix

variable {n : Type*} [Fintype n]

/-- The dimension of the fixed space is the size of the square matrix
minus the rank of its difference from the identity. -/
theorem finrank_fixedSubmodule_mulVecLin [DecidableEq n] {K : Type*}
    [Field K] (M : Matrix n n K) :
    finrank K M.mulVecLin.fixedSubmodule = Fintype.card n - (M - 1).rank := by
  have h : (M - 1).mulVecLin = M.mulVecLin - LinearMap.id := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [mulVecLin_apply, sub_mulVec, one_mulVec, LinearMap.sub_apply, LinearMap.id_apply]
  rw [LinearMap.fixedSubmodule_eq_ker, ← finrank_ker_mulVecLin, h]

/-- The fixed space of a square matrix has the same dimension after a field extension.
The matrix need not be invertible. -/
theorem finrank_fixedSubmodule_mulVecLin_map {K L : Type*} [Field K] [Field L]
    (φ : K →+* L) (A : Matrix n n K) :
    finrank L (A.map φ).mulVecLin.fixedSubmodule = finrank K A.mulVecLin.fixedSubmodule := by
  classical
  have hr := rank_map (A - 1) φ
  rw [← RingHom.mapMatrix_apply, _root_.map_sub, _root_.map_one, RingHom.mapMatrix_apply] at hr
  rw [finrank_fixedSubmodule_mulVecLin, finrank_fixedSubmodule_mulVecLin, hr]

end Matrix
