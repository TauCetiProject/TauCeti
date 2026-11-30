/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Complex Gram determinants
-/

public section

namespace Matrix

/-- The Gram determinant of a square complex matrix is the squared modulus of its determinant. -/
theorem det_conjTranspose_mul_self {n : Type*} [Fintype n] [DecidableEq n] (D : Matrix n n ℂ) :
    (Dᴴ * D).det = (Complex.normSq D.det : ℂ) := by
  rw [det_mul, det_conjTranspose, Complex.star_def, mul_comm, Complex.mul_conj]

end Matrix
