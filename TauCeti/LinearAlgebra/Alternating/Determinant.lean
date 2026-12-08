/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Determinant of a family of linear forms

Alternatizing the product of scalar-valued linear maps evaluates to the determinant of their
matrix of values. The coefficient ring may be an algebra over the ring of multilinearity.
-/

public section

namespace MultilinearMap

/-- The alternatized product of linear forms evaluates to the determinant of the matrix with
the forms as rows and the input vectors as columns. -/
theorem alternatization_compLinearMap_mkPiAlgebra_apply {R A V ι : Type*}
    [CommSemiring R] [CommRing A] [Algebra R A] [AddCommMonoid V] [Module R V]
    [Fintype ι] [DecidableEq ι] (l : ι → V →ₗ[R] A) (v : ι → V) :
    ((MultilinearMap.mkPiAlgebra R ι A).compLinearMap l).alternatization v =
      (Matrix.of fun i j ↦ l i (v j)).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  simp [MultilinearMap.alternatization_apply]

end MultilinearMap
