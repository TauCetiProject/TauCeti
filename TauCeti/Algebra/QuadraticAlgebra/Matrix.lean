/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Matrix actions on quadratic algebra coordinates

A matrix over the base semiring acts separately on the real and imaginary coordinates of
vectors in a quadratic algebra. These formulas reduce an eigenvector equation over a quadratic
extension to two equations over the base semiring.
-/

public section

namespace Matrix

variable {R m n : Type*} [CommSemiring R] [Fintype n] {a b : R}

/-- The real coordinate of a matrix-vector product over a quadratic algebra. -/
@[simp]
theorem re_map_mulVec (M : Matrix m n R) (w : n → QuadraticAlgebra R a b) (i : m) :
    ((M.map (algebraMap R _) *ᵥ w) i).re = (M *ᵥ fun j ↦ (w j).re) i := by
  simp only [mulVec, dotProduct, map_apply]
  rw [← QuadraticAlgebra.reₗ_apply a b, map_sum]
  simp [← Algebra.smul_def]

/-- The imaginary coordinate of a matrix-vector product over a quadratic algebra. -/
@[simp]
theorem im_map_mulVec (M : Matrix m n R) (w : n → QuadraticAlgebra R a b) (i : m) :
    ((M.map (algebraMap R _) *ᵥ w) i).im = (M *ᵥ fun j ↦ (w j).im) i := by
  simp only [mulVec, dotProduct, map_apply]
  rw [← QuadraticAlgebra.imₗ_apply a b, map_sum]
  simp [← Algebra.smul_def]

end Matrix
