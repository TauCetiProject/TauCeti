/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The real matrix of multiplication by a complex number

Multiplication by a complex number `α` is a real-linear endomorphism of `ℂ`. If `α` is not real,
it acts on no nonzero vector by a real scalar, so its matrix in any `ℝ`-basis of `ℂ` has nonzero
off-diagonal entries (`Complex.toMatrix_mulLeft_apply_ne_zero`).
-/

public section

namespace Complex

/-- If `α` is not real, the off-diagonal entries of the matrix of multiplication by `α` in an
`ℝ`-basis `b` of `ℂ` are nonzero: otherwise `α` would act on a basis vector by a real scalar. -/
theorem toMatrix_mulLeft_apply_ne_zero (b : Module.Basis (Fin 2) ℝ ℂ) {α : ℂ} (hα : α.im ≠ 0)
    {i j : Fin 2} (hij : i ≠ j) : LinearMap.toMatrix b b (LinearMap.mulLeft ℝ α) i j ≠ 0 := by
  intro h0
  rw [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply] at h0
  have hsum := b.sum_repr (α * b j)
  rw [Finset.sum_eq_single j (fun l _ hl ↦ ?_) (by simp), Complex.real_smul] at hsum
  · have hα' : α = (b.repr (α * b j) j : ℂ) := mul_right_cancel₀ (b.ne_zero j) hsum.symm
    exact hα (by rw [hα', Complex.ofReal_im])
  · obtain rfl : l = i := by
      revert hij hl
      fin_cases i <;> fin_cases j <;> fin_cases l <;> simp
    rw [h0, zero_smul]

end Complex
