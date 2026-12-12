/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring

/-!
# The real matrix of multiplication by a complex number

Multiplication by a complex number `α` is a real-linear endomorphism of `ℂ`. If `α` is not real,
it acts on no nonzero vector by a real scalar, so its matrix in any `ℝ`-basis of `ℂ` has nonzero
off-diagonal entries (`Complex.toMatrix_mulLeft_apply_ne_zero`).

In any `ℝ`-basis of `ℂ`, the matrix `J` of multiplication by `I` squares to `-1`
(`Complex.toMatrix_mulLeft_I_mul_self`), and the real matrices commuting with `J` are exactly the
matrices of the `ℂ`-linear endomorphisms of `ℂ`, the multiplications by complex numbers
(`Complex.eq_toMatrix_mulLeft_of_commute`).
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

/-- In any `ℝ`-basis of `ℂ`, the matrix of multiplication by `I` squares to `-1`. -/
theorem toMatrix_mulLeft_I_mul_self (b : Module.Basis (Fin 2) ℝ ℂ) :
    LinearMap.toMatrix b b (LinearMap.mulLeft ℝ I) *
        LinearMap.toMatrix b b (LinearMap.mulLeft ℝ I) = -1 := by
  rw [← LinearMap.toMatrix_mul, Module.End.mul_eq_comp, ← LinearMap.mulLeft_mul, I_mul_I]
  ext i j
  simp [LinearMap.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]

/-- A real matrix commuting with the matrix of multiplication by `I` in an `ℝ`-basis `b` of `ℂ` is
the matrix of multiplication by a complex number: the matrix of a `ℂ`-linear endomorphism of
`ℂ`. -/
theorem eq_toMatrix_mulLeft_of_commute (b : Module.Basis (Fin 2) ℝ ℂ)
    {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : Commute A (LinearMap.toMatrix b b (LinearMap.mulLeft ℝ I))) :
    A = LinearMap.toMatrix b b (LinearMap.mulLeft ℝ (Matrix.toLin b b A 1)) := by
  set T := Matrix.toLin b b A
  have hT : T ∘ₗ LinearMap.mulLeft ℝ I = LinearMap.mulLeft ℝ I ∘ₗ T := by
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_toLin]
    exact hA.eq
  have hTI : T I = I * T 1 := by
    simpa using LinearMap.congr_fun hT 1
  -- `T` is determined by `T 1` and `T I`, so it is multiplication by `T 1`
  have hTz : T = LinearMap.mulLeft ℝ (T 1) := by
    refine LinearMap.ext fun z ↦ ?_
    have hz : z = z.re • (1 : ℂ) + z.im • I := by
      simp [real_smul, re_add_im]
    rw [hz]
    simp only [map_add, map_smul, hTI]
    simp only [LinearMap.mulLeft_apply, real_smul]
    ring
  rw [← hTz, LinearMap.toMatrix_toLin]

end Complex
