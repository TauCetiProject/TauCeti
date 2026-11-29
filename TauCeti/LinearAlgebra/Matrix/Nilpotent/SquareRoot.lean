/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The nilpotent Jordan block has no square root

`Matrix.mul_self_ne_nilpotent_jordan_fin_two` rules out a square root of the complex
`2 × 2` nilpotent Jordan block by combining `mul_assoc` and `Matrix.mul_apply`.
`MulHom.apply_ne_nilpotent_jordan_fin_two_of_exists_mul_self` transports this obstruction
along multiplicative maps using `map_mul`.

In particular, a multiplicative calculus cannot send a coordinate with a square root
to this block.
-/

public section

/-- No complex `2 × 2` matrix `A` squares to the nilpotent Jordan block `!![0, 1; 0, 0]`. -/
theorem Matrix.mul_self_ne_nilpotent_jordan_fin_two (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A * A ≠ !![0, 1; 0, 0] := by
  let J : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  intro h
  have hAA : A * A = J := h
  have hcomm : A * J = J * A := by
    rw [← hAA, mul_assoc]
  have hcomm00 : (A * J) 0 0 = (J * A) 0 0 :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hcomm
  have hcomm01 : (A * J) 0 1 = (J * A) 0 1 :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hcomm
  have hsq00 : (A * A) 0 0 = J 0 0 :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hAA
  have hsq01 : (A * A) 0 1 = J 0 1 :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hAA
  simp only [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero]
    at hcomm00 hcomm01 hsq00 hsq01
  have h10 : A 1 0 = 0 := hcomm00.symm
  have h00_sq : A 0 0 * A 0 0 = 0 := by
    simpa only [h10, mul_zero, add_zero] using hsq00
  have h00 : A 0 0 = 0 := (mul_eq_zero.mp h00_sq).elim id id
  have h11 : A 1 1 = 0 := hcomm01.symm.trans h00
  simp only [h00, h11, zero_mul, mul_zero, add_zero, zero_ne_one] at hsq01

/-- If `x` has a square root, a multiplicative map `f` cannot send it to the nilpotent
Jordan block `!![0, 1; 0, 0]`. -/
theorem MulHom.apply_ne_nilpotent_jordan_fin_two_of_exists_mul_self {U : Type*} [Mul U]
    (f : U →ₙ* Matrix (Fin 2) (Fin 2) ℂ) {x : U} (hx : ∃ s : U, s * s = x) :
    f x ≠ !![0, 1; 0, 0] := by
  obtain ⟨s, rfl⟩ := hx
  rw [map_mul]
  exact Matrix.mul_self_ne_nilpotent_jordan_fin_two (f s)
