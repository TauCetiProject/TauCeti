/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Inverting a matrix intertwining two endomorphisms

A two-sided inverse reverses the intertwining relation, including when a ring endomorphism
acts on the entries of the intertwiner on one side.
-/

public section

namespace Matrix

variable {R : Type*} [Semiring R]

/-- A two-sided inverse of a horizontal matrix is horizontal in the opposite direction: if
`σ(H) A = B H`, `G H = 1` and `H G = 1`, then `σ(G) B = A G`. -/
theorem map_mul_eq_mul_of_mul_eq_one {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (σ : R →+* R) {A : Matrix m m R} {B : Matrix n n R} {H : Matrix n m R}
    {G : Matrix m n R} (hGH : G * H = 1) (hHG : H * G = 1) (h : H.map σ * A = B * H) :
    G.map σ * B = A * G := by
  have hσ : G.map σ * H.map σ = 1 := by
    rw [← Matrix.map_mul, hGH, Matrix.map_one _ (map_zero σ) (map_one σ)]
  calc G.map σ * B = G.map σ * (B * H) * G := by simp [Matrix.mul_assoc, hHG]
    _ = A * G := by rw [← h, ← Matrix.mul_assoc, hσ, Matrix.one_mul]

/-- The inverse of an invertible horizontal matrix is horizontal in the opposite direction. -/
theorem map_inv_mul_eq_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : R →+* R)
    {A B : Matrix ι ι R} {G : GL ι R} (h : G.val.map σ * A = B * G.val) :
    (G⁻¹).val.map σ * B = A * (G⁻¹).val :=
  map_mul_eq_mul_of_mul_eq_one σ (Units.inv_mul G) (Units.mul_inv G) h

end Matrix
