/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Matrix intertwining relations

A rectangular matrix intertwining two square matrices also intertwines their powers.
`map_mul_eq_mul_of_mul_eq_one` shows that taking a two-sided inverse reverses the direction
of a twisted intertwining relation. `mul_eq_mul_iff_of_inv_mul_mul_eq` shows that a rectangular
matrix `P` intertwines `B` with `B'` exactly when `E'⁻¹ P E` intertwines their conjugates
`E⁻¹ B E` and `E'⁻¹ B' E'`, for any invertible `E` and `E'`.
-/

public section

namespace Matrix

/-- A rectangular intertwiner between two matrices intertwines their natural powers. -/
theorem pow_mul_eq_mul_pow_of_mul_eq_mul {m n R : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Semiring R]
    {A : Matrix m m R} {B : Matrix n n R} {X : Matrix m n R} (h : A * X = X * B) (k : ℕ) :
    A ^ k * X = X * B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]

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

/-- **Intertwiners in conjugated coordinates.** Let `E⁻¹ B E = D` and `E'⁻¹ B' E' = D'` for
invertible matrices `E` and `E'`. A matrix `P`, which may be rectangular, satisfies `P B = B' P`
exactly when `E'⁻¹ P E` satisfies `(E'⁻¹ P E) D = D' (E'⁻¹ P E)`. -/
theorem mul_eq_mul_iff_of_inv_mul_mul_eq {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {B : Matrix m m R} {B' : Matrix n n R} {E : GL m R} {E' : GL n R}
    {D : Matrix m m R} {D' : Matrix n n R} (hE : (↑E⁻¹ : Matrix m m R) * B * E = D)
    (hE' : (↑E'⁻¹ : Matrix n n R) * B' * E' = D') (P : Matrix n m R) :
    P * B = B' * P ↔
      (↑E'⁻¹ : Matrix n n R) * P * (E : Matrix m m R) * D =
        D' * ((↑E'⁻¹ : Matrix n n R) * P * (E : Matrix m m R)) := by
  subst hE hE'
  have he (X : Matrix m m R) : (E : Matrix m m R) * ((↑E⁻¹ : Matrix m m R) * X) = X := by
    rw [← Matrix.mul_assoc, E.mul_inv, Matrix.one_mul]
  have hf (X : Matrix n m R) : (E' : Matrix n n R) * ((↑E'⁻¹ : Matrix n n R) * X) = X := by
    rw [← Matrix.mul_assoc, E'.mul_inv, Matrix.one_mul]
  -- The conjugated equation is `E'⁻¹ (P B) E = E'⁻¹ (B' P) E`, and conjugation is injective.
  simp only [Matrix.mul_assoc, he, hf]
  refine ⟨fun h ↦ by simp only [← Matrix.mul_assoc, h], fun h ↦ ?_⟩
  have h' := congr_arg (fun X : Matrix n m R ↦ (E' : Matrix n n R) * X * (↑E⁻¹ : Matrix m m R)) h
  simpa only [Matrix.mul_assoc, hf, E.mul_inv, Matrix.mul_one] using h'

end Matrix
