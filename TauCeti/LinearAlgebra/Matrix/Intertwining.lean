/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul

/-!
# Matrix intertwining relations

A rectangular matrix intertwining two square matrices also intertwines their powers.
`map_mul_eq_mul_of_mul_eq_one` shows that taking a two-sided inverse reverses the direction
of a twisted intertwining relation.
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
    [DecidableEq n] {F : Type*} [FunLike F R R] [RingHomClass F R R] (σ : F)
    {A : Matrix m m R} {B : Matrix n n R} {H : Matrix n m R}
    {G : Matrix m n R} (hGH : G * H = 1) (hHG : H * G = 1) (h : H.map σ * A = B * H) :
    G.map σ * B = A * G := by
  have hσ : G.map σ * H.map σ = 1 := by
    rw [← Matrix.map_mul, hGH, Matrix.map_one _ (map_zero σ) (map_one σ)]
  calc G.map σ * B = G.map σ * (B * H) * G := by simp [Matrix.mul_assoc, hHG]
    _ = A * G := by rw [← h, ← Matrix.mul_assoc, hσ, Matrix.one_mul]

end Matrix
