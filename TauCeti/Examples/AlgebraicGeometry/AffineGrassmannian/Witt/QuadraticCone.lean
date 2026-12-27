/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.QuadraticCone.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Checks for the quadratic cone chart

The vertex `(0, 0, 0)` lies on the quadratic cone and `(1, 0, 0)` does not. Over `ℤ/27 = W₃(𝔽₃)` the
matrix `A = 3` of the vertex is fixed by a nontrivial matrix of determinant one, so the invertible
factor `g` of `X = A * g` is not determined by `X`. The matrix `diag(p ^ 2, 1)` has determinant
`p ^ 2` but is not of the form `A * g`.
-/

public section

open Matrix WittVector

namespace TauCeti.AffineGrassmannian.QuadraticConeExamples

example : (0 : Fin 3 → ℤ) ∈ quadraticCone ℤ := by simp

example : ![1, 0, 0] ∉ quadraticCone ℤ := by simp

/-- Over `ℤ/27`, the matrix `g = 1 + 9 E₁₂` has determinant one and satisfies `3 * g = 3`, although
`g ≠ 1`. -/
example : !![3, 0; 0, 3] * !![1, 9; 0, 1] = (!![3, 0; 0, 3] : Matrix (Fin 2) (Fin 2) (ZMod 27)) ∧
    (!![1, 9; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 27)).det = 1 ∧
      (!![1, 9; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 27)) ≠ 1 := by
  decide

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]

/-- The matrix `diag(p ^ 2, 1)` is not in the quadratic cone chart: the row vector `(1, 0)` kills
the columns of its two leading Teichmüller coordinates. -/
example [Nontrivial R] : ¬ ∃ v ∈ quadraticCone R, ∃ g : GL (Fin 2) (WittVector p R),
    quadraticConeMatrix p v * g = !![(p : WittVector p R) ^ 2, 0; 0, 1] := by
  rintro ⟨v, -, g, hg⟩
  have hp₀ : ((p : WittVector p R) ^ 2).coeff 0 = 0 := by
    simp [← teichmullerCoeff_zero]
  have h := eq_zero_of_vecMul_teichmullerCoeff_eq_zero (w := ![1, 0]) g hg
    (by ext j; fin_cases j <;> simp [vecMul, dotProduct, hp₀])
    (by ext j; fin_cases j <;> simp [vecMul, dotProduct])
  simpa using congrFun h 0

end TauCeti.AffineGrassmannian.QuadraticConeExamples
