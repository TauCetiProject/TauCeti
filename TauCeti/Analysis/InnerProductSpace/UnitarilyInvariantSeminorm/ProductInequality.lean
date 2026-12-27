/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic
import Mathlib.Analysis.Normed.Lp.Matrix
import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot
import TauCeti.Analysis.InnerProductSpace.SingularValues.ArithmeticGeometricMean
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Heinz

/-!
# The product inequality `4 ‖A B‖ ≤ ‖(A + B)²‖`

For positive endomorphisms `A`, `B` of a finite-dimensional inner product space over
`𝕜 = ℝ, ℂ` and every unitarily invariant seminorm `N`, the product of `A` and `B` is controlled
by the square of their sum:

`4 N (A B) ≤ N ((A + B)²)`.

For numbers this is `4 a b ≤ (a + b)²`. It is due to Bhatia and Kittaneh, and is a companion of
their arithmetic–geometric mean inequality `2 N (A† B) ≤ N (A A† + B B†)`.

## The argument

Let `P = √A`, `Q = √B` and `R = √(A + B)`. The Bhatia–Davis inequality
`2 N (P X Q) ≤ N (P² X + X Q²)`, for `X = P Q`, gives `2 N (A B) ≤ N (P (A + B) Q)`, since
`P² (P Q) + (P Q) Q² = P (A + B) Q`. The arithmetic–geometric mean inequality for the factors
`R P` and `R Q` gives `2 N (P (A + B) Q) ≤ N ((A + B)²)`, since `(R P)† (R Q) = P R² Q` and
`(R P)(R P)† + (R Q)(R Q)† = R (A + B) R = (A + B)²`. This replaces the `2 × 2` block matrix of
the textbook proof by the square root of `A + B`.

## Main results

* `TauCeti.UnitarilyInvariantSeminorm.four_mul_map_comp_le`: `4 N (A B) ≤ N ((A + B)²)` for
  positive endomorphisms.
* `TauCeti.UnitarilyInvariantSeminorm.four_mul_mat_mul_le`: the same for positive semidefinite
  matrices acting on Euclidean space.

## References

* R. Bhatia and F. Kittaneh, *Notes on matrix arithmetic–geometric mean inequalities*, Linear
  Algebra Appl. **308** (2000), 203–211.
* X. Zhan, *Matrix Inequalities*, Lecture Notes in Mathematics 1790, Springer (2002),
  Theorem 4.25 (p. 77).
-/

public section

open LinearMap (adjoint)

namespace TauCeti.UnitarilyInvariantSeminorm

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- **The Bhatia–Kittaneh product inequality**: for positive endomorphisms `A`, `B`,
`4 N (A B) ≤ N ((A + B)²)` for every unitarily invariant seminorm `N`. -/
theorem four_mul_map_comp_le (N : UnitarilyInvariantSeminorm 𝕜 E E) {A B : E →ₗ[𝕜] E}
    (hA : A.IsPositive) (hB : B.IsPositive) :
    4 * N (A ∘ₗ B) ≤ N ((A + B) ∘ₗ (A + B)) := by
  have hS : (A + B).IsPositive := hA.add hB
  set P := hA.sqrt
  set Q := hB.sqrt
  set R := hS.sqrt
  have hP : P.IsSymmetric := hA.sqrt_isSymmetric
  have hQ : Q.IsSymmetric := hB.sqrt_isSymmetric
  have hR : R.IsSymmetric := hS.sqrt_isSymmetric
  have hPP : P ∘ₗ P = A := hA.sqrt_sq
  have hQQ : Q ∘ₗ Q = B := hB.sqrt_sq
  have hRR : R ∘ₗ R = A + B := hS.sqrt_sq
  -- Bhatia–Davis with `X = P Q`: `2 N (A B) ≤ N (P (A + B) Q)`.
  have h₁ := two_mul_map_comp_comp_le N hP hQ (P ∘ₗ Q)
  have e₁ : P ∘ₗ (P ∘ₗ Q) ∘ₗ Q = A ∘ₗ B := by
    rw [← hPP, ← hQQ]
    simp only [LinearMap.comp_assoc]
  have e₂ : P ∘ₗ P ∘ₗ (P ∘ₗ Q) + (P ∘ₗ Q) ∘ₗ Q ∘ₗ Q = P ∘ₗ (R ∘ₗ R) ∘ₗ Q := by
    rw [hRR, LinearMap.add_comp, LinearMap.comp_add, ← hPP, ← hQQ]
    simp only [LinearMap.comp_assoc]
  rw [e₁, e₂] at h₁
  -- Arithmetic–geometric mean with `R P` and `R Q`: `2 N (P (A + B) Q) ≤ N ((A + B)²)`.
  have h₂ := two_mul_map_adjoint_comp_le N (R ∘ₗ P) (R ∘ₗ Q)
  have e₃ : adjoint (R ∘ₗ P) ∘ₗ R ∘ₗ Q = P ∘ₗ (R ∘ₗ R) ∘ₗ Q := by
    rw [LinearMap.adjoint_comp, hR.adjoint_eq, hP.adjoint_eq]
    simp only [LinearMap.comp_assoc]
  have e₄ : (R ∘ₗ P) ∘ₗ adjoint (R ∘ₗ P) + (R ∘ₗ Q) ∘ₗ adjoint (R ∘ₗ Q) =
      (A + B) ∘ₗ (A + B) := by
    rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp, hR.adjoint_eq, hP.adjoint_eq,
      hQ.adjoint_eq]
    calc _ = R ∘ₗ (P ∘ₗ P + Q ∘ₗ Q) ∘ₗ R := by
          rw [LinearMap.add_comp, LinearMap.comp_add]
          simp only [LinearMap.comp_assoc]
      _ = _ := by
          rw [hPP, hQQ, ← hRR]
          simp only [LinearMap.comp_assoc]
  rw [e₃, e₄] at h₂
  linarith

section Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped ComplexOrder

/-- **The Bhatia–Kittaneh product inequality** for matrices: for positive semidefinite `A`, `B`,
`4 N (A B) ≤ N ((A + B)²)` for every unitarily invariant seminorm `N` on the Euclidean linear
maps. -/
theorem four_mul_mat_mul_le
    (N : UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n))
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    4 * N (A * B).toEuclideanLin ≤ N ((A + B) ^ 2).toEuclideanLin := by
  rw [sq, Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, map_add]
  exact four_mul_map_comp_le N (Matrix.isPositive_toEuclideanLin_iff.mpr hA)
    (Matrix.isPositive_toEuclideanLin_iff.mpr hB)

end Matrix

end TauCeti.UnitarilyInvariantSeminorm
