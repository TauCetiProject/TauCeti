/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic
import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot
import TauCeti.Analysis.InnerProductSpace.SingularValues.ArithmeticGeometricMean
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Heinz

/-!
# The Bhatia–Kittaneh product inequality

Let `N` be a unitarily invariant seminorm on the endomorphisms of a finite-dimensional inner
product space over `𝕜 = ℝ, ℂ`. For positive `A` and `B`,

`4 N (A B) ≤ N ((A + B)²)`.

For numbers `a, b ≥ 0` this is `4 a b ≤ (a + b)²`. The proof combines two arithmetic–geometric mean
inequalities for `N`. The Bhatia–Davis inequality `2 N (P X Q) ≤ N (P² X + X Q²)` for the positive
square roots `P` of `A` and `Q` of `B`, with `X = P Q`, gives `2 N (A B) ≤ N (P (A + B) Q)`. The
inequality `2 N (X† Y) ≤ N (X X† + Y Y†)` for `X = S P` and `Y = S Q`, where `S` is the positive
square root of `A + B`, gives `2 N (P (A + B) Q) ≤ N ((A + B)²)`.

## Main results

* `TauCeti.UnitarilyInvariantSeminorm.four_mul_map_comp_le`: the product inequality for positive
  endomorphisms.
* `TauCeti.UnitarilyInvariantSeminorm.four_mul_mat_mul_le`: the product inequality for positive
  semidefinite matrices.

## References

* R. Bhatia, F. Kittaneh, *Notes on matrix arithmetic–geometric mean inequalities*, Linear
  Algebra Appl. **308** (2000), 203–211.
* X. Zhan, *Matrix Inequalities*, Lecture Notes in Mathematics 1790, Springer (2002),
  Theorem 4.25 (p. 77).
-/

public section

namespace TauCeti.UnitarilyInvariantSeminorm

/-- **The Bhatia–Kittaneh product inequality.** For positive endomorphisms `A` and `B`,
`4 N (A B) ≤ N ((A + B)²)` in every unitarily invariant seminorm `N`. -/
theorem four_mul_map_comp_le {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] (N : UnitarilyInvariantSeminorm 𝕜 E E)
    {A B : E →ₗ[𝕜] E} (hA : A.IsPositive) (hB : B.IsPositive) :
    4 * N (A ∘ₗ B) ≤ N ((A + B) ∘ₗ (A + B)) := by
  have hAB := hA.add hB
  set P := hA.sqrt
  set Q := hB.sqrt
  set S := hAB.sqrt
  have hP : P.IsSymmetric := hA.sqrt_isSymmetric
  have hQ : Q.IsSymmetric := hB.sqrt_isSymmetric
  have hS : S.IsSymmetric := hAB.sqrt_isSymmetric
  have hPP : P * P = A := hA.sqrt_sq
  have hQQ : Q * Q = B := hB.sqrt_sq
  have hSS : S * S = A + B := hAB.sqrt_sq
  -- Bhatia–Davis for `P (P Q) Q = A B`.
  have h₁ : 2 * N (A * B) ≤ N (P * (A + B) * Q) := by
    have h := N.two_mul_map_comp_comp_le hP hQ (P * Q)
    simp only [← Module.End.mul_eq_comp] at h
    have e₁ : P * (P * Q * Q) = A * B := by rw [← hPP, ← hQQ]; noncomm_ring
    have e₂ : P * (P * (P * Q)) + P * Q * (Q * Q) = P * (A + B) * Q := by
      rw [← hPP, ← hQQ]; noncomm_ring
    rwa [e₁, e₂] at h
  -- The arithmetic–geometric mean inequality for `(S P)† (S Q) = P (A + B) Q`.
  have h₂ : 2 * N (P * (A + B) * Q) ≤ N ((A + B) * (A + B)) := by
    have h := N.two_mul_map_adjoint_comp_le (S * P) (S * Q)
    simp only [Module.End.mul_eq_comp, LinearMap.adjoint_comp, hP.adjoint_eq, hQ.adjoint_eq,
      hS.adjoint_eq] at h
    simp only [← Module.End.mul_eq_comp] at h
    have e₁ : P * S * (S * Q) = P * (A + B) * Q := by rw [← hSS]; noncomm_ring
    have e₂ : S * P * (P * S) + S * Q * (Q * S) = (A + B) * (A + B) := by
      calc S * P * (P * S) + S * Q * (Q * S) = S * (P * P + Q * Q) * S := by noncomm_ring
        _ = S * (S * S) * S := by rw [hPP, hQQ, hSS]
        _ = (A + B) * (A + B) := by rw [← hSS]; noncomm_ring
    rwa [e₁, e₂] at h
  rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp]
  linarith

open scoped ComplexOrder in
/-- **The Bhatia–Kittaneh product inequality for matrices.** For positive semidefinite `A` and `B`,
`4 N (A * B) ≤ N ((A + B) ^ 2)` in every unitarily invariant seminorm `N`, the matrices acting on
Euclidean space. -/
theorem four_mul_mat_mul_le {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (N : UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n))
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    4 * N (A * B).toEuclideanLin ≤ N ((A + B) ^ 2).toEuclideanLin := by
  rw [sq, Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, map_add]
  exact N.four_mul_map_comp_le (Matrix.isPositive_toEuclideanLin_iff.mpr hA)
    (Matrix.isPositive_toEuclideanLin_iff.mpr hB)

end TauCeti.UnitarilyInvariantSeminorm
