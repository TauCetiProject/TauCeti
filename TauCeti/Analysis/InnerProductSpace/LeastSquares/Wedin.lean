/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LeastSquares.Wedin.LinearMap
public import TauCeti.Analysis.Matrix.ConditionNumber

/-!
# Wedin's perturbation theorem for least squares

For a full-column-rank matrix `A`, relative perturbations bounded by `ε` preserve full
column rank when `κ₂(A) ε < 1`. We bound the changes of the solution and the residual
by applying `LinearMap.leastSquares_perturbation` to the Euclidean maps.
The factor `κ₂(A)²` in the solution bound multiplies only
the residual term, so a consistent problem loses one power of the condition number.

* `Matrix.norm_residual_sub_le` does not require `κ₂(A) ε < 1`.
* `Matrix.norm_leastSquares_sub_le` bounds the absolute change even at the zero solution.
* `Matrix.leastSquares_perturbation` gives the relative form for nonzero solutions.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1st ed.,
  SIAM, 1996, Theorem 19.1 (Wedin), pp. 392–393.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

section

variable {A D : Matrix m n 𝕜} {b f : EuclideanSpace 𝕜 m} {x y : EuclideanSpace 𝕜 n}
  {ε : ℝ}

/-- Wedin's residual bound holds even if the original solution is zero or the perturbed
matrix loses column rank. -/
theorem norm_residual_sub_le
    (hA : A.rank = Fintype.card n) (hD : ‖D‖ ≤ ε * ‖A‖) (hf : ‖f‖ ≤ ε * ‖b‖)
    (hx : A.toEuclideanLin.IsLeastSquares b x)
    (hy : (A + D).toEuclideanLin.IsLeastSquares (b + f) y) :
    ‖(b - A.toEuclideanLin x) - (b + f - (A + D).toEuclideanLin y)‖ ≤
      (1 + 2 * A.condTwo) * ε * ‖b‖ := by
  rw [rank_eq_card_iff_mulVec_injective, ← injective_toEuclideanLin_iff] at hA
  rw [← norm_toContinuousLinearMap_toEuclideanLin D,
    ← norm_toContinuousLinearMap_toEuclideanLin A] at hD
  rw [map_add] at hy
  rw [← condTwo_toEuclideanLin, map_add]
  exact LinearMap.norm_residual_sub_le hA hD hf hx hy

/-- Below the reciprocal condition number, the absolute change in the least squares
solution is bounded even when the original solution vanishes. -/
theorem norm_leastSquares_sub_le
    (hA : A.rank = Fintype.card n) (hD : ‖D‖ ≤ ε * ‖A‖) (hf : ‖f‖ ≤ ε * ‖b‖)
    (hκ : A.condTwo * ε < 1) (hx : A.toEuclideanLin.IsLeastSquares b x)
    (hy : (A + D).toEuclideanLin.IsLeastSquares (b + f) y) :
    ‖x - y‖ ≤ A.condTwo * ε / (1 - A.condTwo * ε) *
      (2 * ‖x‖ + (A.condTwo + 1) * ‖b - A.toEuclideanLin x‖ / ‖A‖) := by
  rw [rank_eq_card_iff_mulVec_injective, ← injective_toEuclideanLin_iff] at hA
  rw [← norm_toContinuousLinearMap_toEuclideanLin D,
    ← norm_toContinuousLinearMap_toEuclideanLin A] at hD
  rw [map_add] at hy
  rw [← condTwo_toEuclideanLin] at hκ
  rw [← condTwo_toEuclideanLin, ← norm_toContinuousLinearMap_toEuclideanLin A]
  exact LinearMap.norm_leastSquares_sub_le hA hD hf hκ hx hy

end

/-- **Wedin's least squares perturbation theorem.** At a nonzero least squares solution
of a problem with full column rank, relative perturbations below the reciprocal spectral
condition number preserve the rank and control both the solution and residual changes. -/
theorem leastSquares_perturbation {A D : Matrix m n 𝕜}
    {b f : EuclideanSpace 𝕜 m} {x y : EuclideanSpace 𝕜 n} {ε : ℝ}
    (hA : A.rank = Fintype.card n) (hD : ‖D‖ ≤ ε * ‖A‖) (hf : ‖f‖ ≤ ε * ‖b‖)
    (hκ : A.condTwo * ε < 1) (hx : A.toEuclideanLin.IsLeastSquares b x)
    (hy : (A + D).toEuclideanLin.IsLeastSquares (b + f) y) (hx₀ : x ≠ 0) :
    (A + D).rank = Fintype.card n ∧
      ‖x - y‖ ≤ A.condTwo * ε / (1 - A.condTwo * ε) *
        (2 + (A.condTwo + 1) * ‖b - A.toEuclideanLin x‖ / (‖A‖ * ‖x‖)) * ‖x‖ ∧
      ‖(b - A.toEuclideanLin x) - (b + f - (A + D).toEuclideanLin y)‖ ≤
        (1 + 2 * A.condTwo) * ε * ‖b‖ := by
  rw [rank_eq_card_iff_mulVec_injective, ← injective_toEuclideanLin_iff] at hA
  rw [← norm_toContinuousLinearMap_toEuclideanLin D,
    ← norm_toContinuousLinearMap_toEuclideanLin A] at hD
  rw [map_add] at hy
  rw [← condTwo_toEuclideanLin] at hκ
  rw [rank_eq_card_iff_mulVec_injective, ← injective_toEuclideanLin_iff, map_add,
    ← condTwo_toEuclideanLin, ← norm_toContinuousLinearMap_toEuclideanLin A]
  exact LinearMap.leastSquares_perturbation hA hD hf hκ hx hy hx₀

end Matrix
