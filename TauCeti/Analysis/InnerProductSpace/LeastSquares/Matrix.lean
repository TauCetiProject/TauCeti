/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti
-/
module

public import TauCeti.Analysis.InnerProductSpace.LeastSquares.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Least-squares solutions of matrix equations

For a matrix `A : Matrix m n 𝕜` over `ℝ` or `ℂ` and a right-hand side `b`, a least-squares
solution of `A x ≈ b` is a least-squares solution for the linear map `Matrix.toEuclideanLin A`
in the sense of `LinearMap.IsLeastSquares`: `x` minimizes the Euclidean residual
`‖b - A x‖`. This file translates the characterizations of `LinearMap.IsLeastSquares` into
matrix terms.

## Main results

* `Matrix.isLeastSquares_toEuclideanLin_tfae`: `x` is a least-squares solution if and only if
  it solves the normal equations `Aᴴ A x = Aᴴ b`, if and only if the residual `b - A x` is
  orthogonal to the range of `A`, if and only if `A x` is the orthogonal projection of `b` onto
  the range of `A`.
* `Matrix.exists_isLeastSquares_toEuclideanLin`: a least-squares solution exists, all of them
  have the same fitted value `A x`, and the solution is unique exactly when `A` has full column
  rank.
* `Matrix.starProjection_range_toEuclideanLin_apply`: if `AᴴA` is invertible, the orthogonal
  projection onto the range of `A` is `b ↦ A (AᴴA)⁻¹ Aᴴ b`.

## References

* Å. Björck, *Numerical Methods for Least Squares Problems*, 2nd ed., SIAM, 2024,
  Theorem 1.1.8, p. 7.
* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  Theorem (4.8.1.3), p. 233.
* L. N. Trefethen and D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Theorem 11.1, p. 80.
-/

public section

namespace Matrix

open LinearMap

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- **Characterizations of least-squares solutions.** For a matrix `A` over `ℝ` or `ℂ`, the
following are equivalent: `x` minimizes `‖b - A x‖`; `x` solves the normal equations
`Aᴴ A x = Aᴴ b`; the residual `b - A x` is orthogonal to every vector `A y`; and `A x` is the
orthogonal projection of `b` onto the range of `A`. -/
theorem isLeastSquares_toEuclideanLin_tfae [DecidableEq m] (A : Matrix m n 𝕜)
    (b : EuclideanSpace 𝕜 m) (x : EuclideanSpace 𝕜 n) :
    List.TFAE
      [(toEuclideanLin A).IsLeastSquares b x,
        toEuclideanLin (Aᴴ * A) x = toEuclideanLin Aᴴ b,
        ∀ y, inner 𝕜 (toEuclideanLin A y) (b - toEuclideanLin A x) = 0,
        toEuclideanLin A x = (range (toEuclideanLin A)).starProjection b] := by
  tfae_have 1 ↔ 2 := by
    rw [isLeastSquares_iff_adjoint_apply, toEuclideanLin_conjTranspose_mul,
      toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.comp_apply]
  tfae_have 1 ↔ 3 := by
    rw [isLeastSquares_iff_sub_mem_orthogonal_range, Submodule.mem_orthogonal]
    simp only [LinearMap.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  tfae_have 1 ↔ 4 := isLeastSquares_iff_apply_eq_starProjection
  tfae_finish

/-- **Existence and uniqueness of least-squares solutions.** For a matrix `A` over `ℝ` or `ℂ`
and every right-hand side `b`, a least-squares solution exists, all least-squares solutions have
the same fitted value `A x`, and the least-squares solution is unique if and only if `A` has
full column rank. -/
theorem exists_isLeastSquares_toEuclideanLin (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) :
    (∃ x, (toEuclideanLin A).IsLeastSquares b x) ∧
      (∀ x y, (toEuclideanLin A).IsLeastSquares b x → (toEuclideanLin A).IsLeastSquares b y →
        toEuclideanLin A x = toEuclideanLin A y) ∧
      ((∀ x y, (toEuclideanLin A).IsLeastSquares b x →
          (toEuclideanLin A).IsLeastSquares b y → x = y) ↔
        A.rank = Fintype.card n) := by
  obtain ⟨x₀, hx₀⟩ := (toEuclideanLin A).exists_isLeastSquares b
  refine ⟨⟨x₀, hx₀⟩, fun x y hx hy ↦ hx.apply_eq hy, ?_⟩
  rw [rank_eq_card_iff_mulVec_injective, ← injective_toEuclideanLin_iff,
    ← existsUnique_isLeastSquares_iff_injective (toEuclideanLin A) b]
  exact ⟨fun h ↦ ⟨x₀, hx₀, fun y hy ↦ h y x₀ hy hx₀⟩,
    fun ⟨_, _, h⟩ x y hx hy ↦ (h x hx).trans (h y hy).symm⟩

/-- **The projection onto the range of a matrix.** If the Gram matrix `AᴴA` is invertible, the
orthogonal projection of `b` onto the range of `A` is `A (AᴴA)⁻¹ Aᴴ b`: the vector
`(AᴴA)⁻¹ Aᴴ b` solves the normal equations. -/
theorem starProjection_range_toEuclideanLin_apply (A : Matrix m n 𝕜) (hA : IsUnit (Aᴴ * A).det)
    (b : EuclideanSpace 𝕜 m) :
    (range (toEuclideanLin A)).starProjection b =
      toEuclideanLin A (WithLp.toLp 2 ((Aᴴ * A)⁻¹ *ᵥ (Aᴴ *ᵥ b.ofLp))) := by
  classical
  refine Eq.symm (((isLeastSquares_toEuclideanLin_tfae A b
    (WithLp.toLp 2 ((Aᴴ * A)⁻¹ *ᵥ (Aᴴ *ᵥ b.ofLp)))).out 2 4).1 ?_)
  rw [toLpLin_apply, toLpLin_apply, WithLp.ofLp_toLp, mulVec_mulVec, mul_nonsing_inv _ hA,
    one_mulVec]

end Matrix
