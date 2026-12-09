/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.InnerProductSpace.Spectral.KyFan.Kernel
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Locally linear embedding

For a real matrix `R` whose rows sum to one, locally linear embedding minimizes the total
reconstruction error of coordinate columns that are orthonormal and have mean zero. The least
error is the sum of the smallest eigenvalues of `(1 - R)ᵀ * (1 - R)` after removing one zero
eigenvalue, the one corresponding to the constant vector. No symmetry or nonnegativity of `R`
is required.

`Matrix.isLeast_locallyLinearEmbedding` gives both the lower bound and an attaining family,
including when the reconstruction matrix has a kernel of dimension greater than one.
It applies `LinearMap.IsSymmetric.isLeast_sum_re_inner_apply_self_of_apply_eq`, Ky Fan's
minimum principle orthogonal to a bottom eigenvector, to the constant vector.

## References

* S. T. Roweis and L. K. Saul, *Nonlinear dimensionality reduction by locally linear embedding*,
  Science 290 (2000), 2323–2326.
* J. Wang, *Geometric Structure of High-Dimensional Data and Dimensionality Reduction*,
  Springer, 2012, equations (10.4)–(10.6), pp. 206–207.
-/

public section

open Finset
open scoped InnerProductSpace

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The locally linear embedding minimum.** If the rows of `R` sum to one and `p + 1 ≤ n`,
the least reconstruction error of `p` orthonormal, mean-zero coordinate columns is the sum
of the eigenvalues at indices `n - 2, …, n - 1 - p` of `(1 - R)ᵀ * (1 - R)`, listed in
decreasing order. In particular, the minimum is attained, even for nonsymmetric weights. -/
theorem isLeast_locallyLinearEmbedding (R : Matrix V V ℝ) (hR : ∀ i, ∑ j, R i j = 1)
    {p : ℕ} (hp : p + 1 ≤ Fintype.card V) :
    IsLeast {t | ∃ x : Fin p → V → ℝ,
        (∀ a b, x a ⬝ᵥ x b = if a = b then 1 else 0) ∧
        (∀ a, ∑ i, x a i = 0) ∧
        t = ∑ a, ∑ i, (x a i - ∑ j, R i j * x a j) ^ 2}
      (∑ a : Fin p, (isHermitian_conjTranspose_mul_self (1 - R)).eigenvalues₀
        ⟨Fintype.card V - 2 - a.val, by omega⟩) := by
  let M := (1 - R)ᴴ * (1 - R)
  have hT : M.toEuclideanLin.IsPositive :=
    isPositive_toEuclideanLin_iff.2 (posSemidef_conjTranspose_mul_self (1 - R))
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  let e : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ ↦ 1)
  have he : e ≠ 0 := fun h ↦ by
    simpa [e] using congrFun (congrArg WithLp.ofLp h) hne.some
  have hR1 : (1 - R) *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
    rw [sub_mulVec, one_mulVec, sub_eq_zero]
    ext i
    simp [mulVec, dotProduct, hR]
  have hTe : M.toEuclideanLin e = 0 := by
    rw [toLpLin_apply]
    simp only [e, M, ← mulVec_mulVec, hR1, mulVec_zero, WithLp.toLp_zero]
  have hform (x : V → ℝ) :
      x ⬝ᵥ (M *ᵥ x) = ∑ i, (x i - ∑ j, R i j * x j) ^ 2 := by
    dsimp only [M]
    rw [← mulVec_mulVec, conjTranspose_eq_transpose_of_trivial,
      dotProduct_transpose_mulVec, sub_mulVec, one_mulVec]
    simp only [dotProduct, Pi.sub_apply, mulVec]
    exact sum_congr rfl fun i _ ↦ (pow_two _).symm
  have h := hT.isSymmetric.isLeast_sum_re_inner_apply_self_of_apply_eq finrank_euclideanSpace he
    (hT.nonneg_eigenvalues _) (by rw [hTe, RCLike.ofReal_zero, zero_smul]) hp
  rw [IsHermitian.eigenvalues₀_eq_eigenvalues]
  convert h using 2
  ext t
  constructor
  · rintro ⟨x, hx, h1, rfl⟩
    refine ⟨fun a ↦ WithLp.toLp 2 (x a), orthonormal_iff_ite.2 fun a b ↦ ?_, fun a ↦ ?_, ?_⟩
    · simpa [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] using hx a b
    · simpa [e, EuclideanSpace.inner_toLp_toLp, dotProduct] using h1 a
    · exact sum_congr rfl fun a _ ↦ by
        rw [RCLike.re_to_real, inner_toEuclideanLin_toLp_eq_dotProduct_mulVec, hform]
  · rintro ⟨w, hw, h1, rfl⟩
    refine ⟨fun a ↦ WithLp.ofLp (w a), fun a b ↦ ?_, fun a ↦ ?_, ?_⟩
    · simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
        orthonormal_iff_ite.1 hw a b
    · simpa [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using h1 a
    · exact sum_congr rfl fun a _ ↦ by
        rw [← hform, ← inner_toEuclideanLin_toLp_eq_dotProduct_mulVec,
          WithLp.toLp_ofLp, RCLike.re_to_real]

end Matrix
