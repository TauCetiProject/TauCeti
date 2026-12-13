/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Eigenvalues.Kernel

/-!
# Locally linear embedding

For a real matrix `R` whose rows sum to one, locally linear embedding minimizes the total
reconstruction error of coordinate columns that are orthonormal and have mean zero. The least
error is the sum of the smallest eigenvalues of `(1 - R)ᵀ * (1 - R)` after removing one zero
eigenvalue, the one corresponding to the constant vector. No symmetry or nonnegativity of `R`
is required.

`Matrix.isLeast_locallyLinearEmbedding` gives both the lower bound and an attaining family,
including when the reconstruction matrix has a kernel of dimension greater than one.
It specializes `Matrix.PosSemidef.isLeast_sum_dotProduct_mulVec_of_mulVec_eq_zero` to
`(1 - R)ᴴ * (1 - R)` and the all-ones kernel vector, using
`Matrix.dotProduct_conjTranspose_one_sub_mul_mulVec` to identify
the reconstruction error. The matrix lemma rests on Ky Fan's minimum principle orthogonal
to a bottom eigenvector, `LinearMap.IsSymmetric.isLeast_sum_re_inner_apply_self_of_apply_eq`.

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

/-- The Gram quadratic form of `1 - R` is the total squared reconstruction error. -/
theorem dotProduct_conjTranspose_one_sub_mul_mulVec (R : Matrix V V ℝ) (x : V → ℝ) :
    x ⬝ᵥ (((1 - R)ᴴ * (1 - R)) *ᵥ x) =
      ∑ i, (x i - ∑ j, R i j * x j) ^ 2 := by
  rw [← mulVec_mulVec, conjTranspose_eq_transpose_of_trivial,
    dotProduct_transpose_mulVec, sub_mulVec, one_mulVec]
  simp only [dotProduct, Pi.sub_apply, mulVec]
  exact sum_congr rfl fun i _ ↦ (pow_two _).symm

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
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hR1 : (1 - R) *ᵥ (1 : V → ℝ) = 0 := by
    rw [sub_mulVec, one_mulVec, sub_eq_zero]
    ext i
    simp [mulVec, dotProduct, hR]
  have hM1 : ((1 - R)ᴴ * (1 - R)) *ᵥ (1 : V → ℝ) = 0 := by
    rw [← mulVec_mulVec, hR1, mulVec_zero]
  simpa only [dotProduct_one, dotProduct_conjTranspose_one_sub_mul_mulVec] using
    (posSemidef_conjTranspose_mul_self (1 - R)).isLeast_sum_dotProduct_mulVec_of_mulVec_eq_zero
      (one_ne_zero : (1 : V → ℝ) ≠ 0) hM1 hp

end Matrix
