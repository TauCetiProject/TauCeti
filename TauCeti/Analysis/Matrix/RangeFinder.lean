/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EckartYoung
public import TauCeti.Analysis.Matrix.EuclideanLin.Projection
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# The deterministic error bound of the randomized range finder

The randomized range finder approximates a matrix `A` by `P A`, where `P = rangeProj (A * Ω)` is
the orthogonal projector onto the range of the sketch `A * Ω` of `A` by a test matrix `Ω`. This
file proves the deterministic bound on its residual `A - P A`, valid for every test matrix: for
every `R` with `A_k * Ω * R = A_k`, where `A_k = truncSVD A k` is the truncated singular value
expansion,
`‖A - P A‖² ≤ ‖A - A_k‖² + ‖(A - A_k) * Ω * R‖²` in the spectral norm, and
`‖A - P A‖_F² ≤ ∑_{i ≥ k} σᵢ² + ‖(A - A_k) * Ω * R‖_F²` in the Frobenius norm.
When the first `k` right singular coordinates `Ω₁ = V₁ᴴ Ω` of `Ω` have full row rank,
`R = Ω₁† V₁ᴴ` is admissible and `(A - A_k) * Ω * R` has the norm of the classical term
`Σ₂ Ω₂ Ω₁†`. The bound isolates the only random quantity in the error of the range finder with a
random test matrix.

The bounds hold for any `B` in place of `A_k` whose rows are orthogonal to those of `A - B`
(`(A - B) * Bᴴ = 0`). The argument has two steps. First, `P A` is at least as close to `A` as
any matrix `A * Ω * R'` with columns in the range of `A * Ω`. Second, for `R' = R * Q`, with `Q`
the projector onto the row space of `B`, the difference `A - A * Ω * R'` is
`(A - B) - (A - B) * Ω * R * Q`, a sum of two matrices with orthogonal rows.

## Main results

* `Matrix.l2_opNorm_sub_rangeProj_mul_le`, `Matrix.frobenius_norm_sub_rangeProj_mul_le`:
  `‖A - rangeProj Y * A‖ ≤ ‖A - Y * R‖` for every `R`.
* `Matrix.rangeFinder_error_le_of_mul_conjTranspose_eq_zero` and
  `Matrix.rangeFinder_error_le_frobenius_of_mul_conjTranspose_eq_zero`: the bounds for any `B`
  with `(A - B) * Bᴴ = 0`.
* `Matrix.rangeFinder_error_le`: the deterministic range-finder bound in the spectral norm,
  `‖A - P A‖² ≤ ‖A - A_k‖² + ‖(A - A_k) * Ω * R‖²`.
* `Matrix.rangeFinder_error_le_add`: its unsquared form `‖A - P A‖ ≤ σ_k + ‖(A - A_k) * Ω * R‖`.
* `Matrix.rangeFinder_error_le_frobenius`: the Frobenius form,
  `‖A - P A‖_F² ≤ ∑_{i ≥ k} σᵢ² + ‖(A - A_k) * Ω * R‖_F²`.

## References

* N. Halko, P.-G. Martinsson, J. A. Tropp, *Finding structure with randomness*, SIAM Review 53
  (2011): Theorem 9.1.
* P.-G. Martinsson, J. A. Tropp, *Randomized numerical linear algebra: foundations and
  algorithms*, Acta Numerica 29 (2020): §11.1.1, p. 467, and Theorem 11.4, (11.2), p. 472.
-/

public section

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {m n l : Type*}

/-- The residual `A - P A` of the projection onto the range of `Y` is the residual
`A - Y * R` of any matrix with columns in that range, projected onto the orthogonal complement. -/
private theorem sub_rangeProj_mul_eq [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
    (A : Matrix m n 𝕜) (Y : Matrix m l 𝕜) (R : Matrix l n 𝕜) :
    A - rangeProj Y * A = (1 - rangeProj Y) * (A - Y * R) := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, ← Matrix.mul_assoc, rangeProj_mul_self]
  abel

section Orthogonal

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- For `B` with rows orthogonal to those of `A - B`, and `R` with `B * Ω * R = B`, the matrix
`A * Ω * (R * Q)`, with `Q` the projector onto the row space of `B`, differs from `A` by
`(A - B) - (A - B) * Ω * R * Q`. -/
private theorem sub_mul_mul_rangeProj_eq [Fintype l] {A B : Matrix m n 𝕜} {Ω : Matrix n l 𝕜}
    {R : Matrix l n 𝕜} (hR : B * Ω * R = B) :
    A - A * Ω * (R * rangeProj Bᴴ) = (A - B) - (A - B) * Ω * R * rangeProj Bᴴ := by
  have hBQ : B * rangeProj Bᴴ = B := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_rangeProj] using
      congrArg conjTranspose (rangeProj_mul_self Bᴴ)
  have hA : A * Ω * (R * rangeProj Bᴴ) = B + (A - B) * Ω * R * rangeProj Bᴴ := by
    conv_lhs => rw [← add_sub_cancel B A]
    simp only [Matrix.add_mul, ← Matrix.mul_assoc, hR, hBQ]
  rw [hA]
  abel

/-- If the rows of `A - B` are orthogonal to those of `B`, they are orthogonal to those of every
`F * Q`, with `Q` the projector onto the row space of `B`. -/
private theorem sub_mul_conjTranspose_mul_rangeProj {A B : Matrix m n 𝕜}
    (hB : (A - B) * Bᴴ = 0) (F : Matrix m n 𝕜) : (A - B) * (F * rangeProj Bᴴ)ᴴ = 0 := by
  rw [conjTranspose_mul, conjTranspose_rangeProj, ← Matrix.mul_assoc,
    (mul_rangeProj_eq_zero_iff _ _).2 hB, Matrix.zero_mul]

end Orthogonal

variable [Fintype m] [Fintype n] [Fintype l] [DecidableEq m] [DecidableEq l]

section L2

open scoped Matrix.Norms.L2Operator

variable [DecidableEq n]

/-- In the spectral norm, `rangeProj Y * A` is at least as close to `A` as any matrix `Y * R`
with columns in the range of `Y`. -/
theorem l2_opNorm_sub_rangeProj_mul_le (A : Matrix m n 𝕜) (Y : Matrix m l 𝕜)
    (R : Matrix l n 𝕜) : ‖A - rangeProj Y * A‖ ≤ ‖A - Y * R‖ := by
  rw [sub_rangeProj_mul_eq A Y R]
  exact (isStarProjection_rangeProj Y).one_sub.l2_opNorm_mul_le_left _

/-- **The deterministic range-finder bound**, spectral norm, for any `B` whose rows are orthogonal
to those of `A - B`: if `B * Ω * R = B`, then the projector `P` onto the range of `A * Ω`
satisfies `‖A - P A‖² ≤ ‖A - B‖² + ‖(A - B) * Ω * R‖²`. -/
theorem rangeFinder_error_le_of_mul_conjTranspose_eq_zero {A B : Matrix m n 𝕜}
    (Ω : Matrix n l 𝕜) (R : Matrix l n 𝕜) (hB : (A - B) * Bᴴ = 0) (hR : B * Ω * R = B) :
    ‖A - rangeProj (A * Ω) * A‖ ^ 2 ≤ ‖A - B‖ ^ 2 + ‖(A - B) * Ω * R‖ ^ 2 := by
  have h := l2_opNorm_sub_rangeProj_mul_le A (A * Ω) (R * rangeProj Bᴴ)
  rw [sub_mul_mul_rangeProj_eq hR] at h
  have horth : (A - B) * (-((A - B) * Ω * R * rangeProj Bᴴ))ᴴ = 0 := by
    rw [conjTranspose_neg, Matrix.mul_neg, sub_mul_conjTranspose_mul_rangeProj hB, neg_zero]
  calc ‖A - rangeProj (A * Ω) * A‖ ^ 2
      ≤ ‖A - B - (A - B) * Ω * R * rangeProj Bᴴ‖ ^ 2 := by gcongr
    _ ≤ ‖A - B‖ ^ 2 + ‖(A - B) * Ω * R * rangeProj Bᴴ‖ ^ 2 := by
      rw [sub_eq_add_neg (A - B)]
      simpa only [norm_neg] using l2_opNorm_add_sq_le_of_mul_conjTranspose_eq_zero horth
    _ ≤ ‖A - B‖ ^ 2 + ‖(A - B) * Ω * R‖ ^ 2 := by
      gcongr
      exact (isStarProjection_rangeProj _).l2_opNorm_mul_le_right _

/-- **The deterministic range-finder bound** in the spectral norm. For a test matrix `Ω` and any
`R` with `A_k * Ω * R = A_k`, where `A_k = truncSVD A k`, the projector `P` onto the range of
`A * Ω` satisfies `‖A - P A‖² ≤ ‖A - A_k‖² + ‖(A - A_k) * Ω * R‖²`. -/
theorem rangeFinder_error_le (A : Matrix m n 𝕜) (k : ℕ) (Ω : Matrix n l 𝕜) (R : Matrix l n 𝕜)
    (hR : truncSVD A k * Ω * R = truncSVD A k) :
    ‖A - rangeProj (A * Ω) * A‖ ^ 2 ≤
      ‖A - truncSVD A k‖ ^ 2 + ‖(A - truncSVD A k) * Ω * R‖ ^ 2 :=
  rangeFinder_error_le_of_mul_conjTranspose_eq_zero Ω R
    (sub_truncSVD_mul_conjTranspose_truncSVD A k) hR

/-- **The deterministic range-finder bound**, unsquared: under the hypothesis of
`Matrix.rangeFinder_error_le`, `‖A - P A‖ ≤ σ_k + ‖(A - A_k) * Ω * R‖`, with `σ_k` the singular
value of `A` of index `k`, counted from zero. -/
theorem rangeFinder_error_le_add (A : Matrix m n 𝕜) (k : ℕ) (Ω : Matrix n l 𝕜)
    (R : Matrix l n 𝕜) (hR : truncSVD A k * Ω * R = truncSVD A k) :
    ‖A - rangeProj (A * Ω) * A‖ ≤
      (toEuclideanLin A).singularValues k + ‖(A - truncSVD A k) * Ω * R‖ := by
  have h := rangeFinder_error_le A k Ω R hR
  rw [l2_opNorm_sub_truncSVD] at h
  nlinarith [norm_nonneg (A - rangeProj (A * Ω) * A), norm_nonneg ((A - truncSVD A k) * Ω * R),
    (toEuclideanLin A).singularValues_nonneg k]

end L2

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- In the Frobenius norm, `rangeProj Y * A` is at least as close to `A` as any matrix `Y * R`
with columns in the range of `Y`. -/
theorem frobenius_norm_sub_rangeProj_mul_le (A : Matrix m n 𝕜) (Y : Matrix m l 𝕜)
    (R : Matrix l n 𝕜) : ‖A - rangeProj Y * A‖ ≤ ‖A - Y * R‖ := by
  rw [sub_rangeProj_mul_eq A Y R]
  exact (isStarProjection_rangeProj Y).one_sub.frobenius_norm_mul_le_left _

/-- **The deterministic range-finder bound**, Frobenius norm, for any `B` whose rows are
orthogonal to those of `A - B`: if `B * Ω * R = B`, then the projector `P` onto the range of
`A * Ω` satisfies `‖A - P A‖_F² ≤ ‖A - B‖_F² + ‖(A - B) * Ω * R‖_F²`. -/
theorem rangeFinder_error_le_frobenius_of_mul_conjTranspose_eq_zero {A B : Matrix m n 𝕜}
    (Ω : Matrix n l 𝕜) (R : Matrix l n 𝕜) (hB : (A - B) * Bᴴ = 0) (hR : B * Ω * R = B) :
    ‖A - rangeProj (A * Ω) * A‖ ^ 2 ≤ ‖A - B‖ ^ 2 + ‖(A - B) * Ω * R‖ ^ 2 := by
  classical
  have h := frobenius_norm_sub_rangeProj_mul_le A (A * Ω) (R * rangeProj Bᴴ)
  rw [sub_mul_mul_rangeProj_eq hR] at h
  have horth : (A - B) * (-((A - B) * Ω * R * rangeProj Bᴴ))ᴴ = 0 := by
    rw [conjTranspose_neg, Matrix.mul_neg, sub_mul_conjTranspose_mul_rangeProj hB, neg_zero]
  calc ‖A - rangeProj (A * Ω) * A‖ ^ 2
      ≤ ‖A - B - (A - B) * Ω * R * rangeProj Bᴴ‖ ^ 2 := by gcongr
    _ = ‖A - B‖ ^ 2 + ‖(A - B) * Ω * R * rangeProj Bᴴ‖ ^ 2 := by
      rw [sub_eq_add_neg (A - B)]
      simpa only [norm_neg] using frobenius_norm_add_sq_of_mul_conjTranspose_eq_zero horth
    _ ≤ ‖A - B‖ ^ 2 + ‖(A - B) * Ω * R‖ ^ 2 := by
      gcongr
      exact (isStarProjection_rangeProj _).frobenius_norm_mul_le_right _

/-- **The deterministic range-finder bound** in the Frobenius norm. For a test matrix `Ω` and any
`R` with `A_k * Ω * R = A_k`, where `A_k = truncSVD A k`, the projector `P` onto the range of
`A * Ω` satisfies `‖A - P A‖_F² ≤ ∑_{i ≥ k} σᵢ² + ‖(A - A_k) * Ω * R‖_F²`. -/
theorem rangeFinder_error_le_frobenius [DecidableEq n] (A : Matrix m n 𝕜) (k : ℕ) (Ω : Matrix n l 𝕜)
    (R : Matrix l n 𝕜) (hR : truncSVD A k * Ω * R = truncSVD A k) :
    ‖A - rangeProj (A * Ω) * A‖ ^ 2 ≤ tailSq A k + ‖(A - truncSVD A k) * Ω * R‖ ^ 2 := by
  rw [← frobenius_norm_sub_truncSVD_sq]
  exact rangeFinder_error_le_frobenius_of_mul_conjTranspose_eq_zero Ω R
    (sub_truncSVD_mul_conjTranspose_truncSVD A k) hR

end Frobenius

end Matrix
