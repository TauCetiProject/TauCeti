/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.LinearAlgebra.Matrix.Realify
import TauCeti.Analysis.RCLike.Basic

/-!
# The `∞`-operator norm of a realified matrix

For a matrix `A = X + i Y` over an `RCLike` field, the realification
`A.realify = !![X, -Y; Y, X]` (`Matrix.realify`) acts on real and imaginary coordinates. In the
`∞`-operator norm of `Matrix.Norms.Operator`, the largest row sum of entry norms, each row of
`A.realify` has entry norm sum `∑ⱼ (|X i j| + |Y i j|)`. Hence `‖A.realify‖` is the `∞`-operator
norm of the real matrix of entries `|re (A i j)| + |im (A i j)|` (`Matrix.linfty_opNorm_realify`),
and the scalar comparison `‖z‖ ≤ |re z| + |im z| ≤ √2 ‖z‖` gives
`‖A‖ ≤ ‖A.realify‖ ≤ √2 ‖A‖`.

The matrices may be rectangular, and the index types may be empty. The `∞`-operator norm is
distinct from both the entrywise maximum norm and the Euclidean operator norm; for the latter,
realification is an isometry (`Matrix.l2_opNorm_realify`).

For complex vectors, the corresponding comparison of maximum norms is
`TauCeti.norm_complexToRealPi_le` and `TauCeti.norm_le_sqrt_two_mul_norm_complexToRealPi`, and
the realified matrix acts on split coordinates by `TauCeti.complexToRealPi_mulVec`.

## Main results

* `Matrix.linfty_opNorm_realify`: `‖A.realify‖ = ‖A.map fun z ↦ |re z| + |im z|‖`, so
  `‖A.realify‖ = maxᵢ ∑ⱼ (|re (A i j)| + |im (A i j)|)`.
* `Matrix.linfty_opNorm_le_linfty_opNorm_realify`: `‖A‖ ≤ ‖A.realify‖`.
* `Matrix.linfty_opNorm_realify_le_sqrt_two_mul`: `‖A.realify‖ ≤ √2 * ‖A‖`.
-/

public section

open scoped Matrix Matrix.Norms.Operator

namespace Matrix

variable {m n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

/-- Each row of `A.realify` has the same entry norm sum as the corresponding row of the real
matrix of entries `|re (A i j)| + |im (A i j)|`, for either block of rows. -/
private theorem sum_nnNorm_realify_apply (A : Matrix m n 𝕜) (p : m ⊕ m) :
    ∑ q, ‖A.realify p q‖₊ =
      ∑ j, ‖|RCLike.re (A (p.elim id id) j)| + |RCLike.im (A (p.elim id id) j)|‖₊ := by
  refine NNReal.eq ?_
  rcases p with i | i <;>
    simp [Fintype.sum_sum_type, Finset.sum_add_distrib, abs_of_nonneg, add_nonneg, add_comm]

variable [Fintype m]

/-- The `∞`-operator norm of a realified matrix is that of the real matrix of entries
`|re (A i j)| + |im (A i j)|`, its largest row sum. -/
theorem linfty_opNNNorm_realify (A : Matrix m n 𝕜) :
    ‖A.realify‖₊ = ‖A.map fun z ↦ |RCLike.re z| + |RCLike.im z|‖₊ := by
  rw [linfty_opNNNorm_def, linfty_opNNNorm_def, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  simp only [sum_nnNorm_realify_apply, Sum.elim_inl, Sum.elim_inr, id, sup_idem, map_apply]

/-- The `∞`-operator norm of a realified matrix is that of the real matrix of entries
`|re (A i j)| + |im (A i j)|`: `‖A.realify‖ = maxᵢ ∑ⱼ (|re (A i j)| + |im (A i j)|)`. -/
theorem linfty_opNorm_realify (A : Matrix m n 𝕜) :
    ‖A.realify‖ = ‖A.map fun z ↦ |RCLike.re z| + |RCLike.im z|‖ :=
  congr($(linfty_opNNNorm_realify A))

/-- Realification does not decrease the `∞`-operator norm. -/
theorem linfty_opNorm_le_linfty_opNorm_realify (A : Matrix m n 𝕜) : ‖A‖ ≤ ‖A.realify‖ := by
  rw [linfty_opNorm_realify]
  refine linfty_opNorm_le_of_sum_norm_le (norm_nonneg _) fun i ↦
    (Finset.sum_le_sum fun j _ ↦ ?_).trans (sum_norm_le_linfty_opNorm _ i)
  rw [map_apply, Real.norm_of_nonneg (by positivity)]
  exact RCLike.norm_le_abs_re_add_abs_im (A i j)

/-- Realification increases the `∞`-operator norm by at most a factor `√2`. -/
theorem linfty_opNorm_realify_le_sqrt_two_mul (A : Matrix m n 𝕜) :
    ‖A.realify‖ ≤ √2 * ‖A‖ := by
  rw [linfty_opNorm_realify]
  refine linfty_opNorm_le_of_sum_norm_le (by positivity) fun i ↦ ?_
  calc
    ∑ j, ‖(A.map fun z ↦ |RCLike.re z| + |RCLike.im z|) i j‖ ≤ ∑ j, √2 * ‖A i j‖ :=
      Finset.sum_le_sum fun j _ ↦ by
        rw [map_apply, Real.norm_of_nonneg (by positivity)]
        exact RCLike.abs_re_add_abs_im_le_sqrt_two_mul_norm (A i j)
    _ = √2 * ∑ j, ‖A i j‖ := (Finset.mul_sum ..).symm
    _ ≤ √2 * ‖A‖ := by gcongr; exact sum_norm_le_linfty_opNorm A i

end Matrix
