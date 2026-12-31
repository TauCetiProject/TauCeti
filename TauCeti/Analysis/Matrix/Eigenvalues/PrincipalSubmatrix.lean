/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Eigenvalues.EigenspaceProjection
import TauCeti.LinearAlgebra.Matrix.Charpoly.PrincipalMinor

/-!
# Characteristic polynomial of a principal submatrix

Deleting one row and the corresponding column of a Hermitian matrix gives a principal
minor of `t I - A` that can be computed from the diagonal of the resolvent. For adjacency
matrices this gives the vertex-deleted characteristic polynomial formula.

## References

* D. Cvetković, P. Rowlinson and S. Simić, *Eigenspaces of Graphs*, Encyclopedia of Mathematics
  and its Applications 66, Cambridge University Press (1997), §4.2, (4.2.7)–(4.2.8), pp. 82–83.
-/

public section

namespace Matrix.IsHermitian

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] {A : Matrix ι ι 𝕜}

/-- Off the spectrum, the characteristic polynomial after deleting index `x` equals that
of `A` times the diagonal entry of the spectral expansion of the resolvent at `x`. -/
theorem eval_charpoly_submatrix_ne_eq_mul_sum_eigenspaceProjection (hA : A.IsHermitian)
    (x : ι) {t : 𝕜} (ht : t ∉ spectrum 𝕜 A) :
    (A.submatrix (Subtype.val : {y // y ≠ x} → ι) Subtype.val).charpoly.eval t =
      A.charpoly.eval t * ∑ μ ∈ Finset.univ.image hA.eigenvalues,
        hA.eigenspaceProjection μ x x / (t - μ) := by
  have h := hA.smul_one_sub_mul_sum_eigenspaceProjection ht
  rw [smul_one_eq_diagonal, ← scalar_apply] at h
  rw [eval_charpoly_submatrix_ne_of_mul_eq_one h x]
  simp [Matrix.sum_apply, div_eq_inv_mul]

end Matrix.IsHermitian
