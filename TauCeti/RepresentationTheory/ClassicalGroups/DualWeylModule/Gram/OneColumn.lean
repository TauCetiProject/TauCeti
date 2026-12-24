/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Poly
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Evaluation
public import Mathlib.Analysis.RCLike.Basic
import TauCeti.Analysis.Matrix.Determinant.FixedColumns
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.ShortEvaluation

/-!
# Determinants with fixed columns as vectors of a one-column weight

Let `μ` be a Young diagram with one column, of height `h ≤ n`. The Gram polynomial of the
evaluation vector `ev_y` of an `N × n` matrix `y` is the Weyl kernel `x ↦ K(x, y)`
(`eval_gramPoly_evalVector`), which for one column is the leading `h × h` minor of `yᵀ x`, and the
squared norm of `ev_y` for the invariant form is `K(conj y, y)`. A determinant
`det ((0; X) | Z)` with fixed columns `Z`, as a function of the first `h` columns `X` of `x`, is a
constant multiple of such a minor
(`Matrix.exists_det_fromCols_fromRows_zero_submatrix_eq_mul_det_and_norm_sq_le`). So it is the Gram
polynomial of a vector of weight `μ` whose squared norm is at most Hadamard's bound, the product of
the squared column norms of `Z`. This is the single-determinant case of the bounds on the
coordinates of products of determinants.

## Main results

* `TauCeti.DualWeylModule.weylKernel_of_rowLen_zero_eq_one`: the Weyl kernel of one column.
* `TauCeti.DualWeylModule.exists_eval_gramPoly_eq_det_and_le`: a determinant with fixed columns as
  the Gram polynomial of a vector of weight `μ`, with Hadamard's bound.

## Provenance

Adapted from `New.exists_toPoly_eq_det_and_weylNormSq_le` in
`src/New/OneLift/ComparisonOperator/LineCoordinates.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
which descends from https://github.com/lsernau/grh-lean (Copyright 2026 Anthropic, PBC). There the
vector lives in the Fock space of all places; here it is a coordinate vector for the Gram matrix of
one diagram.
-/

public section

open MvPolynomial Matrix Finset

namespace TauCeti.DualWeylModule

variable {N n : ℕ} {μ : YoungDiagram}

/-- For a diagram with one column, the Weyl kernel is the leading minor of `yᵀ * x` of the size
of the column. -/
theorem weylKernel_of_rowLen_zero_eq_one {R : Type*} [CommRing R] (hμ : μ.colLen 0 ≤ n)
    (hrow : μ.rowLen 0 = 1) (x y : Matrix (Fin N) (Fin n) R) :
    weylKernel μ hμ x y = ((yᵀ * x).submatrix (Fin.castLE hμ) (Fin.castLE hμ)).det := by
  rw [weylKernel_def,
    Fintype.prod_eq_single ⟨0, by omega⟩ fun j hj ↦ absurd (Fin.ext (by omega)) hj]

/-- **A determinant with fixed columns is a vector of a one-column weight, with Hadamard's
bound.** Let `μ` have one column, of height `h ≤ n`, `Z` a matrix of fixed columns indexed by
`c` with rows `b ⊕ Fin N`, and `e : b ⊕ Fin N ≃ Fin h ⊕ c` an ordering of the columns. The
determinant of `((0; X) | Z)`, with `X` the first `h` columns of an `N × n` matrix `x` and the
columns ordered by `e`, is the Gram polynomial of a vector `ξ` whose squared norm for the
invariant form is at most the product of the squared column norms of `Z`. -/
theorem exists_eval_gramPoly_eq_det_and_le {𝕜 : Type*} [RCLike 𝕜] {b c : Type*}
    [Fintype b] [DecidableEq b] [Fintype c] (hμ : μ.colLen 0 ≤ n) (hrow : μ.rowLen 0 = 1)
    (e : b ⊕ Fin N ≃ Fin (μ.colLen 0) ⊕ c) (Z : Matrix (b ⊕ Fin N) c 𝕜) :
    ∃ ξ : BoundedSSYT N μ → 𝕜,
      (∀ x : Matrix (Fin N) (Fin n) 𝕜, eval (fun p ↦ x p.1 p.2) (gramPoly 𝕜 N μ hμ ξ) =
        ((fromCols (fromRows 0 (x.submatrix id (Fin.castLE hμ))) Z).submatrix id e).det) ∧
      RCLike.re (star ξ ⬝ᵥ gramMatrix 𝕜 N μ *ᵥ ξ) ≤ ∏ j, ∑ i, ‖Z i j‖ ^ 2 := by
  obtain ⟨d, A, hA, hdet, hd⟩ :=
    exists_det_fromCols_fromRows_zero_submatrix_eq_mul_det_and_norm_sq_le e Z
  -- The rows of `A`, padded by zero to `n` columns, give the evaluation vector.
  let y : Matrix (Fin N) (Fin n) 𝕜 := fun u k ↦
    if hk : (k : ℕ) < μ.colLen 0 then A ⟨k, hk⟩ u else 0
  have hy (x : Matrix (Fin N) (Fin n) 𝕜) :
      (yᵀ * x).submatrix (Fin.castLE hμ) (Fin.castLE hμ) = A * x.submatrix id (Fin.castLE hμ) := by
    ext i k
    rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [transpose_apply]
    simp [y, i.isLt]
  have hconj : (y.map (starRingEnd 𝕜)).submatrix id (Fin.castLE hμ) = Aᴴ := by
    ext u k
    rw [submatrix_apply, Matrix.map_apply, conjTranspose_apply]
    simp [y, k.isLt]
  refine ⟨d • evalVector μ hμ y, fun x ↦ ?_, ?_⟩
  · rw [map_smul, smul_eval, eval_gramPoly_evalVector, weylKernel_of_rowLen_zero_eq_one hμ hrow, hy,
      hdet]
  · rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
      star_evalVector_dotProduct_gramMatrix_mulVec_eq_weylKernel,
      weylKernel_of_rowLen_zero_eq_one hμ hrow, hy,
      hconj, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have h_norm : star d * d = ((‖d‖ ^ 2 : ℝ) : 𝕜) := by
      rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
    rw [h_norm, RCLike.re_ofReal_mul]
    exact (mul_le_of_le_one_right (by positivity) hA).trans hd

end TauCeti.DualWeylModule
