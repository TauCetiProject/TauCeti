/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.FrameGram

/-!
# The Gram determinant of a subframe and its image

For the split form of `diag(1_κ, -N)` and a list `F` of distinct vectors of the frame
`(e₀, …, e_{ϱ-1}, z)`, the Gram matrix of `F` has the single entry `-N` at `z`, and for any
matrix `γ` the products of `F` with `γ F` are the corresponding square block of
`frameGram (middleGram N) γ` (`Matrix.frameColumns_submatrix_gram`).
Adding `N` at the two entries of `z` and `γ z` makes the Gram determinant of the two lists
`(-1)^m δ star δ`, `δ` the minor of the frame products of `F`
(`Matrix.det_conjTranspose_fromCols_mul_mul_fromCols_sub_fromBlocks`). When `γ` preserves the
split form, this is the Gram determinant of the isotropic lists `(e_a, z + z')` and
`(γ e_a, γ z + z'')`, for vectors `z'`, `z''` of norm `N` orthogonal to everything else, used for
the lattice of a link in the count of the remaining terms of the second moment.

## Main results

* `TauCeti.det_conjTranspose_fromCols_mul_splitGram_mul_fromCols_add_fromBlocks`: the case of a
  list of frame vectors and its image under any `γ`, for the split form of `diag(1_κ, -N)`, with
  `N` added at `z` and `γ z`.

## References

Adapted from `New.Filling.abs_norm_det_gram_eq_abs_norm_subframeMinor_sq` in
`src/New/Spanning/RemainingTerms/OrthogonalLifts.lean` of leanprover-community/riemann-hypothesis
at `bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). There the list
is the subframe `(e_a, z)`, `a < j`, of a term in the unitary group, and the statement is about the
absolute norm to `ℚ` of the determinant; here the list is any list of distinct frame vectors, `γ`
any matrix, and the statement is the determinant itself.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R]

/-- **The Gram determinant of a list of frame vectors and its image.** For the split form `J` of
`diag(1_κ, -N)` with `N` self-adjoint and any matrix `γ`, let `ι` pick `m` distinct vectors of the
frame `(e₀, …, e_{ϱ-1}, z)`, and let `F` be the matrix of these vectors. The Gram matrix of the
columns of `F` followed by those of `γ F`, with `N` added at the diagonal entries of `z` and
`γ z`, has determinant `(-1)^m δ star δ`, where `δ` is the minor of `frameGram (middleGram N) γ`
on the rows and columns `ι`. -/
theorem det_conjTranspose_fromCols_mul_splitGram_mul_fromCols_add_fromBlocks {ϱ : ℕ} {κ : Type*}
    [Fintype κ] [DecidableEq κ] {N : R} (hN : star N = N)
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
    {μ : Type*} [Fintype μ] [DecidableEq μ] {ι : μ → Fin (ϱ + 1)} (hι : Function.Injective ι) :
    let F : Matrix (BesselIndex ϱ κ) μ R :=
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id (besselFrame ∘ ι)
    let D : Matrix μ μ R := diagonal fun a ↦ if ι a = Fin.last ϱ then N else 0
    ((fromCols F (γ * F))ᴴ * splitGram ϱ (middleGram N) * fromCols F (γ * F) +
        fromBlocks D 0 0 D).det =
      (-1) ^ Fintype.card μ * ((frameGram (middleGram N) γ).submatrix ι ι).det *
        star ((frameGram (middleGram N) γ).submatrix ι ι).det := by
  intro F D
  have hD : Fᴴ * splitGram ϱ (middleGram N) * F = -D := by
    have h1 := frameColumns_submatrix_gram (middleGram (κ := κ) N) 1 ι
    rw [Matrix.one_mul] at h1
    rw [h1, frameGram_one, middleGram_inr_inr]
    ext a b
    rw [submatrix_apply, Matrix.neg_apply, Matrix.single_apply]
    rcases eq_or_ne a b with rfl | hab
    · rw [show D a a = if ι a = Fin.last ϱ then N else 0 from diagonal_apply_eq _ a]
      by_cases ha : ι a = Fin.last ϱ
      · rw [ite_eq_left ⟨ha.symm, ha.symm⟩, ite_eq_left ha]
      · rw [ite_eq_right fun h ↦ ha h.1.symm, ite_eq_right ha, neg_zero]
    · rw [show D a b = 0 from diagonal_apply_ne _ hab, neg_zero,
        ite_eq_right fun h ↦ hab (hι (h.1.symm.trans h.2))]
  have h := det_conjTranspose_fromCols_mul_mul_fromCols_sub_fromBlocks
    (isHermitian_hyperbolicGram (isHermitian_middleGram hN)) F (γ * F) (-D)
  rwa [frameColumns_submatrix_gram, hD, sub_eq_add_neg, fromBlocks_neg,
    neg_neg, neg_zero] at h

end TauCeti
