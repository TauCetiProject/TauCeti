/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.FromBlocks

/-!
# The Gram determinant of a subframe and its image

Let `J` be a hermitian matrix and `F`, `G` two lists of `m` vectors, given as the columns of
matrices. Take the Gram matrix for `J` of the list `F` followed by `G`, and subtract the Gram matrix
`Fᴴ J F` from the first diagonal block. Whatever is subtracted from the second, the determinant is
`(-1)^m det C star (det C)` for `C = Fᴴ J G`
(`Matrix.det_conjTranspose_fromCols_mul_mul_fromCols_sub_fromBlocks`).

For the split form of `diag(1_κ, -N)` and a list `F` of distinct vectors of the frame
`(e₀, …, e_{ϱ-1}, z)`, the Gram matrix of `F` has the single entry `-N` at `z`, and for `G = γ F`
the matrix `C` is the corresponding square block of `frameGram (middleGram N) γ`. Adding `N` at
the two entries of `z` and `γ z` makes the Gram determinant of the two lists `(-1)^m δ star δ`,
`δ` the minor of the frame products of `F`. This is the Gram determinant of the isotropic lists
`(e_a, z + z')` and `(γ e_a, γ z + z'')`, for vectors `z'`, `z''` of norm `N` orthogonal to
everything else, used for the lattice of a link in the count of the remaining terms of the second
moment.

## Main results

* `Matrix.det_gram_besselFrame_fromCols_add_diagonal`: the case of a list of frame vectors and its
  image under any `γ`, for the split form of `diag(1_κ, -N)`, with `N` added at `z` and `γ z`.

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

open Matrix TauCeti

namespace Matrix

variable {R : Type*} [CommRing R] [StarRing R]

/-- **The Gram determinant of a list of frame vectors and its image.** For the split form `J` of
`diag(1_κ, -N)` with `N` self-adjoint and any matrix `γ`, let `ι` pick `m` distinct vectors of the
frame `(e₀, …, e_{ϱ-1}, z)`, and let `F` be the matrix of these vectors. The Gram matrix of the
columns of `F` followed by those of `γ F`, with `N` added at the diagonal entries of `z` and
`γ z`, has determinant `(-1)^m δ star δ`, where `δ` is the minor of `frameGram (middleGram N) γ`
on the rows and columns `ι`. -/
theorem det_gram_besselFrame_fromCols_add_diagonal {ϱ : ℕ} {κ : Type*} [Fintype κ]
    [DecidableEq κ] {N : R} (hN : star N = N)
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
  set J := splitGram ϱ (middleGram (κ := κ) N)
  have hJ : Jᴴ = J := isHermitian_hyperbolicGram (isHermitian_middleGram hN)
  have hF (A : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) :
      Fᴴ * J * (A * F) = (frameGram (middleGram N) A).submatrix ι ι := by
    ext a b
    simp [F, J, Matrix.mul_apply, Matrix.one_apply]
  have hD : Fᴴ * J * F = -D := by
    have h1 := hF 1
    rw [Matrix.one_mul] at h1
    rw [h1, frameGram_one]
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases ha : ι a = Fin.last ϱ
      · simp [D, ha]
      · simp only [submatrix_apply, Matrix.single_apply, and_self, D, Matrix.neg_apply,
          diagonal_apply_eq, ha, ite_false, neg_zero, ite_eq_right_iff]
        exact fun h ↦ absurd h.symm ha
    · simp only [submatrix_apply, Matrix.single_apply, D, Matrix.neg_apply, diagonal_apply_ne _ hab,
        neg_zero, ite_eq_right_iff, and_imp]
      exact fun h h' ↦ absurd (hι (h.symm.trans h')) hab
  have h := det_conjTranspose_fromCols_mul_mul_fromCols_sub_fromBlocks hJ F (γ * F) (-D)
  rwa [hF, hD, sub_eq_add_neg, fromBlocks_neg, neg_neg, neg_zero] at h

end Matrix
