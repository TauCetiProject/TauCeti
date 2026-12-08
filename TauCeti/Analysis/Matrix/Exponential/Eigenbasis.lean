/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# The matrix exponential on a basis of eigenvectors

If a square matrix `A` acts on every vector of a basis `b` of `n → 𝔸` by a scalar,
`A *ᵥ b i = d i • b i`, then its exponential acts on `b i` by the exponential of that scalar:
`exp A *ᵥ b i = exp (d i) • b i`. This is how the exponential of a matrix is computed from an
explicit eigenbasis, without first writing the matrix as a conjugate of a diagonal one.

The proof does exactly that conjugation: reindexing `b` by the coordinates `n` makes its
coordinate matrix `P` square and invertible, `A * P = P * diagonal d`, and Mathlib's
`Matrix.exp_conj` and `Matrix.exp_diagonal` give `exp A * P = P * diagonal (exp ∘ d)`.

## Main results

* `Module.Basis.exp_mulVec_eq_exp_smul`: the exponential of a matrix diagonal in a basis acts on
  each basis vector by the exponential of its eigenvalue.
-/

public section

open Matrix

namespace Module.Basis

variable {n ι 𝔸 : Type*} [Fintype n] [DecidableEq n]
  [NormedCommRing 𝔸] [Nontrivial 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]

/-- If a matrix `A` scales each vector `b i` of a basis of `n → 𝔸` by `d i`, then its exponential
scales `b i` by `exp (d i)`. -/
theorem exp_mulVec_eq_exp_smul (b : Basis ι 𝔸 (n → 𝔸)) {A : Matrix n n 𝔸} {d : ι → 𝔸}
    (hA : ∀ i, A *ᵥ b i = d i • b i) (i : ι) :
    NormedSpace.exp A *ᵥ b i = NormedSpace.exp (d i) • b i := by
  -- the coordinate matrix of `b`, reindexed by `n` to make it square
  let e := b.indexEquiv (Pi.basisFun 𝔸 n)
  let P := (Pi.basisFun 𝔸 n).toMatrix (b.reindex e)
  have hPapply (x : n) (j : n) : P x j = b (e.symm j) x := by
    simp [P, toMatrix_apply]
  have hP : IsUnit P.det := by
    have := (Pi.basisFun 𝔸 n).invertibleToMatrix (b.reindex e)
    exact (isUnit_iff_isUnit_det P).mp (isUnit_of_invertible P)
  -- the columns of `M * P` are the images of the basis vectors under `M`
  have hcol (M : Matrix n n 𝔸) (x j : n) : (M * P) x j = (M *ᵥ b (e.symm j)) x := by
    simp only [Matrix.mul_apply, mulVec, dotProduct, hPapply]
  have hAP : A * P = P * diagonal (d ∘ e.symm) := by
    ext x j
    rw [hcol, hA, mul_diagonal, hPapply]
    simp [mul_comm]
  have hexp : NormedSpace.exp A * P = P * diagonal (NormedSpace.exp ∘ d ∘ e.symm) := by
    have hA' : A = P * diagonal (d ∘ e.symm) * P⁻¹ := by
      rw [← hAP, mul_nonsing_inv_cancel_right _ _ hP]
    rw [hA', exp_conj _ _ ((isUnit_iff_isUnit_det P).mpr hP), exp_diagonal,
      nonsing_inv_mul_cancel_right _ _ hP]
    simp [Pi.exp_def, Function.comp_def]
  ext x
  have h := congr_fun₂ hexp x (e i)
  rw [hcol, mul_diagonal, hPapply] at h
  simpa [mul_comm] using h

end Module.Basis
