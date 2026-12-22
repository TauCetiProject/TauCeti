/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity

/-!
# Unitary equivalence of matrix Gram factors

Two rectangular matrices with the same row index type have equal column Gram matrices exactly
when one is obtained from the other by left multiplication by a unitary matrix. No rank or
nondegeneracy assumption is required: the unitary extends the isometry between the column
spans and need not be unique on their orthogonal complements.

This identifies the ambiguity in a positive-semidefinite Gram factorization, including
zero-padded factorizations. The proof uses `TauCeti.gram_eq_iff_exists_linearIsometryEquiv`
and Mathlib's `LinearIsometryEquiv.toMatrix_mem_unitaryGroup` to pass from Gram rigidity
of column families to the matrix statement.

The case of a single column is `TauCeti.exists_mem_unitaryGroup_mulVec_eq`: two vectors of the
same length differ by a unitary matrix. In particular every vector `y` is the image of `√r e_k`
for `r = ∑ i, ‖y i‖ ^ 2` and any basis vector `e_k`
(`TauCeti.exists_mem_unitaryGroup_mulVec_single_eq`). The real counterpart, proved with
Householder reflections, is `TauCeti.exists_mem_orthogonalGroup_mulVec_eq_smul_single`.

For the matrix Gram-factorization interpretation, see Horn and Johnson, *Matrix Analysis*,
2nd ed., §7.2.

## Provenance

`TauCeti.exists_mem_unitaryGroup_mulVec_eq` is adapted from `New.exists_unitary_mulVec_eq` in
`src/Lib/DiscreteSeries/Haar/TotalMass.lean` of grh-lean (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic, PBC), stated there for complex vectors and proved with a
Witt-type extension theorem; here it is the one-column case of
`TauCeti.conjTranspose_mul_self_eq_iff_exists_unitary_mul`.
-/

public section

noncomputable section

namespace TauCeti

open Matrix
open scoped InnerProductSpace

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- Two matrices with the same row index type have equal column Gram matrices if and only
if they differ by left multiplication by a unitary matrix. The column index type may be
infinite, and the columns need not span the row space. -/
theorem conjTranspose_mul_self_eq_iff_exists_unitary_mul {A B : Matrix m n 𝕜} :
    Aᴴ * A = Bᴴ * B ↔ ∃ U : Matrix.unitaryGroup m 𝕜, B = (U : Matrix m m 𝕜) * A := by
  constructor
  · intro h
    let a : n → EuclideanSpace 𝕜 m := fun j => WithLp.toLp 2 (fun i => A i j)
    let b : n → EuclideanSpace 𝕜 m := fun j => WithLp.toLp 2 (fun i => B i j)
    have hgram : Matrix.gram 𝕜 a = Matrix.gram 𝕜 b := by
      simpa [a, b, EuclideanSpace.basisFun_repr] using
        (Matrix.gram_eq_conjTranspose_mul (EuclideanSpace.basisFun m 𝕜) a).trans
          (h.trans (Matrix.gram_eq_conjTranspose_mul (EuclideanSpace.basisFun m 𝕜) b).symm)
    obtain ⟨e, he⟩ := gram_eq_iff_exists_linearIsometryEquiv.mp hgram
    let c := (EuclideanSpace.basisFun m 𝕜).toBasis
    refine ⟨⟨e.toMatrix c c, e.toMatrix_mem_unitaryGroup _ _⟩, ?_⟩
    ext i j
    have hj := LinearMap.toMatrix_mulVec_repr c c e.toLinearMap (a j)
    have := congrArg (fun x => x i) hj
    simpa [c, a, b, he j, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this.symm
  · rintro ⟨U, rfl⟩
    have hU : (U : Matrix m m 𝕜)ᴴ * (U : Matrix m m 𝕜) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp U.property
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (U : Matrix m m 𝕜), hU]

/-- Two vectors of the same length differ by a unitary matrix. -/
theorem exists_mem_unitaryGroup_mulVec_eq {x y : m → 𝕜}
    (h : ∑ i, ‖x i‖ ^ 2 = ∑ i, ‖y i‖ ^ 2) : ∃ u ∈ unitaryGroup m 𝕜, u *ᵥ x = y := by
  have h_gram : (replicateCol Unit x)ᴴ * replicateCol Unit x =
      (replicateCol Unit y)ᴴ * replicateCol Unit y := by
    ext
    simp only [conjTranspose_replicateCol, replicateRow_mul_replicateCol_apply, dotProduct,
      Pi.star_apply, RCLike.star_def, RCLike.conj_mul]
    exact_mod_cast congrArg (fun t : ℝ ↦ (t : 𝕜)) h
  obtain ⟨U, hU⟩ := conjTranspose_mul_self_eq_iff_exists_unitary_mul.1 h_gram
  refine ⟨U, U.property, funext fun i ↦ ?_⟩
  simpa [Matrix.mul_apply, mulVec, dotProduct] using (congrFun₂ hU i ()).symm

/-- Every vector `y` is the image under a unitary matrix of `√r e_k`, where `e_k` is any basis
vector and `r = ∑ i, ‖y i‖ ^ 2` is the squared norm of `y`. -/
theorem exists_mem_unitaryGroup_mulVec_single_eq (k : m) (y : m → 𝕜) :
    ∃ u ∈ unitaryGroup m 𝕜, u *ᵥ Pi.single k ((√(∑ i, ‖y i‖ ^ 2) : ℝ) : 𝕜) = y := by
  refine exists_mem_unitaryGroup_mulVec_eq ?_
  rw [Finset.sum_eq_single k (fun i _ hi ↦ by simp [hi]) (by simp)]
  simp [Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖y i‖)]

end TauCeti
