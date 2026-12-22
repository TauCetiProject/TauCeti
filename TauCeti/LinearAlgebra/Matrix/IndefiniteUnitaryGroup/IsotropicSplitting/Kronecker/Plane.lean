/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Composition
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Kronecker.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Kronecker.Target

/-!
# Isotropic splittings of spaces of maps over a hyperbolic plane

Let `D = (k, l, ι)` split a hermitian Gram matrix `A` on `n` over `A₀` on `n₀` along `p`, and
`D' = (k', l', ι')` split `B` on `m` over `B₀` on `m₀` along `q`. The maps from `A` to `B` are the
`m × n` matrices, with the Gram matrix `B ⊗ (A⁻¹)ᵀ`
(`TauCeti.IsotropicSplitting.kroneckerSource`, `TauCeti.IsotropicSplitting.kroneckerTarget`). The
maps `k' ξ kCoord` and `l' ξ lCoord`, for `q × p` matrices `ξ`, span `q × p` hyperbolic planes,
whose orthogonal complement in the span of the remaining frame vectors is the space of maps from
`A₀` to `B₀`.

* `TauCeti.IsotropicSplitting.kroneckerPlane`: the splitting of `B ⊗ (A⁻¹)ᵀ` over the orthogonal
  sum `(0 1; 1 0) ⊕ (B₀ ⊗ (A₀⁻¹)ᵀ)` of these planes and the maps from `A₀` to `B₀`, with core
  embedding `(k' ⊗ kCoordᵀ, l' ⊗ lCoordᵀ, ι' ⊗ ιCoordᵀ)`.

## Main results

* `TauCeti.IsotropicSplitting.kroneckerPlane_ι_mul_removePlanes_l`,
  `TauCeti.IsotropicSplitting.kroneckerPlane_ι_mul_removePlanes_k`,
  `TauCeti.IsotropicSplitting.kroneckerPlane_ι_mul_removePlanes_ι`: followed by the splitting that
  removes the planes, the frames are `k' ⊗ kCoordᵀ` and `l' ⊗ lCoordᵀ` and the core embedding is
  `ι' ⊗ ιCoordᵀ`.
* In `TauCeti.IsotropicSplitting`,
  `kroneckerSource_comp_kroneckerTarget_k_gram_kroneckerPlane_comp_removePlanes_k_eq_zero`,
  `kroneckerTarget_comp_kroneckerSource_k_gram_kroneckerPlane_comp_swap_removePlanes_k_eq_zero`:
  with the planes removed with `k` the second copy, the frame `k` is orthogonal to the frame `k`
  of the splitting by `D` followed by `D'`; with `k` the first copy, to the frame `k` of the
  splitting by `D'` followed by `D`. The core embeddings of all four composites are
  `ι' ⊗ ιCoordᵀ`.

## References

Ported from `New.Exchange.planeSplitting` and the frame computations of
`New.Exchange.lineTerm_eq_comp_zeroTerm` in `src/Lib/SiegelWeil/Tower/LineTerms.lean` of the
community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean), where they are stated for one line in each
space (`p = q = Unit`) and hermitian spaces with adelic frames over a CM field. Here they are stated
for frames of any rank and Gram matrices over a commutative ring with involution.
-/

public section

noncomputable section

open Matrix LieAlgebra.Orthogonal
open scoped Kronecker

namespace TauCeti

namespace IsotropicSplitting

variable {R : Type*} [CommRing R] [StarRing R]
  {n n₀ m m₀ p q : Type*} [Fintype n] [Fintype n₀] [Fintype m] [Fintype m₀] [Fintype p]
  [Fintype q] [DecidableEq n] [DecidableEq n₀] [DecidableEq m₀] [DecidableEq p]
  [DecidableEq q] {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R} {B : Matrix m m R}
  {B₀ : Matrix m₀ m₀ R} (D : IsotropicSplitting A A₀ p) (D' : IsotropicSplitting B B₀ q)

/-- The **splitting of the maps from `A` to `B` over the plane** of a splitting `D` of `A` along
`p` and a splitting `D'` of `B` along `q`: the splitting of `B ⊗ (A⁻¹)ᵀ` over the orthogonal sum
`(0 1; 1 0) ⊕ (B₀ ⊗ (A₀⁻¹)ᵀ)` of the `q × p` hyperbolic planes spanned by the maps `k' ξ kCoord`
and `l' ξ lCoord` and of the maps from `A₀` to `B₀`, along `(q × n₀ ⊕ q × p) ⊕ m₀ × p`. Its frame
`k` consists of the maps `k' ξ ιᴴ A`, `k' ξ lCoord` and `ι' B₀⁻¹ η lCoord`, its frame `l` of the
maps `l' ξ ιCoord`, `l' ξ kCoord` and `ι' η kCoord`, and its core embedding is
`(k' ⊗ kCoordᵀ, l' ⊗ lCoordᵀ, ι' ⊗ ιCoordᵀ)`. -/
def kroneckerPlane :
    IsotropicSplitting (B ⊗ₖ A⁻¹ᵀ) (fromBlocks (JD (q × p) R) 0 0 (B₀ ⊗ₖ A₀⁻¹ᵀ))
      ((q × n₀ ⊕ q × p) ⊕ m₀ × p) where
  k := fromCols (fromCols (D'.k ⊗ₖ (D.ιᴴ * A)ᵀ) (D'.k ⊗ₖ D.lCoordᵀ)) ((D'.ι * B₀⁻¹) ⊗ₖ D.lCoordᵀ)
  l := fromCols (fromCols (D'.l ⊗ₖ D.ιCoordᵀ) (D'.l ⊗ₖ D.kCoordᵀ)) (D'.ι ⊗ₖ D.kCoordᵀ)
  ι := fromCols (fromCols (D'.k ⊗ₖ D.kCoordᵀ) (D'.l ⊗ₖ D.lCoordᵀ)) (D'.ι ⊗ₖ D.ιCoordᵀ)
  isHermitian := D'.isHermitian.kronecker D.isHermitian.inv.transpose
  isUnit_core := by
    rw [isUnit_fromBlocks_zero₂₁]
    exact ⟨isUnit_JD, Matrix.IsUnit.kronecker D'.isUnit_core
      ((isUnit_transpose _).mpr (isUnit_nonsing_inv_iff.mpr D.isUnit_core))⟩
  gram_kk := by
    simp only [lCoord_def, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromRows_mul, mul_fromCols,
      conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit]
    simp [Matrix.mul_assoc, conjTranspose_nonsing_inv, D'.isHermitian_core.eq,
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp D'.isUnit_core)]
  gram_ll := by
    simp only [kCoord_def, ιCoord_def, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromRows_mul, mul_fromCols,
      conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit]
    simp [Matrix.mul_assoc, conjTranspose_nonsing_inv, D.isHermitian_core.eq,
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp D.isUnit_core)]
  gram_lk := by
    simp only [kCoord_def, lCoord_def, ιCoord_def, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromRows_mul, mul_fromCols,
      conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit]
    ext ((_ | _) | _) ((_ | _) | _) <;>
      simp [Matrix.mul_assoc, conjTranspose_nonsing_inv, D.isHermitian_core.eq,
        mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp D.isUnit_core),
        mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp D'.isUnit_core), Matrix.one_apply]
  gram_ιι := by
    simp only [kCoord_def, lCoord_def, ιCoord_def, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromRows_mul, mul_fromCols,
      conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit]
    ext ((_ | _) | _) ((_ | _) | _) <;>
      simp [Matrix.mul_assoc, conjTranspose_nonsing_inv, D.isHermitian_core.eq,
        nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp D.isUnit_core), JD]
  gram_ιk := by
    simp only [kCoord_def, lCoord_def, ιCoord_def, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromRows_mul, mul_fromCols,
      conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit]
    simp [Matrix.mul_assoc, conjTranspose_nonsing_inv, D.isHermitian_core.eq,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp D.isUnit_core),
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp D'.isUnit_core)]
  gram_ιl := by
    simp only [kCoord_def, lCoord_def, ιCoord_def, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromRows_mul, mul_fromCols,
      conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit]
    simp [Matrix.mul_assoc, conjTranspose_nonsing_inv, D.isHermitian_core.eq,
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp D.isUnit_core)]
  card_eq := by
    simp only [Fintype.card_prod, Fintype.card_sum, D.card_eq, D'.card_eq]
    ring

section KroneckerPlane

/-- The frame `k` of the splitting over the plane. -/
@[simp]
theorem kroneckerPlane_k : (D.kroneckerPlane D').k =
    fromCols (fromCols (D'.k ⊗ₖ (D.ιᴴ * A)ᵀ) (D'.k ⊗ₖ D.lCoordᵀ)) ((D'.ι * B₀⁻¹) ⊗ₖ D.lCoordᵀ) :=
  (rfl)

/-- The frame `l` of the splitting over the plane. -/
@[simp]
theorem kroneckerPlane_l : (D.kroneckerPlane D').l =
    fromCols (fromCols (D'.l ⊗ₖ D.ιCoordᵀ) (D'.l ⊗ₖ D.kCoordᵀ)) (D'.ι ⊗ₖ D.kCoordᵀ) :=
  (rfl)

/-- The core embedding of the splitting over the plane. -/
@[simp]
theorem kroneckerPlane_ι : (D.kroneckerPlane D').ι =
    fromCols (fromCols (D'.k ⊗ₖ D.kCoordᵀ) (D'.l ⊗ₖ D.lCoordᵀ)) (D'.ι ⊗ₖ D.ιCoordᵀ) :=
  (rfl)

/-- Followed by the splitting that removes the planes, the frame `l` is `k' ⊗ kCoordᵀ`. -/
theorem kroneckerPlane_ι_mul_removePlanes_l :
    (D.kroneckerPlane D').ι * (removePlanes (q × p)
      (D'.kroneckerTarget D.isHermitian_core D.isUnit_core).isHermitian_core
      (D'.kroneckerTarget D.isHermitian_core D.isUnit_core).isUnit_core).l = D'.k ⊗ₖ D.kCoordᵀ := by
  simp [fromCols_mul_fromRows]

/-- Followed by the splitting that removes the planes, the frame `k` is `l' ⊗ lCoordᵀ`. -/
theorem kroneckerPlane_ι_mul_removePlanes_k :
    (D.kroneckerPlane D').ι * (removePlanes (q × p)
      (D'.kroneckerTarget D.isHermitian_core D.isUnit_core).isHermitian_core
      (D'.kroneckerTarget D.isHermitian_core D.isUnit_core).isUnit_core).k = D'.l ⊗ₖ D.lCoordᵀ := by
  simp [fromCols_mul_fromRows]

/-- Followed by the splitting that removes the planes, the core embedding is `ι' ⊗ ιCoordᵀ`. -/
theorem kroneckerPlane_ι_mul_removePlanes_ι :
    (D.kroneckerPlane D').ι * (removePlanes (q × p)
      (D'.kroneckerTarget D.isHermitian_core D.isUnit_core).isHermitian_core
      (D'.kroneckerTarget D.isHermitian_core D.isUnit_core).isUnit_core).ι = D'.ι ⊗ₖ D.ιCoordᵀ := by
  simp [fromCols_mul_fromRows]

variable [DecidableEq m]

/-- The splitting of the maps out of `A` by `D` followed by the splitting of their targets by
`D'` has core embedding `ι' ⊗ ιCoordᵀ`. -/
theorem kroneckerSource_comp_kroneckerTarget_ι :
    ((D.kroneckerSource D'.isHermitian D'.isUnit).comp
      (D'.kroneckerTarget D.isHermitian_core D.isUnit_core)).ι = D'.ι ⊗ₖ D.ιCoordᵀ := by
  simp [← mul_kronecker_mul]

omit [DecidableEq m] in
/-- The splitting of the maps into `B` by `D'` followed by the splitting of their sources by `D`
has core embedding `ι' ⊗ ιCoordᵀ`. -/
theorem kroneckerTarget_comp_kroneckerSource_ι :
    ((D'.kroneckerTarget D.isHermitian D.isUnit).comp
      (D.kroneckerSource D'.isHermitian_core D'.isUnit_core)).ι = D'.ι ⊗ₖ D.ιCoordᵀ := by
  simp [← mul_kronecker_mul]

/-- The frame `k` of the splitting over the plane followed by the splitting that removes the
planes is orthogonal to the frame `k` of the splitting by `D` followed by `D'`. -/
theorem kroneckerSource_comp_kroneckerTarget_k_gram_kroneckerPlane_comp_removePlanes_k_eq_zero :
    ((D.kroneckerSource D'.isHermitian D'.isUnit).comp
        (D'.kroneckerTarget D.isHermitian_core D.isUnit_core)).kᴴ * (B ⊗ₖ A⁻¹ᵀ) *
      ((D.kroneckerPlane D').comp (removePlanes (q × p)
        (D'.kroneckerTarget D.isHermitian_core D.isUnit_core).isHermitian_core
        (D'.kroneckerTarget D.isHermitian_core D.isUnit_core).isUnit_core)).k = 0 := by
  have h₁ : D.ιCoordᵀ * A₀ᵀ = (D.ιᴴ * A)ᵀ := by
    rw [← transpose_mul, D.conjTranspose_ι_mul]
  simp only [comp_k, kroneckerSource_k, kroneckerSource_ι, kroneckerTarget_k, kroneckerPlane_k,
    kroneckerPlane_ι, removePlanes_k, fromCols_mul_fromRows, Matrix.mul_zero, Matrix.mul_one,
    add_zero, zero_add, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, h₁]
  simp only [lCoord_def, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul,
    mul_fromCols, conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit]
  simp [Matrix.mul_assoc, D'.isHermitian.eq, conjTranspose_nonsing_inv,
    nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp D'.isUnit)]

omit [DecidableEq m] in
/-- The frame `k` of the splitting over the plane followed by the splitting that removes the
planes with its frames exchanged is orthogonal to the frame `k` of the splitting by `D'` followed
by `D`. -/
theorem
    kroneckerTarget_comp_kroneckerSource_k_gram_kroneckerPlane_comp_swap_removePlanes_k_eq_zero :
    ((D'.kroneckerTarget D.isHermitian D.isUnit).comp
        (D.kroneckerSource D'.isHermitian_core D'.isUnit_core)).kᴴ * (B ⊗ₖ A⁻¹ᵀ) *
      ((D.kroneckerPlane D').comp (removePlanes (q × p)
        (D'.kroneckerTarget D.isHermitian_core D.isUnit_core).isHermitian_core
        (D'.kroneckerTarget D.isHermitian_core D.isUnit_core).isUnit_core).swap).k = 0 := by
  have h₁ : (D'.ι ⊗ₖ (1 : Matrix n n R)) * (B₀⁻¹ ⊗ₖ D.lCoordᵀ) = (D'.ι * B₀⁻¹) ⊗ₖ D.lCoordᵀ := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have h₂ : Aᵀ = ((1 : Matrix n n R) * A)ᵀ := by rw [Matrix.one_mul]
  simp only [comp_k, kroneckerSource_k, kroneckerTarget_k, kroneckerTarget_ι, kroneckerPlane_k,
    kroneckerPlane_ι, removePlanes_l, swap_k, fromCols_mul_fromRows, Matrix.mul_zero,
    Matrix.mul_one, add_zero, h₁]
  -- Pad `Aᵀ` to `(1 * A)ᵀ`, the shape `(U * A)ᵀ` of the Kronecker factors in
  -- `conjTranspose_kronecker_mul_kronecker_mul_kronecker`.
  rw [h₂]
  simp only [lCoord_def, kCoord_def, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul,
    mul_fromCols, conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit]
  simp [Matrix.mul_assoc, D'.isHermitian_core.eq, conjTranspose_nonsing_inv]

end KroneckerPlane

end IsotropicSplitting

end TauCeti
