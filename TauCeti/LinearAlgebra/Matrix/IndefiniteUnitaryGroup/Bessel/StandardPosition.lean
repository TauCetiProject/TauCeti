/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FramePerp
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Position.Witt
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# The standard position in the split unitary group

Let `J` be the split form `TauCeti.splitGram ϱ (TauCeti.middleGram 1)` on the basis
`e₀, …, e_{ϱ-1}, x_i (i ∈ κ), z, e*₀, …, e*_{ϱ-1}`: `ϱ` hyperbolic planes, the identity form on
`X₀` (spanned by the `x_i`) and a line of norm `-1`. The standard frame `e₀, …, e_{ϱ-1}, z`
(`TauCeti.besselFrameMatrix`) and the standard inclusion of `X₀`
(`TauCeti.besselInclusionMatrix`) form a position of `U(κ)` in `U(J)`
(`TauCeti.isUnitaryPosition_besselFrameMatrix`). Over a field whose involution is not the
identity, Witt's theorem for positions then carries every position of `U(κ)` in `U(J)` whose last
vector has norm `-1` to this standard one by an element of `U(J)`
(`TauCeti.IsUnitaryPosition.exists_mul_eq_besselFrameMatrix`).

Applied to a stationary position, this constructs the candidate point for a large Bessel period;
that the period is large there needs further estimates, not part of this file.

Adapted from the first half of
`New.DiscreteSeries.IsPosition.exists_mul_eq_frameCols_and_besselLength_le` in
`grh/src/New/Spanning/Bessel/LargeFunction.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), where the position is given in sign coordinates.
-/

public section

open Matrix

namespace TauCeti

section InclusionMatrix

variable {K : Type*} [Zero K] [One K] {ϱ : ℕ} {κ : Type*} [DecidableEq κ]

/-- The matrix whose columns are the basis vectors `x_i` of `X₀`: the standard inclusion of
`X₀ = K^κ` in the split space. -/
def besselInclusionMatrix : Matrix (BesselIndex ϱ κ) κ K :=
  (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix (Equiv.refl _)
    fun i ↦ Sum.inr (Sum.inl (Sum.inl i))

/-- The column of the inclusion matrix at `i` is the coordinate vector at `x_i`. -/
@[simp] theorem besselInclusionMatrix_apply (a : BesselIndex ϱ κ) (i : κ) :
    besselInclusionMatrix (K := K) a i = if a = Sum.inr (Sum.inl (Sum.inl i)) then 1 else 0 := by
  simp [besselInclusionMatrix, Matrix.one_apply]

end InclusionMatrix

variable {K : Type*} [Field K] [StarRing K] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [StarRing K] [Fintype κ] in
/-- `besselFrameMatrix` is the frame matrix `E` of `besselFrame_selfGram`. -/
private theorem besselFrameMatrix_eq_submatrix :
    (besselFrameMatrix : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) K) =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix (Equiv.refl _) besselFrame := by
  ext i j
  simp [Matrix.one_apply]

variable (K ϱ κ) in
/-- The standard frame `e₀, …, e_{ϱ-1}, z` and the standard inclusion of `X₀` form a position of
`U(κ)` in the unitary group of the split form `splitGram ϱ (middleGram 1)`. -/
theorem isUnitaryPosition_besselFrameMatrix :
    IsUnitaryPosition (splitGram ϱ (middleGram (κ := κ) (1 : K))) (1 : Matrix κ κ K) ϱ
      besselFrameMatrix besselInclusionMatrix where
  card_eq := by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; ring
  linearIndependent := by
    rw [besselFrameMatrix_eq_submatrix]
    exact Matrix.mulVec_injective_iff.mp
      (Matrix.mulVec_submatrix_one_injective K ⟨besselFrame, besselFrame_injective⟩)
  gram_eq_zero a b hab := by
    rw [besselFrameMatrix_eq_submatrix, besselFrame_selfGram, single_apply_of_ne]
    tauto
  gram_last := Or.inr <| by
    rw [besselFrameMatrix_eq_submatrix, besselFrame_selfGram]
    simp
  isometry := by
    simp only [besselInclusionMatrix, conjTranspose_submatrix, conjTranspose_one, Equiv.coe_refl,
      Matrix.submatrix_mul_mul_submatrix, Matrix.one_mul, Matrix.mul_one]
    ext i j
    simp [Matrix.one_apply]
  orthogonal := by
    simp only [besselInclusionMatrix, besselFrameMatrix_eq_submatrix, conjTranspose_submatrix,
      conjTranspose_one, Equiv.coe_refl, Matrix.submatrix_mul_mul_submatrix, Matrix.one_mul,
      Matrix.mul_one]
    ext i a
    induction a using Fin.lastCases <;> simp

/-- **Carrying a position to the standard frame.** Over a field whose involution is not the
identity, every position `(v, i₀)` of `U(κ)` in the unitary group of `splitGram ϱ (middleGram 1)`
whose last vector has norm `-1` is carried by some `x` of that unitary group to the standard
position: `x i₀` is the standard inclusion of `X₀` and `x v` is the standard frame
`e₀, …, e_{ϱ-1}, z`. -/
theorem IsUnitaryPosition.exists_mul_eq_besselFrameMatrix (hσ : ∃ z : K, star z ≠ z)
    {v : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) K} {i₀ : Matrix (BesselIndex ϱ κ) κ K}
    (hP : IsUnitaryPosition (splitGram ϱ (middleGram (κ := κ) (1 : K))) 1 ϱ v i₀)
    (h : (vᴴ * splitGram ϱ (middleGram (κ := κ) (1 : K)) * v) (Fin.last ϱ) (Fin.last ϱ) = -1) :
    ∃ x : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : K))),
      ((x : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) * i₀ =
          besselInclusionMatrix ∧
        ((x : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) * v =
          besselFrameMatrix :=
  hP.exists_mul_eq_of_gram_last_eq hσ (isHermitian_splitGram (isHermitian_middleGram (by simp)))
    ((isUnit_iff_isUnit_det _).mp (isUnit_splitGram ϱ (isUnit_middleGram isUnit_one)))
    (mulVec_injective_iff_isUnit.mpr isUnit_one) (isUnitaryPosition_besselFrameMatrix K ϱ κ)
    (by rw [h, besselFrameMatrix_eq_submatrix, besselFrame_selfGram]; simp)

end TauCeti
