/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.SharedVectors.Basic
public import TauCeti.LinearAlgebra.Matrix.RowPad
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FramePerp
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Shared vectors of a Bessel translate

Let `J` be the split form of `ϱ` hyperbolic planes and a middle block `T`, with frame
`f = (e₀, …, e_{ϱ-1}, z)`, and let norm-one pairs occur for `γ` from `j`
(`TauCeti.BesselNormOnePairOccursFrom`), as they do when `γ` has cell rank `j`
(`TauCeti.BesselHasCellRank.normOnePairOccursFrom`). Let `Z` be the frame Gram matrix of `γ` and
`Y` its first `j` rows completed by rows of `1` (`Matrix.rowPad`), so that `det Y` is the leading
minor `δ_j(γ)` of `Z` (`Matrix.det_rowPad_lt`).

For `b ≥ j` the combination of `γ f` with the coefficients of column `b` of `adj Y`, or of `Y⁻¹`,
lies in the span of `f`: these are the vectors shared by the two frames. Their coordinates along
`e₀, …, e_{ϱ-1}` form `TauCeti.besselSharedVectors`, which does not change when `γ` is multiplied
on the left by an isometry fixing the frame. If `j = ϱ + 1`, the combination for the last column
of `Y⁻¹` has no coordinates along the `e*_a` either. No division is needed: the results hold over
any commutative ring.

## Main definitions and results

* `TauCeti.besselSharedVectors`: the coordinates along `e₀, …, e_{ϱ-1}` of the columns `k ≥ j` of
  `γ f · adj Y`, and `0` in the columns `k < j`; `TauCeti.besselSharedVectors_apply_mem`: its
  entries lie in any subring containing the entries of `frameGram T γ` and the isotropic
  coordinates `γ (.inl a) (besselFrame b)`.
* `TauCeti.BesselNormOnePairOccursFrom.exists_mulVec_eq_mulVec_col_adjugate_rowPad`: for `k ≥ j`,
  column `k` of `γ f · adj Y` is `f w`, where `w` has the entries of column `k` of
  `besselSharedVectors` as its coordinates along `e₀, …, e_{ϱ-1}`.
* `TauCeti.BesselNormOnePairOccursFrom.exists_mulVec_eq_mulVec_col_inv_rowPad`: for `b ≥ j`,
  column `b` of `Y⁻¹` gives a combination of `γ f` in the span of `f`.
* `TauCeti.BesselNormOnePairOccursFrom.besselSharedVectors_mul_of_mem_frameFixingSubgroup`: the
  shared vectors do not change under `γ ↦ u γ` for `u` fixing the frame.
* `TauCeti.BesselNormOnePairOccursFrom.mulVec_col_inv_rowPad_apply_eStar_eq_zero`: for `k ≥ j` or
  `k = z`, the combination of `γ f` with column `k` of `Y⁻¹` has no `e*`-coordinates.
* `TauCeti.sub_mul_adjugate_rowPad_apply_eq_zero`: equal frame Gram matrices and equal shared
  vectors give the hypothesis `h_shared` of
  `Matrix.exists_besselEichler_zero_mul_submatrix_besselFrame_eq` (`Bessel/Frame/Move.lean`).

## References

Adapted from `New.Filling.HasCellRank.exists_shared_frame_vector`
(`src/New/Spanning/RemainingTerms/BorderedDeterminant.lean`) and from `New.Filling.sharedVectors`,
`New.Filling.HasCellRank.exists_frameImage_one_mulVec_eq`,
`New.Filling.HasCellRank.sharedVectors_mul_of_mem_besselU0`,
`New.Filling.frameImage_sub_mul_adjugate_apply_eq_zero` and part (a) of
`New.Filling.HasCellRank.mulVec_eStar_eq_zero_and_sum_indexX₀_le`
(`src/New/Spanning/RemainingTerms/FrameCount.lean`) in
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from https://github.com/lsernau/grh-lean. There
`γ` is an element of the rational unitary group of filling data with a cell rank, the middle block
is `diag(1_κ, -N)` and the invariance is under `besselU0`; here `γ` is any matrix for which
norm-one pairs occur, `T` is any middle block and `u` any isometry fixing the frame.
-/

public section

open Matrix

namespace TauCeti

section SharedVectors

variable {K : Type*} [CommRing K] {ϱ : ℕ} {κ : Type*} [Fintype κ]

/-- **Shared vectors.** Let `Y` be the first `j` rows of the frame Gram matrix of `γ` completed by
rows of `1`. This matrix holds the coordinates along `e₀, …, e_{ϱ-1}` of the columns `k ≥ j` of
`γ f · adj Y`, and `0` in the columns `k < j`. If norm-one pairs occur for `γ` from `j`, these
columns lie in the span of the frame `f`
(`TauCeti.BesselNormOnePairOccursFrom.exists_mulVec_eq_mulVec_col_adjugate_rowPad`). -/
noncomputable def besselSharedVectors (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K) (j : Fin (ϱ + 2))
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) : Matrix (Fin ϱ) (Fin (ϱ + 1)) K :=
  of fun a k ↦ if j.val ≤ k.val then
    (γ.submatrix id besselFrame *
      (rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j) (frameGram T γ)).adjugate) (.inl a) k
    else 0

/-- Unfolding lemma for `TauCeti.besselSharedVectors`. -/
theorem besselSharedVectors_apply (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K) (j : Fin (ϱ + 2))
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) (a : Fin ϱ) (k : Fin (ϱ + 1)) :
    besselSharedVectors T j γ a k = if j.val ≤ k.val then
      (γ.submatrix id besselFrame *
        (rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j) (frameGram T γ)).adjugate) (.inl a) k
      else 0 :=
  (rfl)

/-- The column `k ≥ j` of `TauCeti.besselSharedVectors` is read off `γ f · adj Y`. -/
@[simp]
theorem besselSharedVectors_apply_of_le {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K} {j : Fin (ϱ + 2)}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} (a : Fin ϱ) {k : Fin (ϱ + 1)}
    (hk : j.val ≤ k.val) :
    besselSharedVectors T j γ a k = (γ.submatrix id besselFrame *
      (rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j)
        (frameGram T γ)).adjugate) (.inl a) k := by
  simp only [besselSharedVectors_apply, hk, ↓reduceIte]

/-- The columns `k < j` of `TauCeti.besselSharedVectors` vanish. -/
@[simp]
theorem besselSharedVectors_apply_of_lt {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K} {j : Fin (ϱ + 2)}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} (a : Fin ϱ) {k : Fin (ϱ + 1)}
    (hk : k.val < j.val) : besselSharedVectors T j γ a k = 0 := by
  simp only [besselSharedVectors_apply, not_le.2 hk, ↓reduceIte]

/-- The entries of `TauCeti.besselSharedVectors` lie in any subring (or subalgebra) containing the
entries of the frame Gram matrix `frameGram T γ` and the isotropic coordinates
`γ (.inl a) (besselFrame b)`. -/
theorem besselSharedVectors_apply_mem {S : Type*} [SetLike S K] [SubringClass S K] {O : S}
    {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K} {j : Fin (ϱ + 2)}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}
    (hZ : ∀ a b, frameGram T γ a b ∈ O)
    (hγ : ∀ a b, γ (.inl a) (besselFrame b) ∈ O) (a : Fin ϱ) (b : Fin (ϱ + 1)) :
    besselSharedVectors T j γ a b ∈ O := by
  rw [besselSharedVectors_apply]
  split_ifs
  · rw [Matrix.mul_apply]
    refine sum_mem fun k _ ↦ mul_mem (hγ a k) (Matrix.adjugate_apply_mem (fun p q ↦ ?_) k b)
    rw [rowPad_apply]
    split_ifs
    · exact hZ p q
    · rw [Matrix.one_apply]
      split_ifs <;> [exact one_mem O; exact zero_mem O]
  · exact zero_mem O

/-- If `γ` and `γ'` have the same frame Gram matrix and the same shared vectors of rank `j`, then
the columns `k ≥ j` of `ξ adj Y` vanish, where `ξ` is the first block of rows (the rows `.inl i`)
of `γ' f - γ f` and `Y` the first `j` rows of the frame Gram matrix completed by rows of `1`. This
is the hypothesis `h_shared` of `Matrix.exists_besselEichler_zero_mul_submatrix_besselFrame_eq`. -/
theorem sub_mul_adjugate_rowPad_apply_eq_zero {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K} {j : Fin (ϱ + 2)}
    {γ γ' : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}
    (hZ : frameGram T γ' = frameGram T γ)
    (hS : besselSharedVectors T j γ' = besselSharedVectors T j γ) (i : Fin ϱ) {k : Fin (ϱ + 1)}
    (hk : j.val ≤ k.val) :
    ((γ'.submatrix Sum.inl besselFrame - γ.submatrix Sum.inl besselFrame) *
      (rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j) (frameGram T γ)).adjugate) i k =
      0 := by
  have h := congrFun₂ hS i k
  rw [besselSharedVectors_apply_of_le i hk, besselSharedVectors_apply_of_le i hk, hZ] at h
  rw [Matrix.sub_mul, Matrix.sub_apply, sub_eq_zero]
  simpa only [Matrix.mul_apply, submatrix_apply, id_eq] using h

end SharedVectors

section NormOnePairs

variable {K : Type*} [CommRing K] [StarRing K] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K} {j : Fin (ϱ + 2)}
  {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}

/-- Let norm-one pairs occur for `γ` from `j`, and let `Y` be the first `j` rows of the frame Gram
matrix of `γ`, completed by rows of `1`. For `b ≥ j` some combination `f x` of the frame equals a
combination `γ f x'` of its image with `Y x' = e_b`. -/
theorem BesselNormOnePairOccursFrom.exists_mulVec_eq_and_rowPad_mulVec_eq_single
    (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K) (h : BesselNormOnePairOccursFrom j γ)
    {b : Fin (ϱ + 1)} (hb : j.val ≤ b.val) :
    ∃ x x' : Fin (ϱ + 1) → K,
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame *ᵥ x =
        γ.submatrix id besselFrame *ᵥ x' ∧
      rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j) (frameGram T γ) *ᵥ x' = Pi.single b 1 := by
  obtain ⟨x, x', hxx', hx', -⟩ := h.exists_mulVec_eq_and_apply_eq (Pi.single b 1)
  refine ⟨x, x', hxx', funext fun i ↦ ?_⟩
  by_cases hi : i.val < j
  · -- A row `i < j ≤ b ≤ ϱ` is neither `b` nor the last one, where `Z x'` may not vanish.
    have hi_last : i ≠ Fin.last ϱ := Fin.ne_of_val_ne (by have := b.isLt; simp; omega)
    have hib : i ≠ b := Fin.ne_of_val_ne (by omega)
    rw [rowPad_mulVec_of_pos (p := fun i : Fin (ϱ + 1) ↦ i.val < j) _ _ hi,
      frameGram_mulVec_eq_single_of_mulVec_eq T hxx',
      Pi.single_eq_of_ne hi_last, Pi.single_eq_of_ne hib]
  · exact (rowPad_mulVec_of_neg (p := fun i : Fin (ϱ + 1) ↦ i.val < j) _ _ hi).trans
      (hx' i (not_lt.1 hi))

/-- **Shared vectors.** Let norm-one pairs occur for `γ` from `j`, and let `Y` be the first `j`
rows of the frame Gram matrix of `γ`, completed by rows of `1`. For `k ≥ j`, column `k` of
`γ f · adj Y` is a combination `f w` of the frame `f`, whose coordinates `w a` along
`e₀, …, e_{ϱ-1}` are the entries of column `k` of `TauCeti.besselSharedVectors`. -/
theorem BesselNormOnePairOccursFrom.exists_mulVec_eq_mulVec_col_adjugate_rowPad
    (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K) (h : BesselNormOnePairOccursFrom j γ)
    {k : Fin (ϱ + 1)} (hk : j.val ≤ k.val) :
    ∃ w : Fin (ϱ + 1) → K,
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame *ᵥ w =
        γ.submatrix id besselFrame *ᵥ
          (rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j) (frameGram T γ)).adjugate.col k ∧
      ∀ a : Fin ϱ, w a.castSucc = besselSharedVectors T j γ a k := by
  obtain ⟨x, x', hxx', hY⟩ := h.exists_mulVec_eq_and_rowPad_mulVec_eq_single T hk
  set Y := rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j) (frameGram T γ) with hYdef
  -- `adj Y e_k = adj Y Y x' = det Y • x'`.
  have h_adj : Y.adjugate.col k = Y.det • x' := by
    rw [← mulVec_single_one, ← hY, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have hw : (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame *ᵥ
      (Y.det • x) = γ.submatrix id besselFrame *ᵥ Y.adjugate.col k := by
    rw [h_adj, mulVec_smul, mulVec_smul, hxx']
  refine ⟨Y.det • x, hw, fun a ↦ ?_⟩
  have hF : (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame =
      besselFrameMatrix := by
    rw [besselFrameMatrix_eq_submatrix, Equiv.coe_refl]
  have h_entry : besselSharedVectors T j γ a k =
      (γ.submatrix id besselFrame *ᵥ Y.adjugate.col k) (.inl a) := by
    rw [besselSharedVectors_apply_of_le a hk, ← hYdef]
    simp only [Matrix.mul_apply, mulVec, dotProduct, col_apply]
  rw [h_entry, ← hw, hF, besselFrameMatrix_mulVec]
  simp

/-- Let norm-one pairs occur for `γ` from `j`, and let `Y` be the first `j` rows of the frame Gram
matrix `Z` of `γ`, completed by rows of `1`. For `b ≥ j`, the combination of the columns of `γ f`
with the coefficients of column `b` of `Y⁻¹` lies in the span of the frame `f`. -/
theorem BesselNormOnePairOccursFrom.exists_mulVec_eq_mulVec_col_inv_rowPad
    (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K) (h : BesselNormOnePairOccursFrom j γ)
    {b : Fin (ϱ + 1)} (hb : j.val ≤ b.val) :
    ∃ w : Fin (ϱ + 1) → K,
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame *ᵥ w =
        γ.submatrix id besselFrame *ᵥ
          (rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j) (frameGram T γ))⁻¹.col b := by
  obtain ⟨w, hw, -⟩ := h.exists_mulVec_eq_mulVec_col_adjugate_rowPad T hb
  -- `Y⁻¹` is a scalar multiple of `adj Y`.
  refine ⟨Ring.inverse (rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j) (frameGram T γ)).det • w, ?_⟩
  rw [inv_def, col_smul, Pi.smul_apply, mulVec_smul, mulVec_smul, hw]

/-- An isometry `u` fixing the frame does not change the shared vectors of `γ`, if norm-one pairs
occur for `γ` from `j`. -/
theorem BesselNormOnePairOccursFrom.besselSharedVectors_mul_of_mem_frameFixingSubgroup
    (h : BesselNormOnePairOccursFrom j γ) {u : unitaryGroupOf (splitGram ϱ T)}
    (hu : u ∈ frameFixingSubgroup ϱ T) :
    besselSharedVectors T j
        (((u : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) * γ) =
      besselSharedVectors T j γ := by
  set U := ((u : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)
  have hUF : U * (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame := by
    simpa using mem_frameFixingSubgroup_iff_mul_frameColumns.1 hu
  have hZ : frameGram T (U * γ) = frameGram T γ :=
    frameGram_mul_of_mem_frameFixingSubgroup_left hu γ
  ext a k
  simp only [besselSharedVectors, of_apply, hZ]
  split_ifs with hk
  · obtain ⟨w, hw, -⟩ := h.exists_mulVec_eq_mulVec_col_adjugate_rowPad T hk
    -- `(U γ) f x = U (γ f x) = U (f w) = f w = γ f x` for `x` the column `k` of `adj Y`.
    set x := (rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j) (frameGram T γ)).adjugate.col k with hx
    have h_col : (U * γ).submatrix id besselFrame *ᵥ x = γ.submatrix id besselFrame *ᵥ x := by
      rw [← mul_submatrix_id_left, ← mulVec_mulVec, ← hw, mulVec_mulVec, hUF]
    simpa [mulVec, dotProduct, Matrix.mul_apply, hx] using congrFun h_col (.inl a)
  · rfl

/-- **The shared vectors have no `e*`-coordinates.** Let norm-one pairs occur for `γ` from `j`,
let `Y` be the first `j` rows of its frame Gram matrix completed by rows of `1`, and let `k ≥ j` or
`k` be the last index. The combination of `γ f` with the coefficients of column `k` of `Y⁻¹` has no
coordinates along the vectors `e*_a`. -/
theorem BesselNormOnePairOccursFrom.mulVec_col_inv_rowPad_apply_eStar_eq_zero
    (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K) (h : BesselNormOnePairOccursFrom j γ)
    {k : Fin (ϱ + 1)} (hk : k.val < j → k = Fin.last ϱ) (a : Fin ϱ) :
    (γ.submatrix id besselFrame *ᵥ
      (rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j) (frameGram T γ))⁻¹.col k)
        (.inr (.inr a)) = 0 := by
  set Y := rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j) (frameGram T γ) with hY
  obtain hjk | hkj := le_or_gt j.val k.val
  · -- The vector is a combination of the frame, which has no `e*`-coordinates.
    obtain ⟨w, hw⟩ := h.exists_mulVec_eq_mulVec_col_inv_rowPad T hjk
    rw [← hw, ← Equiv.coe_refl, ← besselFrameMatrix_eq_submatrix, besselFrameMatrix_mulVec]
    simp
  · -- Here `k = z`, so `j = ϱ + 1` and all rows of `Y` are rows of `Z`: then
    -- `Z adj Y e_z = Y adj Y e_z = det Y • e_z`, and `Y⁻¹` is a multiple of `adj Y`.
    obtain rfl := hk hkj
    have hZ : frameGram T γ *ᵥ Y.adjugate.col (Fin.last ϱ) = Pi.single (Fin.last ϱ) Y.det := by
      ext i
      have hi : i.val < j := by
        have := i.isLt
        simp only [Fin.val_last] at hkj
        omega
      rw [← rowPad_mulVec_of_pos (p := fun i : Fin (ϱ + 1) ↦ i.val < j) _ _ hi, ← hY,
        ← mulVec_single_one, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
        Pi.smul_apply, Pi.single_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    have h_conv : γ.submatrix id besselFrame *ᵥ Y.adjugate.col (Fin.last ϱ) =
        γ *ᵥ (besselFrameMatrix *ᵥ Y.adjugate.col (Fin.last ϱ)) := by
      rw [mulVec_mulVec, besselFrameMatrix_eq_submatrix, mul_submatrix_one]
      simp
    rw [inv_def, col_smul, Pi.smul_apply, mulVec_smul, Pi.smul_apply, h_conv,
      apply_eStar_eq_zero_of_frameGram_mulVec_eq_single T hZ a, smul_zero]

end NormOnePairs

end TauCeti
