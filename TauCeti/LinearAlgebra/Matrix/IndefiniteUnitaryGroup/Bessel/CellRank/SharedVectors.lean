/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.CellRank
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FramePerp
public import TauCeti.LinearAlgebra.Matrix.RowPad
import TauCeti.Algebra.GroupWithZero.Pi
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Shared vectors of a Bessel translate of a given cell rank

Let `J` be the split form of `ϱ` hyperbolic planes and the middle block `diag(1_κ, -N)`, with frame
`f = (e₀, …, e_{ϱ-1}, z)`, and let `γ` have cell rank `j` (`TauCeti.BesselHasCellRank`). Let `Z` be
the frame Gram matrix of `γ` and `Y` its first `j` rows completed by rows of `1`
(`Matrix.rowPad`), so that `det Y = δ_j(γ) ≠ 0`.

For `b ≥ j` the combination of `γ f` with the coefficients of column `b` of `Y⁻¹` lies in the span
of `f`: these are the vectors shared by the two frames. Scaled by `det Y`, their coordinates along
`e₀, …, e_{ϱ-1}` form `TauCeti.besselSharedVectors`, which does not change when `γ` is multiplied on
the left by an isometry fixing the frame. The combination for the last column of `Y⁻¹` has no
coordinates along the `e*_a` either.

## Main definitions and results

* `TauCeti.det_rowPad_frameGram`: `det Y = δ_j(γ)`, for any middle block `T`.
* `TauCeti.besselSharedVectors`: the coordinates along `e₀, …, e_{ϱ-1}` of the columns `k ≥ j` of
  `γ f · adj Y`, and `0` in the columns `k < j`.
* `TauCeti.BesselHasCellRank.exists_mulVec_eq_mulVec_col_inv_rowPad`: for `b ≥ j`, column `b` of
  `Y⁻¹` gives a combination of `γ f` in the span of `f`.
* `TauCeti.BesselHasCellRank.exists_mulVec_eq_mulVec_col_adjugate_rowPad`: for `k ≥ j`, column `k`
  of `γ f · adj Y` is `f w`, where `w` has the entries of column `k` of `besselSharedVectors`
  as its coordinates along `e₀, …, e_{ϱ-1}`.
* `TauCeti.BesselHasCellRank.besselSharedVectors_mul_of_mem_frameFixingSubgroup`: the shared
  vectors do not change under `γ ↦ u γ` for `u` fixing the frame.
* `TauCeti.BesselHasCellRank.mulVec_col_inv_rowPad_apply_eStar_eq_zero`: for `k ≥ j` or `k = z`,
  the combination of `γ f` with column `k` of `Y⁻¹` has no `e*`-coordinates.
* `TauCeti.sub_mul_adjugate_rowPad_apply_eq_zero`: equal shared vectors give the hypothesis
  `h_shared` of `Matrix.exists_besselEichler_zero_mul_submatrix_besselFrame_eq`
  (`Bessel/Frame/Move.lean`).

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
`γ` is an element of the rational unitary group of filling data and the invariance is under
`besselU0`; here `γ` is any matrix and `u` any isometry fixing the frame.
-/

public section

open Matrix

namespace TauCeti

section SharedVectors

variable {K : Type*} [CommRing K] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- The determinant of the first `j` rows of the frame Gram matrix of `γ`, completed by rows of
`1`, is the leading minor `δ_j(γ)`. -/
theorem det_rowPad_frameGram (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K)
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) (j : Fin (ϱ + 2)) :
    (rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j) (frameGram T γ)).det = frameMinor T γ j := by
  rw [det_rowPad, frameMinor_eq_det_toBlock]

/-- **Shared vectors.** Let `Y` be the first `j` rows of the frame Gram matrix of `γ` completed by
rows of `1`. This matrix holds the coordinates along `e₀, …, e_{ϱ-1}` of the columns `k ≥ j` of
`γ f · adj Y`, and `0` in the columns `k < j`. For `γ` of cell rank `j` these columns lie in the
span of the frame `f` (`TauCeti.BesselHasCellRank.exists_mulVec_eq_mulVec_col_adjugate_rowPad`). -/
noncomputable def besselSharedVectors (N : K) (j : Fin (ϱ + 2))
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) : Matrix (Fin ϱ) (Fin (ϱ + 1)) K :=
  of fun a k ↦ if j.val ≤ k.val then
    (γ.submatrix id besselFrame *
      (rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j) (frameGram (middleGram N) γ)).adjugate) (.inl a) k
    else 0

/-- Unfolding lemma for `TauCeti.besselSharedVectors`. -/
theorem besselSharedVectors_apply (N : K) (j : Fin (ϱ + 2))
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) (a : Fin ϱ) (k : Fin (ϱ + 1)) :
    besselSharedVectors N j γ a k = if j.val ≤ k.val then
      (γ.submatrix id besselFrame *
        (rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j) (frameGram (middleGram N) γ)).adjugate) (.inl a) k
      else 0 :=
  (rfl)

/-- The column `k ≥ j` of `TauCeti.besselSharedVectors` is read off `γ f · adj Y`. -/
@[simp]
theorem besselSharedVectors_apply_of_le {N : K} {j : Fin (ϱ + 2)}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} (a : Fin ϱ) {k : Fin (ϱ + 1)}
    (hk : j.val ≤ k.val) :
    besselSharedVectors N j γ a k = (γ.submatrix id besselFrame *
      (rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j)
        (frameGram (middleGram N) γ)).adjugate) (.inl a) k := by
  simp only [besselSharedVectors_apply, hk, ↓reduceIte]

/-- The columns `k < j` of `TauCeti.besselSharedVectors` vanish. -/
@[simp]
theorem besselSharedVectors_apply_of_lt {N : K} {j : Fin (ϱ + 2)}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} (a : Fin ϱ) {k : Fin (ϱ + 1)}
    (hk : k.val < j.val) : besselSharedVectors N j γ a k = 0 := by
  simp only [besselSharedVectors_apply, not_le.2 hk, ↓reduceIte]

/-- If `γ` and `γ'` have the same frame Gram matrix and the same shared vectors of rank `j`, then
the columns `k ≥ j` of `ξ adj Y` vanish, where `ξ` is the first block of rows (the rows `.inl i`)
of `γ' f - γ f` and `Y` the first `j` rows of the frame Gram matrix completed by rows of `1`. This
is the hypothesis `h_shared` of `Matrix.exists_besselEichler_zero_mul_submatrix_besselFrame_eq`. -/
theorem sub_mul_adjugate_rowPad_apply_eq_zero {N : K} {j : Fin (ϱ + 2)}
    {γ γ' : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}
    (hZ : frameGram (middleGram N) γ' = frameGram (middleGram N) γ)
    (hS : besselSharedVectors N j γ' = besselSharedVectors N j γ) (i : Fin ϱ) {k : Fin (ϱ + 1)}
    (hk : j.val ≤ k.val) :
    ((γ'.submatrix Sum.inl besselFrame - γ.submatrix Sum.inl besselFrame) *
      (rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j) (frameGram (middleGram N) γ)).adjugate) i k =
      0 := by
  have h := congrFun₂ hS i k
  rw [besselSharedVectors_apply_of_le i hk, besselSharedVectors_apply_of_le i hk, hZ] at h
  rw [Matrix.sub_mul, Matrix.sub_apply, sub_eq_zero]
  simpa only [Matrix.mul_apply, submatrix_apply, id_eq] using h

end SharedVectors

section CellRank

variable {K : Type*} [Field K] [StarRing K] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Shared vectors of a translate of cell rank `j`.** Let `γ` have cell rank `j`, and let `Y` be
the first `j` rows of the frame Gram matrix `Z` of `γ`, completed by rows of `1`. For `b ≥ j`, the
combination of the columns of `γ f` with the coefficients of column `b` of `Y⁻¹` lies in the span of
the frame `f`. -/
theorem BesselHasCellRank.exists_mulVec_eq_mulVec_col_inv_rowPad {N : K} {j : Fin (ϱ + 2)}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} (h : BesselHasCellRank N j γ)
    {b : Fin (ϱ + 1)} (hb : j.val ≤ b.val) :
    ∃ w : Fin (ϱ + 1) → K,
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame *ᵥ w =
        γ.submatrix id besselFrame *ᵥ
          (rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j) (frameGram (middleGram N) γ))⁻¹.col b := by
  obtain ⟨x, x', hxx', hx'⟩ :=
    h.normOnePairOccursFrom.exists_mulVec_eq_and_apply_eq
      ((1 : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) K).col b)
  have hγF : γ.submatrix id besselFrame =
      γ * (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame := by
    simpa using (mul_submatrix_one (Equiv.refl _) besselFrame γ).symm
  -- The products of the frame with `γ f x' = f x` are `(0, …, 0, -N x_z)`.
  have hZ : frameGram (middleGram N) γ *ᵥ x' = Pi.single (Fin.last ϱ) (-N * x (Fin.last ϱ)) := by
    have hg := frameColumns_gram (ϱ := ϱ) (middleGram N) γ
    have hs := besselFrame_selfGram (R := K) (ϱ := ϱ) (κ := κ) (N := N)
    simp only [Equiv.coe_refl] at hg hs
    rw [← hg, ← mulVec_mulVec, ← hγF, ← hxx', mulVec_mulVec, hs,
      single_mulVec_eq, Pi.smul_single_one]
  refine ⟨x, ?_⟩
  have hY : IsUnit ((frameGram (middleGram N) γ).toBlock (fun i : Fin (ϱ + 1) ↦ i.val < j)
      (fun i : Fin (ϱ + 1) ↦ i.val < j)).det := by
    rw [← frameMinor_eq_det_toBlock]
    exact isUnit_iff_ne_zero.2 h.frameMinor_ne_zero
  rw [col_inv_rowPad_eq_of_mulVec_eq_zero hY (not_lt.2 hb) (fun i hi ↦ ?_)
    (fun i hi ↦ hx' i (not_lt.1 hi)), hxx']
  -- A row `i < j ≤ b ≤ ϱ` is not the last one.
  have hi_last : i ≠ Fin.last ϱ := Fin.ne_of_val_ne (by have := b.isLt; simp; omega)
  rw [hZ, Pi.single_eq_of_ne hi_last]

/-- For `γ` of cell rank `j` and `k ≥ j`, column `k` of `γ f · adj Y` is a combination `f w` of
the frame `f`, whose coordinates `w a` along `e₀, …, e_{ϱ-1}` are the entries of column `k` of
`TauCeti.besselSharedVectors`. Here `Y` is the first `j` rows of the frame Gram matrix of `γ`,
completed by rows of `1`. -/
theorem BesselHasCellRank.exists_mulVec_eq_mulVec_col_adjugate_rowPad {N : K} {j : Fin (ϱ + 2)}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} (h : BesselHasCellRank N j γ)
    {k : Fin (ϱ + 1)} (hk : j.val ≤ k.val) :
    ∃ w : Fin (ϱ + 1) → K,
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame *ᵥ w =
        γ.submatrix id besselFrame *ᵥ
          (rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j)
            (frameGram (middleGram N) γ)).adjugate.col k ∧
      ∀ a : Fin ϱ, w a.castSucc = besselSharedVectors N j γ a k := by
  obtain ⟨w, hw⟩ := h.exists_mulVec_eq_mulVec_col_inv_rowPad hk
  set Y := rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j) (frameGram (middleGram N) γ) with hYdef
  have hY : IsUnit Y.det := by
    rw [hYdef, det_rowPad_frameGram]
    exact isUnit_iff_ne_zero.2 h.frameMinor_ne_zero
  -- `adj Y = det Y • Y⁻¹`.
  have h_adj : Y.adjugate.col k = Y.det • Y⁻¹.col k := by
    rw [adjugate_eq_det_smul_of_mul_eq_one (mul_nonsing_inv Y hY), col_smul,
      Pi.smul_apply]
  have hw' : (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame *ᵥ
      (Y.det • w) = γ.submatrix id besselFrame *ᵥ Y.adjugate.col k := by
    rw [h_adj, mulVec_smul, mulVec_smul, hw]
  refine ⟨Y.det • w, hw', fun a ↦ ?_⟩
  have hF : (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame =
      besselFrameMatrix := by
    rw [besselFrameMatrix_eq_submatrix, Equiv.coe_refl]
  have h_entry : besselSharedVectors N j γ a k =
      (γ.submatrix id besselFrame *ᵥ Y.adjugate.col k) (.inl a) := by
    rw [besselSharedVectors_apply_of_le a hk, ← hYdef]
    simp only [Matrix.mul_apply, mulVec, dotProduct, col_apply]
  rw [h_entry, ← hw', hF, besselFrameMatrix_mulVec]
  simp

/-- An isometry `u` fixing the frame does not change the shared vectors of `γ` of cell rank `j`. -/
theorem BesselHasCellRank.besselSharedVectors_mul_of_mem_frameFixingSubgroup {N : K}
    {j : Fin (ϱ + 2)} {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}
    (h : BesselHasCellRank N j γ) {u : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))}
    (hu : u ∈ frameFixingSubgroup ϱ (middleGram (κ := κ) N)) :
    besselSharedVectors N j
        (((u : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) * γ) =
      besselSharedVectors N j γ := by
  set U := ((u : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)
  have hUF : U * (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame := by
    simpa using mem_frameFixingSubgroup_iff_mul_frameColumns.1 hu
  have hZ : frameGram (middleGram N) (U * γ) = frameGram (middleGram N) γ :=
    frameGram_mul_of_mem_frameFixingSubgroup_left hu γ
  ext a k
  simp only [besselSharedVectors, of_apply, hZ]
  split_ifs with hk
  · obtain ⟨w, hw, -⟩ := h.exists_mulVec_eq_mulVec_col_adjugate_rowPad hk
    -- `(U γ) f x = U (γ f x) = U (f w) = f w = γ f x` for `x` the column `k` of `adj Y`.
    set x := (rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j)
      (frameGram (middleGram N) γ)).adjugate.col k with hx
    have h_col : (U * γ).submatrix id besselFrame *ᵥ x = γ.submatrix id besselFrame *ᵥ x := by
      rw [← mul_submatrix_id_left, ← mulVec_mulVec, ← hw, mulVec_mulVec, hUF]
    simpa [mulVec, dotProduct, Matrix.mul_apply, hx] using congrFun h_col (.inl a)
  · rfl

/-- **The shared vectors have no `e*`-coordinates.** Let `γ` have cell rank `j`, let `Y` be the
first `j` rows of its frame Gram matrix completed by rows of `1`, and let `k ≥ j` or `k` be the last
index. The combination of `γ f` with the coefficients of column `k` of `Y⁻¹` has no coordinates
along the vectors `e*_a`. -/
theorem BesselHasCellRank.mulVec_col_inv_rowPad_apply_eStar_eq_zero {N : K} {j : Fin (ϱ + 2)}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} (h : BesselHasCellRank N j γ)
    {k : Fin (ϱ + 1)} (hk : k.val < j → k = Fin.last ϱ) (a : Fin ϱ) :
    (γ.submatrix id besselFrame *ᵥ
      (rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j) (frameGram (middleGram N) γ))⁻¹.col k)
        (.inr (.inr a)) = 0 := by
  set Y := rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j) (frameGram (middleGram N) γ) with hY
  obtain hjk | hkj := le_or_gt j.val k.val
  · -- The vector is a combination of the frame, which has no `e*`-coordinates.
    obtain ⟨w, hw⟩ := h.exists_mulVec_eq_mulVec_col_inv_rowPad hjk
    rw [← hw, ← Equiv.coe_refl, ← besselFrameMatrix_eq_submatrix, besselFrameMatrix_mulVec]
    simp
  · -- Here `k = z`, so `j = ϱ + 1`, and the coordinate is the product with `e_a`, an entry of
    -- `Z Y⁻¹ e_z = Y Y⁻¹ e_z = e_z` at the row `a ≠ z`.
    obtain rfl := hk hkj
    have hY_unit : IsUnit Y.det := by
      rw [hY, det_rowPad_frameGram]
      exact isUnit_iff_ne_zero.2 h.frameMinor_ne_zero
    -- All rows of `Y` are rows of `Z`, so `Z Y⁻¹ e_z = Y Y⁻¹ e_z = e_z`.
    have hZ : frameGram (middleGram N) γ *ᵥ Y⁻¹.col (Fin.last ϱ) = Pi.single (Fin.last ϱ) 1 := by
      ext i
      have hi : i.val < j := by
        have := i.isLt
        simp only [Fin.val_last] at hkj
        omega
      rw [← rowPad_mulVec_of_pos (p := fun i : Fin (ϱ + 1) ↦ i.val < j) _ _ hi, ← hY,
        ← mulVec_single_one, mulVec_mulVec, mul_nonsing_inv _ hY_unit, one_mulVec]
    have h_conv : γ.submatrix id besselFrame *ᵥ Y⁻¹.col (Fin.last ϱ) =
        γ *ᵥ (besselFrameMatrix *ᵥ Y⁻¹.col (Fin.last ϱ)) := by
      rw [mulVec_mulVec, besselFrameMatrix_eq_submatrix, mul_submatrix_one]
      simp
    rw [h_conv]
    exact apply_eStar_eq_zero_of_frameGram_mulVec_eq_single (middleGram N) hZ a

end CellRank

end TauCeti
