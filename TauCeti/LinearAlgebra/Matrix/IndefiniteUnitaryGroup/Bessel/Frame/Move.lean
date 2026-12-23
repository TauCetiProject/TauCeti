/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.HomogeneousCoordinates
public import TauCeti.LinearAlgebra.Matrix.RowPad
import TauCeti.LinearAlgebra.Matrix.SkewHermitian
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries

/-!
# Moves between Bessel frames with the same products

Let `γ f` be the image of the frame `f = (e₀, …, e_{ϱ-1}, z)` of the split form under a matrix
`γ`, and let `Z = frameGram T γ` be the matrix of the products of `f` with `γ f`. Let `Y` be the
first `j` rows of `Z` completed by rows of `1` (`Matrix.rowPad`), so that `det Y` is the leading
principal minor of order `j` of `Z`.

Take a second frame `γ' f` with the same Gram matrix, equal to `γ f` off the first isotropic block
`e₀, …, e_{ϱ-1}`, with the same shared vectors (the columns `k ≥ j` of the difference times
`adj Y` vanish), and differing on that block by `c det Y star(det Y)` times `X`, for a self-adjoint
`c`. Then an Eichler matrix `E(0, -c σ)`, with `σ` skew-Hermitian and integral wherever `Z` and
`X` are, carries `γ f` to `γ' f`. For the split form of `diag(1_κ, -N)` it lies in the group `U⁰`.
For `c = M` this is the move of level `M` between the frames of two terms in the count of the
remaining terms of the second moment.

## Main results

* `Matrix.exists_conjTranspose_eq_neg_and_mul_submatrix_castSucc_eq_smul`: for `P` the first `r`
  rows of an `(r + 1) × (r + 1)` matrix `A`, `Xᴴ P` skew-Hermitian and the columns `k ≥ j` of
  `X adj Y` zero, a skew-Hermitian `σ` with `σ P = (det Y * star (det Y)) • X`.
* `Matrix.conjTranspose_mul_frameGram_submatrix_castSucc_eq_neg`: two frames with the same Gram
  matrix that agree off the first isotropic block differ there by `ξ` with `ξᴴ P` skew-Hermitian,
  for `P` the first `ϱ` rows of `frameGram T γ`.
* `Matrix.exists_besselEichler_zero_mul_submatrix_besselFrame_eq`: the move `E(0, -c σ)` from `γ f`
  to `γ' f`. For `T = middleGram N`, `TauCeti.besselEichlerU0` makes it an element of `U⁰`, as
  `(0, -c σ)` lies in `TauCeti.besselEichlerParams` (`TauCeti.mem_besselEichlerParams`).

## References

Adapted from `New.Filling.exists_mem_classUnipotent₀_frameImage_mul_eq`,
`New.Filling.conjTranspose_mul_isotropicRows_eq_neg` and the private
`skew_and_mul_adjugate_mul_isotropicRows_of_frameImage_diff` in
`src/New/Spanning/RemainingTerms/FrameCount.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, Copyright
2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). There the move is an
element of the group of level `M` of a class; here it is the Eichler matrix of `U⁰` with
coordinates `(0, -c σ)`, the frames are those of any two matrices, and integrality is taken in any
`star`-closed subring.
-/

public section

open Matrix TauCeti

namespace Matrix

variable {R : Type*} {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]


section LeadingRows

variable [CommRing R] [StarRing R] [NoZeroDivisors R]

/-- **A skew-hermitian `σ` with `σ P = det Y star(det Y) X`, for the first rows `P` of a square
matrix `A`.** Let `Y = rowPad (· < j) A`, whose determinant is the leading principal minor of
order `j`, and let `P` be the first `r` rows of the `(r + 1) × (r + 1)` matrix `A`. If `Xᴴ P`
is skew-hermitian and the columns `k ≥ j` of `X adj Y` vanish, then some skew-hermitian `σ` has
`σ P = (det Y * star (det Y)) • X`. Its entries lie in every subring closed under `star` that
contains the entries of `A` and `X`. -/
theorem exists_conjTranspose_eq_neg_and_mul_submatrix_castSucc_eq_smul {r j : ℕ}
    (A : Matrix (Fin (r + 1)) (Fin (r + 1)) R) {X : Matrix (Fin r) (Fin (r + 1)) R}
    (h_gram : Xᴴ * A.submatrix Fin.castSucc id = -((A.submatrix Fin.castSucc id)ᴴ * X))
    (h_shared : ∀ i k, j ≤ k.val →
      (X * (rowPad (fun i : Fin (r + 1) ↦ i.val < j) A).adjugate) i k = 0)
    (O : Subring R) (hO : ∀ x ∈ O, star x ∈ O) (hA : ∀ a b, A a b ∈ O)
    (hX : ∀ a b, X a b ∈ O) :
    ∃ σ : Matrix (Fin r) (Fin r) R, σᴴ = -σ ∧
      σ * A.submatrix Fin.castSucc id =
        ((rowPad (fun i : Fin (r + 1) ↦ i.val < j) A).det *
          star (rowPad (fun i : Fin (r + 1) ↦ i.val < j) A).det) • X ∧
      ∀ a b, σ a b ∈ O := by
  set Y := rowPad (fun i : Fin (r + 1) ↦ i.val < j) A with hY
  by_cases hdet : Y.det = 0
  · exact ⟨0, by simp, by simp [hdet], fun _ _ ↦ by simp⟩
  -- The entries of `adj Y` and `det Y` are polynomials in those of `A`.
  obtain ⟨A', hA'⟩ : ∃ A' : Matrix (Fin (r + 1)) (Fin (r + 1)) O, A'.map Subtype.val = A :=
    Matrix.exists_map_subtype_val_eq hA
  have hY' : O.subtype.mapMatrix (rowPad (fun i : Fin (r + 1) ↦ i.val < j) A') = Y := by
    rw [RingHom.mapMatrix_apply, map_rowPad, Subring.coe_subtype, hA', hY]
  have hadj (a b : Fin (r + 1)) : Y.adjugate a b ∈ O := by
    rw [← hY', ← RingHom.map_adjugate]
    exact SetLike.coe_mem _
  have hdetO : Y.det ∈ O := by
    rw [← hY', ← RingHom.map_det]
    exact SetLike.coe_mem _
  -- Only the row `last` of `Y` is not a row of `P`, and `X` kills that column of `adj Y`.
  have h_solve : X * Y.adjugate.submatrix id Fin.castSucc * A.submatrix Fin.castSucc id =
      Y.det • X := by
    refine mul_submatrix_adjugate_rowPad_mul_submatrix_eq_det_smul A
      (Fin.castSucc_injective r) fun i k hk ↦ ?_
    by_cases hkj : j ≤ k.val
    · exact h_shared i k hkj
    obtain rfl : k = Fin.last r := by
      rcases hk with hk | hk
      · exact absurd (not_lt.1 hk) hkj
      · by_contra hne
        exact hk ⟨k.castPred hne, Fin.castSucc_castPred k hne⟩
    have hp (a : Fin r) : (Fin.castSucc a).val < j := by
      have := a.isLt
      simp only [Fin.val_castSucc]
      simp only [Fin.val_last, not_le] at hkj
      omega
    have h_col := mulVec_col_adjugate_rowPad_eq_zero A (Fin.castSucc_injective r) hp hdet h_gram
      (k := Fin.last r) (by rintro ⟨a, ha⟩; exact Fin.castSucc_ne_last a ha)
    have h := congrFun h_col i
    rwa [← col_mul_eq_mulVec_col, col_apply, Pi.zero_apply] at h
  exact exists_conjTranspose_eq_neg_and_mul_eq_smul O hO h_gram h_solve
    (fun a b ↦ hA _ _) hX (fun a b ↦ hadj _ _) hdetO

end LeadingRows

section Skew

variable [CommRing R] [StarRing R] (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R)

omit [DecidableEq κ] in
/-- Two frames with the same split-form Gram matrix that agree off the first isotropic block
differ there by a matrix `ξ` with `ξᴴ P` skew-hermitian, where `P` holds the first `ϱ` rows of
`frameGram T γ`, the products of `e₀, …, e_{ϱ-1}` with the frame `γ f`. -/
theorem conjTranspose_mul_frameGram_submatrix_castSucc_eq_neg
    {γ γ' : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R}
    (hgram : (γ'.submatrix id besselFrame)ᴴ * splitGram ϱ T * γ'.submatrix id besselFrame =
      (γ.submatrix id besselFrame)ᴴ * splitGram ϱ T * γ.submatrix id besselFrame)
    (h_rows : ∀ i b, γ' (.inr i) (besselFrame b) = γ (.inr i) (besselFrame b)) :
    (γ'.submatrix Sum.inl besselFrame - γ.submatrix Sum.inl besselFrame)ᴴ *
        (frameGram T γ).submatrix Fin.castSucc id =
      -(((frameGram T γ).submatrix Fin.castSucc id)ᴴ *
        (γ'.submatrix Sum.inl besselFrame - γ.submatrix Sum.inl besselFrame)) := by
  set F := γ.submatrix id besselFrame
  set ξ := γ'.submatrix Sum.inl besselFrame - γ.submatrix Sum.inl besselFrame
  set D : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) R := fromRows ξ 0
  have hF' : γ'.submatrix id besselFrame = F + D := by
    ext (a | i) b
    · simp [F, D, ξ]
    · simp [F, D, h_rows]
  -- `D` lives on the first isotropic block, which the split form pairs only with the `e*`-block.
  have hD (M : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) R) :
      Dᴴ * (splitGram ϱ T * M) = ξᴴ * M.submatrix (fun a ↦ .inr (.inr a)) id := by
    ext b c
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [conjTranspose_apply, Fintype.sum_sum_type, D, fromRows_apply_inl,
      fromRows_apply_inr, Matrix.zero_apply, star_zero, zero_mul, Finset.sum_const_zero, add_zero,
      splitGram_mul_apply_inl, submatrix_apply, id_eq]
  have hJD : splitGram ϱ T * D = fromRows 0 (fromRows 0 ξ) := by
    ext (a | i | a) c
    · simp [D, splitGram_mul_apply_inl]
    · simp [D, splitGram_mul_apply_middle]
    · simp [D, splitGram_mul_apply_eStar]
  have hP : F.submatrix (fun a ↦ .inr (.inr a)) id = (frameGram T γ).submatrix Fin.castSucc id := by
    ext a b
    simp [F]
  have hFD : Fᴴ * (splitGram ϱ T * D) = ((frameGram T γ).submatrix Fin.castSucc id)ᴴ * ξ := by
    rw [hJD, ← hP]
    ext b c
    simp [Matrix.mul_apply, Fintype.sum_sum_type]
  have hD0 : D.submatrix (fun a ↦ .inr (.inr a)) id = 0 := by
    ext
    simp [D]
  simp only [hF', conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hD, hP,
    hFD, hD0, Matrix.mul_zero, add_zero] at hgram
  have h_sum : ξᴴ * (frameGram T γ).submatrix Fin.castSucc id +
      ((frameGram T γ).submatrix Fin.castSucc id)ᴴ * ξ = 0 := by
    apply add_left_cancel (a := Fᴴ * (splitGram ϱ T * F))
    rw [add_zero]
    convert hgram using 1
    abel
  exact eq_neg_of_add_eq_zero_left h_sum

end Skew

section Move

variable [CommRing R] [StarRing R] [NoZeroDivisors R]
  (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R)

/-- **Moves between frames with the same products.** Let the frames `γ f` and `γ' f` have the same
split-form Gram matrix and agree off the first isotropic block. Let `Y` be the first `j` rows of
`Z = frameGram T γ` completed by rows of `1`. If on that block the frames differ
by `c det Y star(det Y)` times `X`, for a self-adjoint `c`, and the columns `k ≥ j` of their
difference times `adj Y` vanish (the shared vectors agree), then for some skew-hermitian `σ` the
Eichler matrix `E(0, -c σ)` carries `γ f` to `γ' f`. The entries of `σ` lie in every subring
closed under `star` that contains those of `Z` and `X`. -/
theorem exists_besselEichler_zero_mul_submatrix_besselFrame_eq
    {γ γ' : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R} {j : ℕ} {c : R} (hc : star c = c)
    (hgram : (γ'.submatrix id besselFrame)ᴴ * splitGram ϱ T * γ'.submatrix id besselFrame =
      (γ.submatrix id besselFrame)ᴴ * splitGram ϱ T * γ.submatrix id besselFrame)
    (h_rows : ∀ i b, γ' (.inr i) (besselFrame b) = γ (.inr i) (besselFrame b))
    {X : Matrix (Fin ϱ) (Fin (ϱ + 1)) R}
    (h_diff : γ'.submatrix Sum.inl besselFrame - γ.submatrix Sum.inl besselFrame =
      (c * ((rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j) (frameGram T γ)).det *
        star (rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j) (frameGram T γ)).det)) • X)
    (h_shared : ∀ a k, j ≤ k.val →
      ((γ'.submatrix Sum.inl besselFrame - γ.submatrix Sum.inl besselFrame) *
        (rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j) (frameGram T γ)).adjugate) a k = 0)
    (O : Subring R) (hO : ∀ x ∈ O, star x ∈ O) (hZ : ∀ a b, frameGram T γ a b ∈ O)
    (hX : ∀ a b, X a b ∈ O) :
    ∃ σ : Matrix (Fin ϱ) (Fin ϱ) R, σᴴ = -σ ∧ (∀ a b, σ a b ∈ O) ∧
      (besselEichler (0 : Matrix κ (Fin ϱ) R) (-(c • σ)) * γ).submatrix id besselFrame =
        γ'.submatrix id besselFrame := by
  set d := (rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j) (frameGram T γ)).det with hd
  set P := (frameGram T γ).submatrix Fin.castSucc id
  -- If `c det Y star(det Y) = 0`, the frames agree and `σ = 0` will do.
  by_cases hδ : c * (d * star d) = 0
  · refine ⟨0, by simp, fun _ _ ↦ by simp, ?_⟩
    rw [smul_zero, neg_zero, besselEichler_zero_zero, Matrix.one_mul]
    ext (a | i) b
    · have h := congrFun₂ h_diff a b
      simp only [hδ, zero_smul, Matrix.sub_apply, submatrix_apply, Matrix.zero_apply,
        sub_eq_zero] at h
      rw [submatrix_apply, submatrix_apply, id_eq, h]
    · rw [submatrix_apply, submatrix_apply, id_eq, h_rows]
  have hδ_star : star (c * (d * star d)) = c * (d * star d) := by
    rw [star_mul, star_mul, star_star, hc]
    ring
  -- The relation of the frames makes `Xᴴ P` skew-hermitian, and `X` inherits the shared vectors.
  have h_gram : Xᴴ * P = -(Pᴴ * X) := by
    have h := conjTranspose_mul_frameGram_submatrix_castSucc_eq_neg T hgram h_rows
    rw [h_diff, conjTranspose_smul, hδ_star, Matrix.smul_mul, Matrix.mul_smul, ← smul_neg] at h
    exact smul_right_injective _ hδ h
  have hX_shared (a : Fin ϱ) (k : Fin (ϱ + 1)) (hk : j ≤ k.val) :
      (X * (rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j) (frameGram T γ)).adjugate) a k = 0 := by
    have h := h_shared a k hk
    rw [h_diff, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left hδ
  obtain ⟨σ, hσ, hσP, hσO⟩ :=
    exists_conjTranspose_eq_neg_and_mul_submatrix_castSucc_eq_smul (frameGram T γ) h_gram
      hX_shared O hO hZ hX
  refine ⟨σ, hσ, hσO, ?_⟩
  ext (a | i) b
  · rw [submatrix_apply, submatrix_apply, id_eq, besselEichler_zero_mul_apply_inl]
    have h := congrFun₂ h_diff a b
    have hP := congrFun₂ hσP a b
    simp only [Matrix.sub_apply, submatrix_apply, Matrix.smul_apply, smul_eq_mul] at h hP
    simp only [Matrix.mul_apply, submatrix_apply, id_eq, frameGram_apply_castSucc, ← hd] at hP
    have hsum : ∑ x, (-(c • σ)) a x * γ (.inr (.inr x)) (besselFrame b) =
        -(c * (d * star d * X a b)) := by
      simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, neg_mul,
        Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum, hP]
    rw [hsum]
    linear_combination -h
  · rw [submatrix_apply, submatrix_apply, id_eq, besselEichler_zero_mul_apply_inr, h_rows]

end Move

end Matrix
