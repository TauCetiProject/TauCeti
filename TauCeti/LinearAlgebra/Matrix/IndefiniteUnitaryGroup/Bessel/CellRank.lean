/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FramePerp
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.SharedVectors

/-!
# Cell ranks of Bessel translates

Let `J` be the split form of `ϱ` hyperbolic planes and the middle block `diag(1_κ, -N)`, with frame
`f = (e₀, …, e_{ϱ-1}, z)`, and let `S` be the Bessel subgroup (`TauCeti.besselS`), whose elements
move each `f_b` by the earlier `e_c`. A matrix `γ` has *cell rank* `j ≤ ϱ + 1`
(`TauCeti.BesselHasCellRank`) if norm-one pairs occur for `γ` from `j`
(`TauCeti.BesselNormOnePairOccursFrom`), the leading minor `δ_j(γ)` of the frame Gram matrix is
nonzero, and `j = ϱ + 1` exactly when the frame discriminant of `γ` is nonzero.

The three conditions are invariant under `γ ↦ s⁻¹ γ s'` for `s, s' ∈ S`, so each cell is a union
of double cosets `S γ S`. For the pairs, the action of `s⁻¹` on the left and of `s'` on the right
changes the two flags only by unitriangular changes of their spanning families.

## Main definitions and results

* `TauCeti.transpose_submatrix_mul_sub_mem_span_of_mem_besselS`: for `s ∈ S`, `A s f_b - A f_b` is
  a combination of the `A f_c` with `c < b`.
* `TauCeti.BesselNormOnePairOccursFrom.inv_mul_mul_of_mem_besselS`: norm-one pairs survive
  `γ ↦ s⁻¹ γ s'`.
* `TauCeti.besselFrameDiscriminant_inv_mul_mul`: the frame discriminant is invariant under
  `γ ↦ s⁻¹ γ s'`.
* `TauCeti.BesselHasCellRank`, `TauCeti.besselHasCellRank_inv_mul_mul_iff`: the cell of rank `j`
  and its stability.
* `TauCeti.besselHasCellRank_one`: for `ϱ ≥ 1` the identity has cell rank `0`.

Adapted from `New.Filling.HasCellRank` (`src/New/Spanning/Unfolding/Terms.lean`) and from
`New.NormOnePairOccursFrom.inv`, `New.NormOnePairOccursFrom.besselU_mul` and
`New.Filling.isStable_hasCellRank` (`src/New/Spanning/Unfolding/Link.lean`) in
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, which descends from
lsernau/grh-lean. There the invariance is under the unipotent group `U ⊆ S`, for isometries `γ`.
-/

public section

open Matrix Submodule

namespace Matrix

open TauCeti

variable {K : Type*} [CommRing K] {ϱ : ℕ} {κ : Type*} [Fintype κ]

/-- The leading minor of full order `ϱ + 1` is the determinant of the frame Gram matrix. -/
theorem frameMinor_last (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K)
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    frameMinor T γ (Fin.last (ϱ + 1)) = (frameGram T γ).det := by
  rw [frameMinor_def]
  exact congrArg det (by ext a b; rfl)

/-- The leading minor of order `ϱ` omits the last frame vector `z`. -/
theorem frameMinor_castSucc_last (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K)
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    frameMinor T γ (Fin.last ϱ).castSucc =
      ((frameGram T γ).submatrix Fin.castSucc Fin.castSucc).det := by
  rw [frameMinor_def]
  exact congrArg det (by ext a b; rfl)

end Matrix

namespace TauCeti

section Pairs

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [StarRing R] [DecidableEq κ] in
/-- The columns of a product at the frame are the images of the columns of the second factor. -/
private theorem transpose_submatrix_mul_besselFrame
    (A γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) :
    ((A * γ).submatrix id besselFrame)ᵀ = A.mulVecLin ∘ (γ.submatrix id besselFrame)ᵀ := by
  ext b i
  rfl

/-- An element `s` of the Bessel subgroup `S` moves each frame vector `f_b` by earlier frame
vectors; so for every matrix `A`, the vector `A s f_b - A f_b` is a combination of the `A f_c` with
`c < b`. -/
theorem transpose_submatrix_mul_sub_mem_span_of_mem_besselS
    {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} {s : unitaryGroupOf (splitGram ϱ T)}
    (hs : s ∈ besselS ϱ T) (A : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) (b : Fin (ϱ + 1)) :
    ((A * ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)).submatrix
        id besselFrame)ᵀ b - (A.submatrix id besselFrame)ᵀ b ∈
      Submodule.span R ((A.submatrix id besselFrame)ᵀ '' Set.Iio b) := by
  set S := ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
  -- The column `f_b` of `S` differs from that of `1` only at the rows `e_c` with `c < b`.
  have hcol := (mem_partialUnitriangularSubgroup_iff_frame le_rfl).1 hs b b.isLt
  have hdiff : S.col (besselFrame b) - Pi.single (besselFrame b) 1 = ∑ c : Fin ϱ,
      if (c : ℕ) < b then S (.inl c) (besselFrame b) • Pi.single (.inl c) 1 else 0 := by
    ext k
    rw [Finset.sum_apply]
    by_cases hk : ∃ c : Fin ϱ, k = .inl c ∧ (c : ℕ) < b
    · obtain ⟨c, rfl, hcb⟩ := hk
      have hne : besselFrame b ≠ .inl c := fun h ↦ by
        rw [← besselFrame_castSucc (κ := κ) c, besselFrame_injective.eq_iff] at h
        subst h
        simp at hcb
      rw [Finset.sum_eq_single c]
      · simp [hcb, hne.symm]
      · intro x _ hx
        split_ifs <;> simp [hx]
      · simp
    · push Not at hk
      have h1 : S k (besselFrame b) = _ := hcol k fun c hc ↦ hk c hc
      rw [Finset.sum_eq_zero]
      · simp [h1, Matrix.one_apply, Pi.single_apply]
      · intro x _
        split_ifs with hx
        · have : k ≠ .inl x := fun h ↦ (hk x h).not_gt hx
          simp [this]
        · rfl
  have hA (k : Fin (ϱ + 1)) :
      (A.submatrix id besselFrame)ᵀ k = A *ᵥ Pi.single (besselFrame k) 1 := by
    ext i
    simp
  have hAS : ((A * S).submatrix id besselFrame)ᵀ b = A *ᵥ S.col (besselFrame b) := by
    ext i
    rfl
  rw [hAS, hA, ← mulVec_sub, hdiff, mulVec_sum]
  refine sum_mem fun c _ ↦ ?_
  split_ifs with hcb
  · rw [mulVec_smul, ← besselFrame_castSucc (κ := κ) c, ← hA]
    exact smul_mem _ _ (subset_span ⟨c.castSucc, by simpa [Fin.lt_def] using hcb, rfl⟩)
  · rw [mulVec_zero]
    exact zero_mem _

/-- Norm-one pairs occurring for `γ` from `j` occur for `s⁻¹ γ s'`, for all elements `s` and `s'`
of the Bessel subgroup `S`. -/
theorem BesselNormOnePairOccursFrom.inv_mul_mul_of_mem_besselS
    {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} {j : ℕ} {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R}
    {s s' : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ besselS ϱ T) (hs' : s' ∈ besselS ϱ T)
    (hγ : BesselNormOnePairOccursFrom j γ) :
    BesselNormOnePairOccursFrom j
      ((((s⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) * γ *
        ((s' : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)) := by
  set S := (((s⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
    Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
  set S' := ((s' : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
  set S'' := (((s'⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
    Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
  have hS' : S * γ * S' * S'' = S * γ := by
    simp [S', S'', Matrix.mul_assoc]
  obtain ⟨c, hc, hpair⟩ := besselNormOnePairOccursFrom_iff.1 hγ
  refine besselNormOnePairOccursFrom_iff.2 ⟨c, hc, fun b hb ↦ ?_⟩
  -- Apply `s⁻¹` to the shared vector, then move the first flag back to the frame.
  have hmap := (hpair b hb).map S.mulVecLin
  rw [← transpose_submatrix_mul_besselFrame S γ, ← transpose_submatrix_mul_besselFrame S 1,
    Matrix.mul_one] at hmap
  have hleft := hmap.of_sub_mem_span fun i _ ↦ by
    simpa only [Matrix.one_mul] using
      transpose_submatrix_mul_sub_mem_span_of_mem_besselS (inv_mem hs) 1 i
  -- Move the second flag from `s⁻¹ γ` to `s⁻¹ γ s'`.
  refine (hleft.symm.of_sub_mem_span fun i _ ↦ ?_).symm
  have h := transpose_submatrix_mul_sub_mem_span_of_mem_besselS (inv_mem hs') (S * γ * S') i
  rwa [hS'] at h

end Pairs

section CellRank

variable {K : Type*} [CommRing K] [StarRing K] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The frame discriminant is invariant under `γ ↦ s⁻¹ γ s'` for `s, s'` in the Bessel subgroup
`S`. -/
theorem besselFrameDiscriminant_inv_mul_mul {N : K}
    {s s' : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))}
    (hs : s ∈ besselS ϱ (middleGram N)) (hs' : s' ∈ besselS ϱ (middleGram N))
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    besselFrameDiscriminant N
        ((((s⁻¹ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
          GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) * γ *
          ((s' : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)) =
      besselFrameDiscriminant N γ := by
  simp only [besselFrameDiscriminant_def, ← frameMinor_last, ← frameMinor_castSucc_last,
    frameMinor_inv_mul_mul hs hs' γ (Fin.last (ϱ + 1)) (Fin.is_le _),
    frameMinor_inv_mul_mul hs hs' γ (Fin.last ϱ).castSucc (Fin.is_le _)]

/-- `γ` has **cell rank** `j ≤ ϱ + 1` for the split form of `diag(1_κ, -N)`: norm-one pairs occur
for `γ` from `j`, the leading minor `δ_j(γ)` of the frame Gram matrix is nonzero, and `j = ϱ + 1`
exactly when the frame discriminant of `γ` is nonzero. -/
@[mk_iff]
structure BesselHasCellRank (N : K) (j : Fin (ϱ + 2))
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) : Prop where
  /-- For one `c` with `c * star c = 1` and every frame index `b ≥ j`, the flags of the frame and
  of its image under `γ` share a vector with leading coefficients `c` and `1` at `b`. -/
  normOnePairOccursFrom : BesselNormOnePairOccursFrom j γ
  /-- The leading minor of order `j` of the frame Gram matrix is nonzero. -/
  frameMinor_ne_zero : frameMinor (middleGram N) γ j ≠ 0
  /-- The cell rank is `ϱ + 1` exactly when the frame discriminant is nonzero. -/
  lt_iff_besselFrameDiscriminant_ne_zero : ϱ < j ↔ besselFrameDiscriminant N γ ≠ 0

/-- Having cell rank `j` is preserved by `γ ↦ s⁻¹ γ s'` for `s, s'` in the Bessel subgroup `S`. -/
theorem BesselHasCellRank.inv_mul_mul {N : K} {j : Fin (ϱ + 2)}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} (h : BesselHasCellRank N j γ)
    {s s' : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))}
    (hs : s ∈ besselS ϱ (middleGram N)) (hs' : s' ∈ besselS ϱ (middleGram N)) :
    BesselHasCellRank N j
        ((((s⁻¹ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
          GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) * γ *
          ((s' : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)) where
  normOnePairOccursFrom := h.normOnePairOccursFrom.inv_mul_mul_of_mem_besselS hs hs'
  frameMinor_ne_zero := by
    rw [frameMinor_inv_mul_mul hs hs' γ j (Fin.is_le _)]
    exact h.frameMinor_ne_zero
  lt_iff_besselFrameDiscriminant_ne_zero := by
    rw [besselFrameDiscriminant_inv_mul_mul hs hs']
    exact h.lt_iff_besselFrameDiscriminant_ne_zero

/-- **The cells are stable**: for `s, s'` in the Bessel subgroup `S`, `s⁻¹ γ s'` has cell rank `j`
if and only if `γ` does. -/
theorem besselHasCellRank_inv_mul_mul_iff {N : K} {j : Fin (ϱ + 2)}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}
    {s s' : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))}
    (hs : s ∈ besselS ϱ (middleGram N)) (hs' : s' ∈ besselS ϱ (middleGram N)) :
    BesselHasCellRank N j
        ((((s⁻¹ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
          GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) * γ *
          ((s' : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)) ↔
      BesselHasCellRank N j γ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.inv_mul_mul hs hs'⟩
  simpa [Matrix.mul_assoc] using h.inv_mul_mul (inv_mem hs) (inv_mem hs')

/-- For `ϱ ≥ 1`, the identity has cell rank `0`. -/
theorem besselHasCellRank_one [Nontrivial K] (N : K) (hϱ : 0 < ϱ) :
    BesselHasCellRank N 0 (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) := by
  have hdet (c : K) : (single (Fin.last ϱ) (Fin.last ϱ) c).det = 0 :=
    det_eq_zero_of_row_eq_zero ⟨0, by omega⟩ fun b ↦ by
      simp [Fin.ext_iff, hϱ.ne']
  have hdet' (c : K) :
      ((single (Fin.last ϱ) (Fin.last ϱ) c).submatrix Fin.castSucc Fin.castSucc).det = 0 :=
    det_eq_zero_of_row_eq_zero ⟨0, hϱ⟩ fun b ↦ by
      simp [Fin.ext_iff, hϱ.ne']
  refine ⟨besselNormOnePairOccursFrom_iff.2 ⟨1, by simp, fun b _ ↦ ?_⟩, by simp, ?_⟩
  · exact pairOccursInColumnsAt_iff.2 ⟨0, 0, rfl⟩
  · simp [besselFrameDiscriminant_def, hdet, hdet']

end CellRank

end TauCeti
