/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Frame.Discriminant
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FramePerp
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.SharedVectors
public import TauCeti.LinearAlgebra.Matrix.RowPad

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

* `TauCeti.BesselNormOnePairOccursFrom.inv_mul_mul_of_mem_besselS`: norm-one pairs survive
  `γ ↦ s⁻¹ γ s'`.
* `TauCeti.besselFrameDiscriminant_inv_mul_mul`: the frame discriminant is invariant under
  `γ ↦ s⁻¹ γ s'`.
* `TauCeti.BesselHasCellRank`, `TauCeti.besselHasCellRank_inv_mul_mul_iff`: the cell of rank `j`
  and its stability.
* `TauCeti.besselHasCellRank_zero_one`: for `ϱ ≥ 1` the identity has cell rank `0`.
* `TauCeti.besselHasCellRank_last_of_besselFrameDiscriminant_ne_zero`: if `diag(1_κ, N)` is
  anisotropic, an isometry with nonzero frame discriminant has cell rank `ϱ + 1`.
* `TauCeti.frameGram_mulVec_eq_single_of_mulVec_eq`, `TauCeti.frameMinor_eq_zero_of_mulVec_eq_zero`:
  a vector shared by the two frames is killed by the frame Gram matrix up to its `z` coefficient,
  and a kernel vector vanishing from `j` on kills `δ_j(γ)`.
* `TauCeti.BesselHasCellRank.isLeast_besselNormOnePairOccursFrom`,
  `TauCeti.BesselHasCellRank.unique`: if the frame discriminant vanishes, the cell rank is the
  least index from which norm-one pairs occur; a matrix has at most one cell rank.
* `TauCeti.BesselNormOnePairOccursFrom.of_mul_eq_one`, `TauCeti.BesselHasCellRank.of_mul_eq_one`:
  an isometry and its inverse have the same cell ranks.

Adapted from `New.Filling.HasCellRank` and `New.Filling.hasCellRank_last`
(`src/New/Spanning/Unfolding/Terms.lean`), from `New.Filling.HasCellRank.inv`,
`New.Filling.HasCellRank.le_of_termDisc_eq_zero`,
`New.Filling.HasCellRank.isLeast_normOnePairOccursFrom`, `New.Filling.HasCellRank.unique` and
`New.Filling.leadingMinor_eq_zero_of_mulVec_eq_zero`
(`src/New/Spanning/RemainingTerms/BorderedDeterminant.lean`), and from
`New.NormOnePairOccursFrom.inv`, `New.NormOnePairOccursFrom.besselU_mul` and
`New.Filling.isStable_hasCellRank` (`src/New/Spanning/Unfolding/Link.lean`) in
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, which descends from
lsernau/grh-lean. There the invariance is under the unipotent group `U ⊆ S`, for isometries `γ`.
-/

public section

open Matrix Submodule

namespace TauCeti

section Pairs

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [StarRing R] [DecidableEq κ] in
/-- The columns of a product at the frame are the images of the columns of the second factor. -/
private theorem transpose_submatrix_mul_besselFrame
    (A γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) :
    ((A * γ).submatrix id besselFrame)ᵀ = A.mulVecLin ∘ (γ.submatrix id besselFrame)ᵀ := by
  funext b i
  -- The matrices are used as the families of their rows, as in `BesselNormOnePairOccursFrom`, so
  -- the goal is type-correct only up to unfolding `Matrix`, and `rw` and `simp` cannot see the
  -- composition. State the entry of `A * γ` at `f_b` explicitly.
  change (A * γ) i (besselFrame b) = (A *ᵥ fun k ↦ γ k (besselFrame b)) i
  simp only [Matrix.mul_apply, mulVec, dotProduct]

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
theorem besselHasCellRank_zero_one [Nontrivial K] (N : K) (hϱ : 0 < ϱ) :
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

/-- If the form `diag(1_κ, N)` is anisotropic, an isometry `γ` of the split form of
`diag(1_κ, -N)` with nonzero frame discriminant has cell rank `ϱ + 1`. -/
theorem besselHasCellRank_last_of_besselFrameDiscriminant_ne_zero {N : K} (hN : star N = N)
    (hpos : ∀ v : κ ⊕ Unit → K, star v ⬝ᵥ middleGram (-N) *ᵥ v = 0 → v = 0)
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N))
    (h : besselFrameDiscriminant N γ ≠ 0) : BesselHasCellRank N (Fin.last (ϱ + 1)) γ where
  normOnePairOccursFrom := besselNormOnePairOccursFrom_iff.2
    ⟨1, by simp, fun b hb ↦ absurd hb (by simpa using b.isLt)⟩
  frameMinor_ne_zero := by
    rw [frameMinor_last]
    exact fun hZ ↦ h (besselFrameDiscriminant_eq_zero_of_det_eq_zero hN hpos hγ hZ)
  lt_iff_besselFrameDiscriminant_ne_zero := iff_of_true (by simp) h

end CellRank

section Uniqueness

variable {K : Type*} [CommRing K] [StarRing K] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- If a combination `f x` of the frame equals a combination `γ f x'` of its image, then the frame
Gram matrix of `γ` maps `x'` to `-N x_z` at the last index and to `0` elsewhere. -/
theorem frameGram_mulVec_eq_single_of_mulVec_eq {N : K}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} {x x' : Fin (ϱ + 1) → K}
    (h : (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame *ᵥ x =
      γ.submatrix id besselFrame *ᵥ x') :
    frameGram (middleGram N) γ *ᵥ x' = Pi.single (Fin.last ϱ) (-N * x (Fin.last ϱ)) := by
  have hE : (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix (Equiv.refl _) besselFrame :=
    rfl
  have hγ : γ.submatrix id besselFrame =
      γ * (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix (Equiv.refl _)
        besselFrame := by
    rw [mul_submatrix_one]
    rfl
  rw [hE] at h
  rw [← frameColumns_gram, ← mulVec_mulVec, ← hγ, ← h, mulVec_mulVec, besselFrame_selfGram,
    single_mulVec_eq]
  ext a
  simp [Pi.single_apply]

omit [StarRing K] [DecidableEq κ] in
/-- If the frame Gram matrix of `γ` kills a nonzero `x` whose coefficients vanish from the index
`j` on, the leading minor `δ_j(γ)` vanishes. -/
theorem frameMinor_eq_zero_of_mulVec_eq_zero [IsDomain K]
    {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K} {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}
    {j : Fin (ϱ + 2)} {x : Fin (ϱ + 1) → K} (hx : x ≠ 0) (hZx : frameGram T γ *ᵥ x = 0)
    (habove : ∀ b : Fin (ϱ + 1), (j : ℕ) ≤ b → x b = 0) : frameMinor T γ j = 0 := by
  have hpad : rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j) (frameGram T γ) *ᵥ x = 0 :=
    (rowPad_mulVec_eq_iff _ x 0).2 ⟨fun i _ ↦ by rw [hZx],
      fun i hi ↦ habove i (not_lt.1 hi)⟩
  rw [frameMinor_def, ← det_rowPad_lt]
  exact exists_mulVec_eq_zero_iff.1 ⟨x, hx, hpad⟩

namespace BesselHasCellRank

variable {N : K} {j : Fin (ϱ + 2)} {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}

/-- A cell rank of a matrix with vanishing frame discriminant is at most `ϱ`. -/
theorem le_of_besselFrameDiscriminant_eq_zero (h : BesselHasCellRank N j γ)
    (hdisc : besselFrameDiscriminant N γ = 0) : (j : ℕ) ≤ ϱ :=
  not_lt.1 fun hlt ↦ h.lt_iff_besselFrameDiscriminant_ne_zero.1 hlt hdisc

/-- If the frame discriminant of `γ` vanishes, a cell rank `j` of `γ` is the least index from which
norm-one pairs occur for `γ`. -/
theorem isLeast_besselNormOnePairOccursFrom [IsDomain K] (h : BesselHasCellRank N j γ)
    (hdisc : besselFrameDiscriminant N γ = 0) :
    IsLeast {i : ℕ | BesselNormOnePairOccursFrom i γ} j := by
  have hj := h.le_of_besselFrameDiscriminant_eq_zero hdisc
  refine ⟨h.normOnePairOccursFrom, fun i hi ↦ not_lt.1 fun hij ↦ h.frameMinor_ne_zero ?_⟩
  -- The vector shared at `i < j` gives a nonzero `x'` killed by the frame Gram matrix.
  obtain ⟨x, x', hxx', -, hx'i, habove⟩ :=
    BesselNormOnePairOccursFrom.exists_mulVec_eq (b := ⟨i, by omega⟩) hi le_rfl
  have hlast : x (Fin.last ϱ) = 0 :=
    (habove (Fin.last ϱ) (Fin.mk_lt_mk.2 (by omega))).1
  refine frameMinor_eq_zero_of_mulVec_eq_zero (x := x') (fun h0 ↦ by simp [h0] at hx'i) ?_
    fun b hb ↦ (habove b (Fin.mk_lt_mk.2 (by omega))).2
  rw [frameGram_mulVec_eq_single_of_mulVec_eq hxx', hlast, mul_zero, Pi.single_zero]

/-- A matrix has at most one cell rank. -/
theorem unique [IsDomain K] (h : BesselHasCellRank N j γ) {j' : Fin (ϱ + 2)}
    (h' : BesselHasCellRank N j' γ) : j = j' := by
  by_cases hdisc : besselFrameDiscriminant N γ = 0
  · exact Fin.ext ((h.isLeast_besselNormOnePairOccursFrom hdisc).unique
      (h'.isLeast_besselNormOnePairOccursFrom hdisc))
  · have := h.lt_iff_besselFrameDiscriminant_ne_zero.2 hdisc
    have := h'.lt_iff_besselFrameDiscriminant_ne_zero.2 hdisc
    omega

end BesselHasCellRank

/-- If norm-one pairs occur for `γ` from `j` and `γ' γ = 1`, they occur for `γ'` from `j`: apply
`γ'` to a shared vector and scale by `star c`. -/
theorem BesselNormOnePairOccursFrom.of_mul_eq_one {j : ℕ}
    {γ γ' : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} (h : BesselNormOnePairOccursFrom j γ)
    (hγ : γ' * γ = 1) : BesselNormOnePairOccursFrom j γ' := by
  have hF (A : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) (v : Fin (ϱ + 1) → K) :
      A.submatrix id besselFrame *ᵥ v =
        A *ᵥ ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame *ᵥ
          v) := by
    rw [mulVec_mulVec]
    congr 1
    rw [show (id : BesselIndex ϱ κ → BesselIndex ϱ κ) = Equiv.refl _ from rfl, mul_submatrix_one]
    rfl
  obtain ⟨c, hc, hpair⟩ := besselNormOnePairOccursFrom_iff.1 h
  refine besselNormOnePairOccursFrom_iff.2 ⟨star c, by rw [star_star, mul_comm, hc], fun b hb ↦ ?_⟩
  obtain ⟨x, x', hsum, hxb, hx'b, habove⟩ :=
    pairOccursInColumnsAt_iff_exists_sum_eq.1 (hpair b hb)
  have hxx' : (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame *ᵥ x =
      γ.submatrix id besselFrame *ᵥ x' := by
    simpa [mulVec_eq_sum] using hsum
  have key : (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame *ᵥ
      (star c • x') = γ'.submatrix id besselFrame *ᵥ (star c • x) := by
    rw [mulVec_smul, mulVec_smul, hF γ', hxx', hF γ, mulVec_mulVec, hγ, one_mulVec]
  refine pairOccursInColumnsAt_iff_exists_sum_eq.2 ⟨star c • x', star c • x, ?_,
    by simp [hx'b], by simp [hxb, mul_comm, hc], fun i hi ↦ by simp [habove i hi]⟩
  have e (A : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) (v : Fin (ϱ + 1) → K) :
      ∑ i, v i • (A.submatrix id besselFrame)ᵀ i = A.submatrix id besselFrame *ᵥ v := by
    ext k
    simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [e, e]
  exact key

/-- If `J γ' = γᴴ J` for the hermitian split form `J` of `diag(1_κ, -N)` (for instance `γ' = γ⁻¹`
for an isometry `γ`), the frame Gram matrix of `γ'` is the conjugate transpose of that of `γ`. -/
theorem frameGram_eq_conjTranspose_of_splitGram_mul_eq {N : K} (hN : star N = N)
    {γ γ' : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}
    (h : splitGram ϱ (middleGram N) * γ' = γᴴ * splitGram ϱ (middleGram N)) :
    frameGram (middleGram N) γ' = (frameGram (middleGram N) γ)ᴴ := by
  have hJ : (splitGram ϱ (middleGram (κ := κ) N))ᴴ = splitGram ϱ (middleGram N) :=
    (isHermitian_hyperbolicGram (isHermitian_middleGram hN)).eq
  ext a b
  rw [frameGram_apply, conjTranspose_apply, frameGram_apply, h, ← hJ, ← conjTranspose_mul,
    conjTranspose_apply, hJ]

/-- A cell rank of `γ` is one of `γ'` if `γ' γ = 1` and `J γ' = γᴴ J`: for an isometry `γ`, the
cell ranks of `γ` and `γ⁻¹` agree. -/
theorem BesselHasCellRank.of_mul_eq_one {N : K} (hN : star N = N) {j : Fin (ϱ + 2)}
    {γ γ' : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} (h : BesselHasCellRank N j γ)
    (hγ : γ' * γ = 1) (hJ : splitGram ϱ (middleGram N) * γ' = γᴴ * splitGram ϱ (middleGram N)) :
    BesselHasCellRank N j γ' := by
  have hZ := frameGram_eq_conjTranspose_of_splitGram_mul_eq hN hJ
  refine ⟨h.normOnePairOccursFrom.of_mul_eq_one hγ, ?_, ?_⟩
  · rw [frameMinor_def, hZ, ← conjTranspose_submatrix, det_conjTranspose, star_ne_zero,
      ← frameMinor_def]
    exact h.frameMinor_ne_zero
  · rw [h.lt_iff_besselFrameDiscriminant_ne_zero, besselFrameDiscriminant_def,
      besselFrameDiscriminant_def, hZ, ← conjTranspose_submatrix, det_conjTranspose,
      det_conjTranspose, star_star, star_star, mul_comm (star _), mul_comm (star _ : K) _]

end Uniqueness

end TauCeti
