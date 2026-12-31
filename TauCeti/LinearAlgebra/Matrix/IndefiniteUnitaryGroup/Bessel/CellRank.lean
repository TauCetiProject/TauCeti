/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Frame.Discriminant
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FramePerp
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.SharedVectors.Basic
import TauCeti.Algebra.GroupWithZero.Pi
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.CornerMinor
import TauCeti.LinearAlgebra.Matrix.RowCol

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
* `TauCeti.besselHasCellRank_last_of_besselFrameDiscriminant_ne_zero`: if `N` is self-adjoint and
  `diag(1_κ, N)` is anisotropic, an isometry with nonzero frame discriminant has cell rank `ϱ + 1`.
* `TauCeti.BesselNormOnePairOccursFrom.besselFrameDiscriminant_eq_zero`: for self-adjoint `N`,
  norm-one pairs from an index `i ≤ ϱ` force the frame discriminant to vanish.
* `TauCeti.BesselHasCellRank.isLeast_besselNormOnePairOccursFrom`,
  `TauCeti.BesselHasCellRank.unique`: for self-adjoint `N`, the cell rank is the least index from
  which norm-one pairs occur; a matrix has at most one cell rank.
* `TauCeti.BesselHasCellRank.apply_last_eq_zero_of_mulVec_eq_zero`: over an integral domain, if `γ`
  has a cell rank, every kernel vector of the translated frame matrix has last coordinate zero.
* `TauCeti.BesselHasCellRank.of_mul_eq_one`, `TauCeti.besselHasCellRank_inv_iff`: for
  self-adjoint `N`, an isometry and its inverse have the same cell ranks.

Adapted from `New.Filling.HasCellRank` and `New.Filling.hasCellRank_last`
(`src/New/Spanning/Unfolding/Terms.lean`), from `New.Filling.HasCellRank.inv`,
`New.Filling.HasCellRank.le_of_termDisc_eq_zero`,
`New.Filling.HasCellRank.isLeast_normOnePairOccursFrom` and `New.Filling.HasCellRank.unique`
(`src/New/Spanning/RemainingTerms/BorderedDeterminant.lean`), and from
`New.NormOnePairOccursFrom.besselU_mul` and
`New.Filling.isStable_hasCellRank` (`src/New/Spanning/Unfolding/Link.lean`) in
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, which descends from
lsernau/grh-lean. There the invariance is under the unipotent group `U ⊆ S`, for isometries `γ`.
-/

public section

open Matrix Submodule

namespace TauCeti

section Pairs

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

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
  rw [← transpose_submatrix_id_mul S γ besselFrame, ← transpose_submatrix_id_mul S 1 besselFrame,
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

/-- If `N` is self-adjoint and the form `diag(1_κ, N)` is anisotropic, an isometry `γ` of the split
form of `diag(1_κ, -N)` with nonzero frame discriminant has cell rank `ϱ + 1`. -/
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

/-- For self-adjoint `N`, if norm-one pairs occur for `γ` from an index `i ≤ ϱ`, the frame
discriminant of `γ` vanishes. -/
theorem BesselNormOnePairOccursFrom.besselFrameDiscriminant_eq_zero {N : K} (hN : star N = N)
    {i : ℕ} {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}
    (h : BesselNormOnePairOccursFrom i γ) (hi : i ≤ ϱ) : besselFrameDiscriminant N γ = 0 := by
  obtain ⟨x, x', hxx', hx, hx', -⟩ := h.exists_mulVec_eq (b := Fin.last ϱ) (by simpa using hi)
  -- `Z x' = -N x_z` at `z` and `x'_z = 1`, so Cramer's rule at `z` gives `det Z = -N x_z d`.
  have hZ : frameGram (middleGram N) γ *ᵥ x' = Pi.single (Fin.last ϱ) (-N * x (Fin.last ϱ)) := by
    simpa using frameGram_mulVec_eq_single_of_mulVec_eq (middleGram N) hxx'
  have hdet : (frameGram (middleGram N) γ).det = -N * x (Fin.last ϱ) *
      ((frameGram (middleGram N) γ).submatrix Fin.castSucc Fin.castSucc).det := by
    have h1 := det_mul_apply_eq_mul_det_updateCol_of_mulVec_eq_smul (i := Fin.last ϱ)
      (hZ.trans (Pi.smul_single_one _ _).symm)
    rwa [hx', mul_one, det_updateCol_last_single] at h1
  simp only [besselFrameDiscriminant_def, hdet, star_mul', star_neg, hN]
  linear_combination
    (N ^ 2 * ((frameGram (middleGram N) γ).submatrix Fin.castSucc Fin.castSucc).det *
      star ((frameGram (middleGram N) γ).submatrix Fin.castSucc Fin.castSucc).det) * hx

namespace BesselHasCellRank

variable {N : K} {j : Fin (ϱ + 2)} {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}

/-- A cell rank of a matrix with vanishing frame discriminant is at most `ϱ`. -/
theorem le_of_besselFrameDiscriminant_eq_zero (h : BesselHasCellRank N j γ)
    (hdisc : besselFrameDiscriminant N γ = 0) : (j : ℕ) ≤ ϱ :=
  not_lt.1 fun hlt ↦ h.lt_iff_besselFrameDiscriminant_ne_zero.1 hlt hdisc

/-- If the frame discriminant of `γ` vanishes, a cell rank `j` of `γ` is the least index from which
norm-one pairs occur for `γ`. -/
private theorem isLeast_besselNormOnePairOccursFrom_of_besselFrameDiscriminant_eq_zero
    [IsDomain K] (h : BesselHasCellRank N j γ) (hdisc : besselFrameDiscriminant N γ = 0) :
    IsLeast {i : ℕ | BesselNormOnePairOccursFrom i γ} j := by
  have hj := h.le_of_besselFrameDiscriminant_eq_zero hdisc
  refine ⟨h.normOnePairOccursFrom, fun i hi ↦ not_lt.1 fun hij ↦ h.frameMinor_ne_zero ?_⟩
  -- The vector shared at `i < j` gives a nonzero `x'` killed by the frame Gram matrix.
  obtain ⟨x, x', hxx', -, hx'i, habove⟩ :=
    BesselNormOnePairOccursFrom.exists_mulVec_eq (b := ⟨i, by omega⟩) hi le_rfl
  have hlast : x (Fin.last ϱ) = 0 :=
    (habove (Fin.last ϱ) (Fin.mk_lt_mk.2 (by omega))).1
  refine frameMinor_eq_zero_of_mulVec_eq_zero (x := x') (fun h0 ↦ by simp [h0] at hx'i)
    (fun a _ ↦ ?_) fun b hb ↦ (habove b (Fin.mk_lt_mk.2 (by omega))).2
  rw [frameGram_mulVec_eq_single_of_mulVec_eq _ hxx', hlast, mul_zero, Pi.single_zero,
    Pi.zero_apply]

/-- For self-adjoint `N`, a cell rank `j` of `γ` is the least index from which norm-one pairs occur
for `γ`. -/
theorem isLeast_besselNormOnePairOccursFrom [IsDomain K] (hN : star N = N)
    (h : BesselHasCellRank N j γ) : IsLeast {i : ℕ | BesselNormOnePairOccursFrom i γ} j := by
  by_cases hdisc : besselFrameDiscriminant N γ = 0
  · exact h.isLeast_besselNormOnePairOccursFrom_of_besselFrameDiscriminant_eq_zero hdisc
  -- Otherwise `j = ϱ + 1`, and pairs from any `i ≤ ϱ` would make the discriminant vanish.
  have hj := h.lt_iff_besselFrameDiscriminant_ne_zero.2 hdisc
  have := j.isLt
  refine ⟨h.normOnePairOccursFrom, fun i hi ↦ not_lt.1 fun hij ↦ hdisc ?_⟩
  exact BesselNormOnePairOccursFrom.besselFrameDiscriminant_eq_zero hN hi (by omega)

/-- A matrix has at most one cell rank. -/
theorem unique [IsDomain K] (h : BesselHasCellRank N j γ) {j' : Fin (ϱ + 2)}
    (h' : BesselHasCellRank N j' γ) : j = j' := by
  by_cases hdisc : besselFrameDiscriminant N γ = 0
  · exact Fin.ext
      ((h.isLeast_besselNormOnePairOccursFrom_of_besselFrameDiscriminant_eq_zero hdisc).unique
        (h'.isLeast_besselNormOnePairOccursFrom_of_besselFrameDiscriminant_eq_zero hdisc))
  · have := h.lt_iff_besselFrameDiscriminant_ne_zero.2 hdisc
    have := h'.lt_iff_besselFrameDiscriminant_ne_zero.2 hdisc
    omega

/-- Over an integral domain, if `γ` has a cell rank, every kernel vector of the translated Bessel
frame matrix has last coordinate zero. -/
theorem apply_last_eq_zero_of_mulVec_eq_zero [IsDomain K] (h : BesselHasCellRank N j γ)
    {x : Fin (ϱ + 1) → K}
    (hx : (γ * besselFrameMatrix) *ᵥ x = 0) : x (Fin.last ϱ) = 0 := by
  have hx' : γ.submatrix id besselFrame *ᵥ x = 0 := by
    rw [submatrix_besselFrame_mulVec, mulVec_mulVec, hx]
  by_cases hj : ϱ < (j : ℕ)
  · -- At full order the frame Gram matrix kills `x` and has nonzero determinant.
    have hGram := frameGram_mulVec_eq_single_of_mulVec_eq (middleGram N) (x := 0) (x' := x)
      (γ := γ) (by rw [mulVec_zero, hx'])
    rw [Pi.zero_apply, mul_zero, Pi.single_zero] at hGram
    by_contra hne
    exact h.frameMinor_ne_zero (frameMinor_eq_zero_of_mulVec_eq_zero
      (fun h0 ↦ hne (by rw [h0, Pi.zero_apply])) (fun a _ ↦ congrFun hGram a)
      fun b hb ↦ absurd b.isLt (by omega))
  -- Use the pair `f y = γ f y'` at the last index to cancel the last coordinate of `x`, then a
  -- second shared vector to cancel the other coordinates from `j` on.
  obtain ⟨y, y', hy, hyc, hy', -⟩ :=
    h.normOnePairOccursFrom.exists_mulVec_eq (b := Fin.last ϱ) (by simpa using hj)
  obtain ⟨u, u', hu, hu', hzero⟩ :=
    h.normOnePairOccursFrom.exists_mulVec_eq_and_apply_eq (x (Fin.last ϱ) • y' - x)
  have hulast : u (Fin.last ϱ) = 0 :=
    (hzero ϱ (fun a ha ↦ by simp [Fin.last_le_iff.1 ha, hy']) (Fin.last ϱ) le_rfl).1
  let v := x (Fin.last ϱ) • y - u
  let w := x (Fin.last ϱ) • y' - x - u'
  have hvw : (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame *ᵥ v =
      γ.submatrix id besselFrame *ᵥ w := by
    simp only [v, w, mulVec_sub, mulVec_smul, hy, hu, hx', sub_zero]
  -- The coefficients `w` vanish from `j` on, and the first `j` rows of the Gram matrix kill `w`.
  have hw : w = 0 := by
    by_contra hne
    refine h.frameMinor_ne_zero (frameMinor_eq_zero_of_mulVec_eq_zero hne (fun a ha ↦ ?_)
      fun a ha ↦ by simp [w, hu' a ha])
    have hlast : a ≠ Fin.last ϱ := by
      rintro rfl
      exact hj (by simpa using ha)
    rw [frameGram_mulVec_eq_single_of_mulVec_eq _ hvw, Pi.single_eq_of_ne hlast]
  have hv : v = 0 := by
    refine mulVec_besselFrameMatrix_mulVec_injective (κ := κ)
      (mulVec_injective_of_isUnit isUnit_one) ?_
    simp only [← submatrix_besselFrame_mulVec, hvw, hw, mulVec_zero]
  have hxy : x (Fin.last ϱ) * y (Fin.last ϱ) = 0 := by
    simpa only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hulast, sub_zero, Pi.zero_apply]
      using congrFun hv (Fin.last ϱ)
  rw [← mul_one (x (Fin.last ϱ)), ← hyc, ← mul_assoc, hxy, zero_mul]

end BesselHasCellRank

end Uniqueness

section Inverse

variable {K : Type*} [CommRing K] [StarRing K] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- For self-adjoint `N`, a cell rank of `γ` is one of `γ'` if `γ' γ = 1` and `J γ' = γᴴ J`. -/
theorem BesselHasCellRank.of_mul_eq_one {N : K} (hN : star N = N) {j : Fin (ϱ + 2)}
    {γ γ' : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} (h : BesselHasCellRank N j γ)
    (hγ : γ' * γ = 1) (hJ : splitGram ϱ (middleGram N) * γ' = γᴴ * splitGram ϱ (middleGram N)) :
    BesselHasCellRank N j γ' where
  normOnePairOccursFrom := h.normOnePairOccursFrom.of_mul_eq_one hγ
  frameMinor_ne_zero := by
    rw [frameMinor_eq_star_of_splitGram_mul_eq (isHermitian_middleGram hN) hJ, star_ne_zero]
    exact h.frameMinor_ne_zero
  lt_iff_besselFrameDiscriminant_ne_zero := by
    rw [besselFrameDiscriminant_eq_of_splitGram_mul_eq hN hJ]
    exact h.lt_iff_besselFrameDiscriminant_ne_zero

/-- For self-adjoint `N`, an isometry `γ` of the split form `J` of `diag(1_κ, -N)` and its inverse
have the same cell ranks. -/
theorem besselHasCellRank_inv_iff {N : K} (hN : star N = N) {j : Fin (ϱ + 2)}
    {γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))} :
    BesselHasCellRank N j (((γ⁻¹ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
        GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) ↔
      BesselHasCellRank N j ((γ : GL (BesselIndex ϱ κ) K) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) := by
  have hJ := mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf γ.property
  have hJ' := mul_val_eq_star_val_inv_mul_of_mem_unitaryGroupOf γ.property
  rw [star_eq_conjTranspose] at hJ hJ'
  simp only [InvMemClass.coe_inv]
  exact ⟨fun h ↦ h.of_mul_eq_one hN (Units.mul_inv _) hJ',
    fun h ↦ h.of_mul_eq_one hN (Units.inv_mul _) hJ⟩

end Inverse

end TauCeti
