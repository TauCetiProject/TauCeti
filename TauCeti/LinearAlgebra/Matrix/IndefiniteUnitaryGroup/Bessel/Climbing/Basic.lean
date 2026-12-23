/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.CellRank
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Frame.Discriminant
public import TauCeti.LinearAlgebra.Span.LeadingPairs
import Mathlib.LinearAlgebra.Matrix.Dual
import TauCeti.LinearAlgebra.Matrix.RowPad

/-!
# Cell ranks of Bessel translates whose flags climb

Let `J` be the split form of `ϱ` hyperbolic planes and the middle block `diag(1_κ, -N)`, with
frame `f = (e₀, …, e_{ϱ-1}, z)`, and let `γ` preserve `J`. Say that the flags of `f` and `γ f`
*climb* if every pair of leading coefficients `(a, b)` of a common vector at an index also occurs at
the next index. Here this is a hypothesis. Over a field it holds as soon as, for every relation
`f x = γ f y` vanishing above an index and every linear form `m` killing the frames up to it, the
coefficients shifted up by one index pair equally with `m` and `m γ`
(`TauCeti.besselPairsClimb_of_forall_sum_mul_eq`); `TauCeti.besselPairsClimb_of_addChar` derives
that from the agreement of a nontrivial additive character at the simple-root sums of unipotent
elements.

Under this hypothesis:

* a pair occurring at an index occurs at every later index
  (`TauCeti.BesselPairsClimb.pairOccursInColumnsAt_of_le`);
* if `N` is left-regular, the leading coefficients `a, b` of a common vector have equal norms,
  `a * star a = b * star b` (`TauCeti.mul_star_eq_of_pairOccursInColumnsAt_besselFrame`);
* over a field with `N ≠ 0`, a nonzero common vector `f x = γ f y` has nonzero coordinates `x l`
  and `y l` in both frames at some index `l` from which norm-one pairs occur
  (`TauCeti.exists_le_and_ne_zero_of_besselFrameMatrix_mulVec_eq`);
* over a field, when `diag(1_κ, N)` is anisotropic and `j ≤ ϱ` is the least index from which
  norm-one pairs occur, the leading minor `δ_j(γ)` of the frame Gram matrix is nonzero
  (`TauCeti.frameMinor_ne_zero_of_isLeast`);
* if moreover `N` is self-adjoint and the frame discriminant vanishes, `γ` has a cell rank
  (`TauCeti.exists_besselHasCellRank_of_besselFrameDiscriminant_eq_zero`).

## References

Adapted from `New.Filling.CharsAgree.mul_star_eq_of_pairOccursAt`,
`New.Filling.CharsAgree.mul_star_eq_of_isTopIndex`,
`New.Filling.CharsAgree.mul_star_ne_zero_of_isTopIndex`,
`New.Filling.CharsAgree.exists_coords_ne_zero_of_common_vector`,
`New.Filling.CharsAgree.leadingMinor_ne_zero` and `New.Filling.CharsAgree.exists_hasCellRank`
(`src/New/Spanning/Unfolding/Climbing.lean`) in
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, Copyright
2026 Anthropic, PBC), which descends from lsernau/grh-lean. There the climbing step is derived from
the agreement of the characters of a rational element of the unitary group over a CM field; here it
is a hypothesis on a matrix preserving the split form.
-/

public section

open Matrix

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

section CommRing

variable {K : Type*} [CommRing K] {N : K} {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}

section Pairs

variable (γ) in
/-- The flags of the frame `f` and of its image `γ f` *climb* if every pair `(a, b)` of leading
coefficients of a common vector at an index `i` also occurs at the index `i + 1`. -/
def BesselPairsClimb : Prop :=
  ∀ (a b : K) (i : Fin ϱ),
    PairOccursInColumnsAt
        ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame)ᵀ
        (γ.submatrix id besselFrame)ᵀ i.castSucc a b →
      PairOccursInColumnsAt
        ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame)ᵀ
        (γ.submatrix id besselFrame)ᵀ i.succ a b

omit [Fintype κ] in
/-- Unfolding `TauCeti.BesselPairsClimb`. -/
theorem besselPairsClimb_iff : BesselPairsClimb γ ↔
    ∀ (a b : K) (i : Fin ϱ),
      PairOccursInColumnsAt
          ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame)ᵀ
          (γ.submatrix id besselFrame)ᵀ i.castSucc a b →
        PairOccursInColumnsAt
          ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame)ᵀ
          (γ.submatrix id besselFrame)ᵀ i.succ a b :=
  Iff.rfl

omit [Fintype κ] in
/-- If the flags of `f` and `γ f` climb, a pair occurring at `j` occurs at every `l ≥ j`. -/
theorem BesselPairsClimb.pairOccursInColumnsAt_of_le (hclimb : BesselPairsClimb γ) {a b : K}
    {j l : Fin (ϱ + 1)} (hjl : j ≤ l)
    (h : PairOccursInColumnsAt
      ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame)ᵀ
      (γ.submatrix id besselFrame)ᵀ j a b) :
    PairOccursInColumnsAt
      ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame)ᵀ
      (γ.submatrix id besselFrame)ᵀ l a b :=
  (Fin.monotone_iff_le_succ (f := fun i ↦ PairOccursInColumnsAt
      ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame)ᵀ
      (γ.submatrix id besselFrame)ᵀ i a b)).2 (hclimb a b) hjl h

end Pairs

section Star

variable [StarRing K]

/-- Let `γ` preserve `J`, let `N` be left-regular and let the flags of `f` and `γ f` climb. A pair
`(a, b)` occurring at some index has `a * star a = b * star b`. -/
theorem mul_star_eq_of_pairOccursInColumnsAt_besselFrame (hN : IsLeftRegular N)
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N))
    (hclimb : BesselPairsClimb γ)
    {j : Fin (ϱ + 1)} {a b : K}
    (h : PairOccursInColumnsAt
      ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame)ᵀ
      (γ.submatrix id besselFrame)ᵀ j a b) :
    a * star a = b * star b := by
  -- The pair occurs at the last index, where the coefficients are those of `z`.
  obtain ⟨x, y, hxy, rfl, rfl, -⟩ := pairOccursInColumnsAt_besselFrame_iff.1
    (hclimb.pairOccursInColumnsAt_of_le (Fin.le_last j) h)
  exact mul_star_last_eq_of_besselFrameMatrix_mulVec_eq hN hγ hxy

end Star

end CommRing

section Field

variable {K : Type*} [Field K] {N : K} {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}

/-- Over a field, the flags of `f` and `γ f` climb as soon as, for every relation `f x = γ f y`
vanishing above `j` and every linear form `m` killing `f_i` and `γ f_i` for `i ≤ j`, the
coefficients shifted up by one index pair equally with `m`:
`Σ_a x_a m(f_{a+1}) = Σ_a y_a (m γ)(f_{a+1})`. -/
theorem besselPairsClimb_of_forall_sum_mul_eq
    (h : ∀ (j : Fin ϱ) (x y : Fin (ϱ + 1) → K) (m : BesselIndex ϱ κ → K),
      besselFrameMatrix *ᵥ x = γ *ᵥ (besselFrameMatrix *ᵥ y) →
      (∀ i, j.castSucc < i → x i = 0) → (∀ i, j.castSucc < i → y i = 0) →
      (∀ i < j.succ, m (besselFrame i) = 0) → (∀ i < j.succ, (m ᵥ* γ) (besselFrame i) = 0) →
      ∑ a : Fin ϱ, x a.castSucc * m (besselFrame a.succ) =
        ∑ a : Fin ϱ, y a.castSucc * (m ᵥ* γ) (besselFrame a.succ)) :
    BesselPairsClimb γ := by
  intro a b j hj
  refine hj.succ_of_forall_dual_apply_shift_eq fun x y hxy hxy₀ ℓ hv hw ↦ ?_
  -- The linear form `ℓ` is `z ↦ m ⬝ᵥ z` for the vector `m` representing it.
  set m : BesselIndex ϱ κ → K := (dotProductEquiv K _).symm ℓ
  have hℓ (z : BesselIndex ϱ κ → K) : ℓ z = m ⬝ᵥ z := by
    rw [← dotProductEquiv_apply_apply, LinearEquiv.apply_symm_apply]
  have hvm (i : Fin (ϱ + 1)) :
      ℓ (((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame)ᵀ i) =
        m (besselFrame i) := by
    simp [hℓ, dotProduct, Matrix.one_apply]
  have hwm (i : Fin (ϱ + 1)) : ℓ ((γ.submatrix id besselFrame)ᵀ i) = (m ᵥ* γ) (besselFrame i) := by
    simp [hℓ, vecMul, dotProduct]
  simp only [hvm, hwm]
  exact h j x y m ((sum_smul_besselFrame_eq_iff x y).1 hxy) (fun i hi ↦ (hxy₀ i hi).1)
    (fun i hi ↦ (hxy₀ i hi).2) (fun i hi ↦ hvm i ▸ hv i hi) fun i hi ↦ hwm i ▸ hw i hi

variable [StarRing K]

/-- Over a field, let `γ` preserve `J`, let `N ≠ 0`, let the flags of `f` and `γ f` climb, and let
`j` be the least index from which norm-one pairs occur. Then a common vector `f x = γ f y` with
`x ≠ 0` has nonzero coordinates `x l` and `y l` at some index `l ≥ j`. -/
theorem exists_le_and_ne_zero_of_besselFrameMatrix_mulVec_eq (hN : N ≠ 0)
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N))
    (hclimb : BesselPairsClimb γ)
    {j : ℕ} (hj : IsLeast {i | BesselNormOnePairOccursFrom i γ} j) {x y : Fin (ϱ + 1) → K}
    (hxy : besselFrameMatrix *ᵥ x = γ *ᵥ (besselFrameMatrix *ᵥ y)) (hx : x ≠ 0) :
    ∃ l : Fin (ϱ + 1), j ≤ l ∧ x l ≠ 0 ∧ y l ≠ 0 := by
  have hreg : IsLeftRegular N := (IsRegular.of_ne_zero hN).left
  obtain ⟨l, hne, -, hl⟩ := exists_pairOccursInColumnsAt_of_sum_eq
    ((sum_smul_besselFrame_eq_iff x y).2 hxy) (.inl hx)
  have hnorm := mul_star_eq_of_pairOccursInColumnsAt_besselFrame hreg hγ hclimb hl
  have hxl : x l ≠ 0 := fun h0 ↦ by
    obtain h | h := hne
    · exact h h0
    · exact h (by simpa [h0] using hnorm.symm)
  have hyl : y l ≠ 0 := fun h0 ↦ hxl (by simpa [h0] using hnorm)
  -- Scaled by `(y l)⁻¹`, the pair at `l` is `(ζ, 1)`; it occurs from `l` on and `ζ * star ζ = 1`.
  have hζ := hl.mul_left (y l)⁻¹
  rw [inv_mul_cancel₀ hyl] at hζ
  refine ⟨l, hj.2 (besselNormOnePairOccursFrom_iff.2 ⟨_, ?_, fun b hb ↦
    hclimb.pairOccursInColumnsAt_of_le (Fin.le_iff_val_le_val.2 hb) hζ⟩), hxl, hyl⟩
  simpa using mul_star_eq_of_pairOccursInColumnsAt_besselFrame hreg hγ hclimb hζ

/-- Over a field, let `γ` preserve `J`, let the flags of `f` and `γ f` climb, let `diag(1_κ, N)` be
anisotropic, and let `j ≤ ϱ` be the least index from which norm-one pairs occur. Then the leading
minor `δ_j(γ)` of the frame Gram matrix is nonzero. -/
theorem frameMinor_ne_zero_of_isLeast
    (hpos : ∀ v : κ ⊕ Unit → K, star v ⬝ᵥ middleGram (-N) *ᵥ v = 0 → v = 0)
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N))
    (hclimb : BesselPairsClimb γ) {j : Fin (ϱ + 2)}
    (hj : IsLeast {i | BesselNormOnePairOccursFrom i γ} j) (hjϱ : (j : ℕ) ≤ ϱ) :
    frameMinor (middleGram N) γ j ≠ 0 := by
  have hreg := isLeftRegular_of_anisotropic_middleGram_neg hpos
  -- Otherwise some `y ≠ 0` vanishes from `j` on, and `(Z y) a = 0` for `a < j`.
  intro h0
  rw [frameMinor_def, ← det_rowPad_lt j.is_le] at h0
  obtain ⟨y, hy0, hy⟩ := exists_mulVec_eq_zero_iff.2 h0
  obtain ⟨hlow, hhigh⟩ := (rowPad_mulVec_eq_iff _ _ _).1 hy
  -- Then `Z y = 0`, so `γ f y = f x` is a common vector, nonzero as `γ` and `f` are injective.
  obtain ⟨x, hxy⟩ := exists_besselFrameMatrix_mulVec_eq_of_frameGram_mulVec_eq_zero hpos hγ
    (frameGram_mulVec_eq_zero_of_besselNormOnePairOccursFrom hγ hj.1
      (hhigh _ (by simpa using hjϱ)) fun a ha ↦ by simpa using hlow a ha)
  have hx : x ≠ 0 := fun h ↦ hy0 <| funext fun b ↦ by
    have hEy : besselFrameMatrix *ᵥ y = 0 :=
      mulVec_injective_of_conjTranspose_mul_splitGram_middleGram_mul_eq hreg hγ
        (by rw [mulVec_zero, ← hxy, h, mulVec_zero])
    rw [← besselFrameMatrix_mulVec_apply_besselFrame (κ := κ) y b, hEy, Pi.zero_apply,
      Pi.zero_apply]
  obtain ⟨l, hjl, -, hyl⟩ :=
    exists_le_and_ne_zero_of_besselFrameMatrix_mulVec_eq hreg.ne_zero hγ hclimb hj hxy hx
  exact hyl (hhigh l (not_lt.2 hjl))

/-- **Existence of the cell rank.** Over a field, let `γ` preserve `J`, let the flags of the frame
`f` and of `γ f` climb, let `diag(1_κ, N)` be anisotropic with `N` self-adjoint, and let the frame
discriminant of `γ` vanish. Then `γ` has a cell rank. -/
theorem exists_besselHasCellRank_of_besselFrameDiscriminant_eq_zero (hN : star N = N)
    (hpos : ∀ v : κ ⊕ Unit → K, star v ⬝ᵥ middleGram (-N) *ᵥ v = 0 → v = 0)
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N))
    (hclimb : BesselPairsClimb γ) (hdisc : besselFrameDiscriminant N γ = 0) :
    ∃ j : Fin (ϱ + 2), BesselHasCellRank N j γ := by
  classical
  have hN0 : N ≠ 0 := (isLeftRegular_of_anisotropic_middleGram_neg hpos).ne_zero
  -- Norm-one pairs occur from `ϱ + 1` on, as no index reaches it; take the least such index.
  have hex : ∃ i, BesselNormOnePairOccursFrom i γ :=
    ⟨ϱ + 1, besselNormOnePairOccursFrom_iff.2
      ⟨1, by simp, fun b hb ↦ absurd hb (not_le.2 b.isLt)⟩⟩
  have hj : IsLeast {i | BesselNormOnePairOccursFrom i γ} (Nat.find hex) :=
    ⟨Nat.find_spec hex, fun _ hi ↦ Nat.find_min' hex hi⟩
  -- The two frames share a nonzero vector, so the least index is at most `ϱ`.
  obtain ⟨v, ⟨x, rfl⟩, ⟨y, hxy⟩, hv⟩ : ∃ v ∈ (besselFrameMatrix (ϱ := ϱ) (κ := κ)).mulVecLin.range,
      v ∈ (γ * besselFrameMatrix).mulVecLin.range ∧ v ≠ 0 := by
    have h := (besselFrameDiscriminant_eq_zero_iff_not_disjoint hN hpos hγ).1 hdisc
    rw [Submodule.disjoint_def] at h
    push Not at h
    exact h
  simp only [mulVecLin_apply, ← mulVec_mulVec] at hxy hv
  have hx : x ≠ 0 := fun h ↦ hv (by rw [h, mulVec_zero])
  obtain ⟨l, hjl, -⟩ :=
    exists_le_and_ne_zero_of_besselFrameMatrix_mulVec_eq hN0 hγ hclimb hj hxy.symm hx
  have hjϱ : Nat.find hex ≤ ϱ := hjl.trans (Nat.lt_succ_iff.1 l.isLt)
  refine ⟨⟨Nat.find hex, by omega⟩, ⟨hj.1, ?_, ?_⟩⟩
  · exact frameMinor_ne_zero_of_isLeast hpos hγ hclimb hj hjϱ
  · exact iff_of_false (by simpa using hjϱ) (not_not.2 hdisc)

end Field

end TauCeti
