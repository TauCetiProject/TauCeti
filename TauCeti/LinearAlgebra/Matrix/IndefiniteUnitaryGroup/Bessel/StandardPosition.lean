/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FramePerp
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Position.Group
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Position.Witt
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Bessel.Group
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Existence
import TauCeti.LinearAlgebra.Matrix.RowCol
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# The standard position in the split unitary group

Let `J` be the split form `TauCeti.splitGram ϱ (TauCeti.middleGram 1)`: `ϱ` hyperbolic planes,
the identity form on `X₀ = K^κ` and a line of norm `-1`. The standard frame
(`TauCeti.besselFrameMatrix`) and inclusion of `X₀` (`TauCeti.besselInclusionMatrix`) form a
position of `U(κ)` in `U(J)` (`TauCeti.isUnitaryPosition_besselFrameMatrix`). Over a field whose
involution is not the identity, Witt's theorem carries every position whose last vector has norm
`-1` to this one (`TauCeti.IsUnitaryPosition.exists_mul_eq_besselFrameMatrix`). For a stationary
position for `J` with last-vector norm `-1`, this gives the candidate point for a large Bessel
period; that the period is large there needs further estimates, not part of this file.

At such a point `x`, the Bessel group acts on the position as Laplace's method needs: for `u` in
the unipotent Bessel group and `h ∈ U(κ)`, `u ι(h) - 1` lowers the standard flag and induces
`h - 1` on `X₀` (`TauCeti.lowersFlag_and_inducesModFlag_besselFrameMatrix`), so
`x⁻¹ (u ι(h) - 1) x` lowers the flag of `v` and induces `h - 1` on the image of `i₀`
(`TauCeti.lowersFlag_and_inducesModFlag_conj_of_mul_eq_besselFrameMatrix`).

## Main results

* `TauCeti.isUnitaryPosition_besselFrameMatrix`,
  `TauCeti.IsUnitaryPosition.exists_mul_eq_besselFrameMatrix`,
  `TauCeti.IsUnitaryPosition.exists_mul_eq_besselFrameMatrix_of_invertible_two`: the standard
  position, and carrying every position of norm `-1` to it (via Witt's theorem when `star ≠ id`,
  or by direct hyperbolic frame completion whenever `2` is invertible).
* `TauCeti.splitInclusion_mul_besselFrameMatrix`: `ι(h)` fixes the frame.
* `TauCeti.splitInclusion_mem_frameFixingSubgroup`: `ι(U(κ))` lies in the subgroup fixing the frame.
* `TauCeti.lowersFlag_besselFrameMatrix_of_mem_besselU`,
  `TauCeti.sub_one_mul_besselInclusionMatrix_of_mem_besselU`: for `u` in `U`, `u - 1` maps the
  frame and `X₀` into the span of the `e_a`, lowering the frame's flag.
* `TauCeti.lowersFlag_and_inducesModFlag_besselFrameMatrix`,
  `TauCeti.lowersFlag_and_inducesModFlag_conj_of_mul_eq_besselFrameMatrix`: the action of
  `u ι(h)` on the standard position, and on a position carried to it.
* `TauCeti.LowersFlag.apply_besselFrame_eq_zero`: a matrix lowering the standard flag vanishes at
  `(i, besselFrame b)` whenever `b.val ≤ splitLevel i`.
* `TauCeti.mem_positionGroup_besselFrameMatrix_iff`,
  `TauCeti.mem_positionGroup_iff_exists_frameEquiv_mul_eq`: when `N` is left-regular, the position
  group of the standard frame equals the Bessel group `besselU * ι(U(κ))`, and for any `y` pulling
  `splitGram ϱ (middleGram N)` back to `J` and carrying `v` to the standard frame,
  `positionGroup J v` is the `frameEquiv`-image of the Bessel group.

Adapted from the first half of
`New.DiscreteSeries.IsPosition.exists_mul_eq_frameCols_and_besselLength_le` in
`grh/src/New/Spanning/Bessel/LargeFunction.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), where the position is given in sign coordinates, and from
`New.DiscreteSeries.exists_sub_one_mul_frameCols_eq`, `exists_sub_one_mul_definiteCols_eq`,
`lowersFlag_besselPairHom`, `inducesOn_besselPairHom`, `exists_besselGraph_fst_eq` (the source for
the standard-frame argument in `TauCeti.mem_positionGroup_besselFrameMatrix_iff`), and
`exists_besselPairHom_fst_eq` in the same file, stated there for the group `R` written in the
frame of signs.
-/

public section

open Matrix

namespace TauCeti

variable {K : Type*} [Field K] [StarRing K] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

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
    rw [besselFrameMatrix_selfGram, single_apply_of_ne]
    tauto
  gram_last := Or.inr <| by rw [besselFrameMatrix_selfGram]; simp
  isometry := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, apply_ite star]
  orthogonal := by
    ext i a
    induction a using Fin.lastCases <;> simp [Matrix.mul_apply]

/-- **Carrying a position to the standard frame.** Over a field whose involution is not the
identity, every position `(v, i₀)` of `U(κ)` in `U(splitGram ϱ (middleGram 1))` whose last vector
has norm `-1` is carried by some `x` of that group to the standard frame and inclusion. -/
theorem IsUnitaryPosition.exists_mul_eq_besselFrameMatrix (hσ : ∃ z : K, star z ≠ z)
    {v : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) K} {i₀ : Matrix (BesselIndex ϱ κ) κ K}
    (hP : IsUnitaryPosition (splitGram ϱ (middleGram (κ := κ) (1 : K))) 1 ϱ v i₀)
    (h : (vᴴ * splitGram ϱ (middleGram (κ := κ) (1 : K)) * v) (Fin.last ϱ) (Fin.last ϱ) = -1) :
    ∃ x : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : K))),
      ((x : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) * i₀ =
          besselInclusionMatrix ∧
        ((x : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) * v =
          besselFrameMatrix :=
  hP.exists_mul_eq_of_gram_last_eq hσ
    (isHermitian_hyperbolicGram (isHermitian_middleGram (by simp)))
    ((isUnit_iff_isUnit_det _).mp (isUnit_splitGram ϱ (isUnit_middleGram isUnit_one)))
    (mulVec_injective_iff_isUnit.mpr isUnit_one) (isUnitaryPosition_besselFrameMatrix K ϱ κ)
    (by rw [h, besselFrameMatrix_selfGram]; simp)

/-- **Carrying a position to the standard frame when `2` is invertible.** Over any field with `2`
invertible (including `ℝ`), every position `(v, i₀)` of `U(κ)` in `U(splitGram ϱ (middleGram 1))`
whose last vector has norm `-1` is carried by some `x` of that group to the standard frame and
inclusion, constructed by completing the first `ϱ` columns of `v` to a hyperbolic frame with core
`[i₀, v_last]` (`TauCeti.IsotropicSplitting.exists_dual_isotropic`). -/
theorem IsUnitaryPosition.exists_mul_eq_besselFrameMatrix_of_invertible_two [Invertible (2 : K)]
    {v : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) K} {i₀ : Matrix (BesselIndex ϱ κ) κ K}
    (hP : IsUnitaryPosition (splitGram ϱ (middleGram (κ := κ) (1 : K))) 1 ϱ v i₀)
    (h : (vᴴ * splitGram ϱ (middleGram (κ := κ) (1 : K)) * v) (Fin.last ϱ) (Fin.last ϱ) = -1) :
    ∃ x : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : K))),
      ((x : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) * i₀ =
          besselInclusionMatrix ∧
        ((x : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) * v =
          besselFrameMatrix := by
  let T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K := middleGram (κ := κ) (1 : K)
  let J₁ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K := splitGram ϱ T
  have hJ₁ : J₁.IsHermitian := isHermitian_hyperbolicGram (isHermitian_middleGram (by simp))
  let k : Matrix (BesselIndex ϱ κ) (Fin ϱ) K := v.submatrix id Fin.castSucc
  let u := replicateCol Unit (v.col (Fin.last ϱ))
  let ι := fromCols i₀ u
  have hkk : kᴴ * J₁ * k = 0 :=
    conjTranspose_submatrix_mul_mul_eq_zero hP.conjTranspose_mul_mul_submatrix_eq_zero
  have hιι : ιᴴ * J₁ * ι = T := by
    rw [hJ₁.conjTranspose_fromCols_mul_mul_fromCols, hP.isometry]
    have h0 : i₀ᴴ * J₁ * u = 0 := Matrix.ext fun i _ ↦ congrFun₂ hP.orthogonal i (Fin.last ϱ)
    have h1 : uᴴ * J₁ * u = -1 := by
      ext _ _
      rw [Matrix.conjTranspose_replicateCol_mul_mul_replicateCol]
      rw [Matrix.conjTranspose_mul_mul_apply] at h
      simpa using h
    rw [h0, h1, conjTranspose_zero]; ext (i | _) (j | _) <;> simp [T]
  have hkι : kᴴ * J₁ * ι = 0 := by
    rw [Matrix.mul_fromCols]
    have h1 : kᴴ * J₁ * i₀ = 0 :=
      conjTranspose_submatrix_mul_mul_eq_zero (hP.conjTranspose_mul_mul_eq_zero hJ₁)
    have h2 : kᴴ * J₁ * u = 0 :=
      Matrix.ext fun a _ ↦ congrFun₂ hP.submatrix_conjTranspose_mul_mul_eq_zero a (Fin.last ϱ)
    rw [h1, h2, Matrix.fromCols_zero]
  have hk_left : ∃ L : Matrix (Fin ϱ) (BesselIndex ϱ κ) K, L * k = 1 := by
    obtain ⟨L, -, hL⟩ := hP.exists_mul_eq_zero_and_mul_submatrix_eq_one (by simp)
    exact ⟨L, hL⟩
  have huJ₁ : IsUnit J₁ := isUnit_splitGram ϱ (isUnit_middleGram isUnit_one)
  obtain ⟨l, hll, hlk, hιl⟩ := IsotropicSplitting.exists_dual_isotropic hJ₁ huJ₁
    (isUnit_middleGram isUnit_one) hk_left hkk hιι hkι
  let gM : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K := fromCols k (fromCols ι l)
  have hgM : gMᴴ * J₁ * gM = J₁ := by
    dsimp only [gM]
    rw [hJ₁.conjTranspose_fromCols_mul_mul_fromCols, Matrix.mul_fromCols,
      hJ₁.conjTranspose_fromCols_mul_mul_fromCols, hkk, hkι,
      hJ₁.conjTranspose_mul_mul_eq_one_of_eq_one hlk, hιι, hιl, hll]
    simp only [J₁, hyperbolicGram_eq_fromBlocks,
      Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_zero,
      conjTranspose_one]
  let g : unitaryGroupOf J₁ := unitaryGroupOf.ofMatrix huJ₁ gM hgM
  have hinv : (((g⁻¹ : unitaryGroupOf J₁) : GL (BesselIndex ϱ κ) K) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) * gM = 1 := by
    rw [Subgroup.coe_inv, ← unitaryGroupOf.val_ofMatrix huJ₁ gM hgM]
    exact Units.inv_mul (g : GL (BesselIndex ϱ κ) K)
  have hgi : gM * besselInclusionMatrix = i₀ := by ext r j; simp [gM, Matrix.mul_apply, ι]
  have hgv : gM * besselFrameMatrix = v := by
    ext r a; induction a using Fin.lastCases <;> simp [gM, Matrix.mul_apply, k, ι, u]
  refine ⟨g⁻¹, ?_, ?_⟩
  · rw [← hgi, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  · rw [← hgv, ← Matrix.mul_assoc, hinv, Matrix.one_mul]

/-- If `Y` lowers the standard Bessel flag `besselFrameMatrix`, then `Y i (besselFrame b) = 0`
whenever `b.val ≤ splitLevel i`. -/
theorem LowersFlag.apply_besselFrame_eq_zero {R : Type*} [Semiring R]
    {Y : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R} {σ : R}
    (hY : LowersFlag (besselFrameMatrix (ϱ := ϱ) (κ := κ)) Y σ)
    {i : BesselIndex ϱ κ} {b : Fin (ϱ + 1)} (hb : b.val ≤ splitLevel i) :
    Y i (besselFrame b) = 0 := by
  obtain ⟨N', hN'tri, hN'eq, -⟩ := lowersFlag_iff.mp hY
  rw [mul_besselFrameMatrix, besselFrameMatrix_eq_submatrix] at hN'eq
  have hentry : Y i (besselFrame b) =
      ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id
        (besselFrame ∘ Fin.castSucc) * N') i b := by
    simpa [Matrix.submatrix_submatrix] using congrFun₂ hN'eq i b
  rw [hentry]
  rcases i with a | j
  · rw [splitLevel_inl] at hb
    simp [Matrix.mul_apply, Matrix.one_apply, besselFrame_castSucc, hN'tri a b hb]
  · refine Matrix.submatrix_one_mul_apply_eq_zero N' (fun ⟨a, ha⟩ ↦ ?_) b
    simp [besselFrame_castSucc] at ha

section CommRing

variable {R : Type*} [CommRing R] [StarRing R]

/-- `ι(h)` fixes the frame vectors. -/
@[simp↓]
theorem splitInclusion_mul_besselFrameMatrix (N : R) (h : unitaryGroup κ R) :
    ((splitInclusion ϱ N h : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) * besselFrameMatrix = besselFrameMatrix := by
  ext (a | (i | ⟨⟩) | a) b <;> induction b using Fin.lastCases <;>
    simp [Matrix.mul_apply, Matrix.one_apply]

/-- `ι(U(κ))` fixes the Bessel frame. -/
theorem splitInclusion_mem_frameFixingSubgroup (N : R) (h : unitaryGroup κ R) :
    splitInclusion ϱ N h ∈ frameFixingSubgroup ϱ (middleGram (κ := κ) N) := by
  rw [mem_frameFixingSubgroup_iff_mul_frameColumns, ← besselFrameMatrix_eq_submatrix,
    splitInclusion_mul_besselFrameMatrix]

/- `⌜g⌝` is the matrix of an element `g` of `GL (BesselIndex ϱ κ) R`. -/
local notation "⌜" g "⌝" =>
  ((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)

variable {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} {u : unitaryGroupOf (splitGram ϱ T)} {N : R}
  {w : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))}

/-- `u - 1` vanishes at every entry `(i, j)` with `level j ≤ level i`, for `u` in `U`. -/
private theorem sub_one_apply_eq_zero_of_mem_besselU (hu : u ∈ besselU ϱ T)
    {i j : BesselIndex ϱ κ} (hij : splitLevel j ≤ splitLevel i) : (⌜u⌝ - 1) i j = 0 :=
  sub_eq_zero.2 ((mem_besselU_iff_forall_le _ _).1 hu i j hij)

/-- For `u` in the unipotent Bessel group, `u - 1` maps each `x_i` into the span of the `e_a`. -/
theorem sub_one_mul_besselInclusionMatrix_of_mem_besselU (hu : u ∈ besselU ϱ T) :
    (⌜u⌝ - 1) * besselInclusionMatrix =
      besselIsotropicFrameMatrix (ϱ := ϱ) (κ := κ) *
        Matrix.of fun a i ↦ (⌜u⌝ - 1) (Sum.inl a) (Sum.inr (Sum.inl (Sum.inl i))) := by
  ext (a | i) j
  · simp [Matrix.mul_apply]
  · simpa [Matrix.mul_apply] using sub_one_apply_eq_zero_of_mem_besselU hu
      ((splitLevel_middle _).trans_le
        (le_splitLevel_of_forall_inl le_rfl fun _ h ↦ (Sum.inr_ne_inl h).elim))

/-- For `u` in the unipotent Bessel group, `u - 1` maps each frame vector `f_b` into the span of
the `e_a` with `a < b`, with sum `σ = ∑_a u (e_a, f_{a+1})`. -/
theorem lowersFlag_besselFrameMatrix_of_mem_besselU (hu : u ∈ besselU ϱ T) :
    LowersFlag besselFrameMatrix (⌜u⌝ - 1)
      (∑ a : Fin ϱ, ⌜u⌝ (Sum.inl a) (besselFrame a.succ)) := by
  refine lowersFlag_iff.mpr ⟨Matrix.of fun a b ↦ (⌜u⌝ - 1) (Sum.inl a) (besselFrame b),
    fun a b hab ↦ sub_one_apply_eq_zero_of_mem_besselU hu (by simpa using hab), ?_, ?_⟩
  · ext (a | i) b
    · simp [Matrix.mul_apply]
    · simpa [Matrix.mul_apply] using sub_one_apply_eq_zero_of_mem_besselU hu
        ((splitLevel_besselFrame b).trans_le (Nat.lt_succ_iff.1 b.isLt) |>.trans
          (le_splitLevel_of_forall_inl le_rfl fun _ h ↦ (Sum.inr_ne_inl h).elim))
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply_ne, sub_zero]
    exact fun h ↦ by simpa using congrArg splitLevel h

/-- **The Bessel group lowers the standard flag.** For `w` in the unipotent Bessel group and
`h ∈ U(κ)`, `w ι(h) - 1` lowers the flag of the standard frame, with sum
`σ = ∑_a w (e_a, f_{a+1})`, and induces `h - 1` on the standard inclusion of `X₀`. -/
theorem lowersFlag_and_inducesModFlag_besselFrameMatrix (hw : w ∈ besselU ϱ (middleGram N))
    (h : unitaryGroup κ R) :
    LowersFlag besselFrameMatrix (⌜w * splitInclusion ϱ N h⌝ - 1)
        (∑ a : Fin ϱ, ⌜w⌝ (Sum.inl a) (besselFrame a.succ)) ∧
      InducesModFlag besselFrameMatrix besselInclusionMatrix (⌜w * splitInclusion ϱ N h⌝ - 1)
        ((h : Matrix κ κ R) - 1) := by
  have hι : LowersFlag besselFrameMatrix (⌜splitInclusion ϱ N h⌝ - 1) 0 :=
    lowersFlag_iff.mpr ⟨0, fun _ _ _ ↦ rfl, by
      rw [Matrix.sub_mul, splitInclusion_mul_besselFrameMatrix, Matrix.one_mul, sub_self,
        Matrix.mul_zero], by simp⟩
  obtain ⟨C, hC⟩ : ∃ C, ⌜w⌝ * besselInclusionMatrix - besselInclusionMatrix =
      (besselFrameMatrix (ϱ := ϱ) (κ := κ)).submatrix id Fin.castSucc * C :=
    ⟨_, by rw [← besselIsotropicFrameMatrix_eq_submatrix,
      ← sub_one_mul_besselInclusionMatrix_of_mem_besselU hw, Matrix.sub_mul,
      Matrix.one_mul]⟩
  refine ⟨by simpa using (lowersFlag_besselFrameMatrix_of_mem_besselU hw).mul_sub_one hι,
    inducesModFlag_iff.mpr ⟨C * (h : Matrix κ κ R), ?_⟩⟩
  rw [Units.val_mul, Matrix.sub_mul, Matrix.mul_assoc, splitInclusion_mul_besselInclusionMatrix,
    ← Matrix.mul_assoc, eq_add_of_sub_eq hC]
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

/-- **The Bessel group at a point carrying a position to the standard one.** If `x` carries the
position `(v, i₀)` to the standard frame and inclusion (as in
`TauCeti.IsUnitaryPosition.exists_mul_eq_besselFrameMatrix`) and `x' x = 1`, then for `w` in the
unipotent Bessel group and `h ∈ U(κ)`, `x' (w ι(h) - 1) x` lowers the flag of `v`, with sum
`σ = ∑_a w (e_a, f_{a+1})`, and induces `h - 1` on the image of `i₀`. -/
theorem lowersFlag_and_inducesModFlag_conj_of_mul_eq_besselFrameMatrix
    {x x' : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R} (hx : x' * x = 1)
    {v : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) R} {i₀ : Matrix (BesselIndex ϱ κ) κ R}
    (hv : x * v = besselFrameMatrix) (hi : x * i₀ = besselInclusionMatrix)
    (hw : w ∈ besselU ϱ (middleGram N)) (h : unitaryGroup κ R) :
    LowersFlag v (x' * (⌜w * splitInclusion ϱ N h⌝ - 1) * x)
        (∑ a : Fin ϱ, ⌜w⌝ (Sum.inl a) (besselFrame a.succ)) ∧
      InducesModFlag v i₀ (x' * (⌜w * splitInclusion ϱ N h⌝ - 1) * x)
        ((h : Matrix κ κ R) - 1) := by
  obtain ⟨h₁, h₂⟩ := lowersFlag_and_inducesModFlag_besselFrameMatrix hw h
  rw [← hv] at h₁ h₂
  rw [← hi] at h₂
  exact ⟨h₁.conj_of_mul hx, h₂.conj_of_mul hx⟩

/-- **The position group of the standard frame is the Bessel group.** When `N` is left-regular,
an element `g` of `U(splitGram ϱ (middleGram N))` lies in
`positionGroup (splitGram ϱ (middleGram N)) besselFrameMatrix` (that is, `g - 1` lowers the flag of
the standard frame) if and only if `g = w * ι(h)` for some `w` in the unipotent Bessel group and
`h ∈ U(κ)`. -/
theorem mem_positionGroup_besselFrameMatrix_iff (hN : IsLeftRegular N)
    {g : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))} :
    g ∈ positionGroup (splitGram ϱ (middleGram (κ := κ) N)) besselFrameMatrix ↔
      ∃ w ∈ besselU ϱ (middleGram N), ∃ h : unitaryGroup κ R, g = w * splitInclusion ϱ N h := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := mem_positionGroup_iff.mp hg
    let e := splitGramGrading κ ϱ N
    have hmem : e.unitaryGroupEquiv g ∈ gradedBesselGroup κ (2 * ϱ + 1) N := by
      rw [mem_gradedBesselGroup_iff]
      intro i b hb0 hib
      have hb_le : b.val ≤ ϱ := by rw [gradedGrade_inr] at hb0; omega
      let b' : Fin (ϱ + 1) := ⟨b.val, by omega⟩
      have hb'_eq : gradedSplitEquiv κ ϱ (.inr b) = besselFrame b' :=
        gradedSplitEquiv_inr_eq_besselFrame hb_le
      have hle : b'.val ≤ splitLevel (gradedSplitEquiv κ ϱ i) := by
        have hli := two_mul_splitLevel_gradedSplitEquiv ϱ i
        have hlb := two_mul_splitLevel_gradedSplitEquiv (X := κ) ϱ (.inr b)
        rw [hb'_eq, splitLevel_besselFrame] at hlb
        omega
      have hentry := hσ.apply_besselFrame_eq_zero hle
      rw [Matrix.sub_apply, sub_eq_zero, ← hb'_eq] at hentry
      simpa [e, Matrix.Grading.coe_unitaryGroupEquiv, Matrix.one_apply] using hentry
    obtain ⟨u, hu, h, hgh⟩ := exists_mem_gradedUnipotent_mul_gradedInclusion hN hmem
    refine ⟨e.unitaryGroupEquiv.symm u,
      splitGramGrading_unitaryGroupEquiv_symm_mem_besselU_iff.mpr hu, h, ?_⟩
    apply e.unitaryGroupEquiv.injective
    rw [map_mul, MulEquiv.apply_symm_apply,
      splitGramGrading_unitaryGroupEquiv_splitInclusion, hgh]
  · rintro ⟨w, hw, h, rfl⟩
    exact mem_positionGroup_iff.mpr ⟨_, (lowersFlag_and_inducesModFlag_besselFrameMatrix hw h).1⟩

/-- **Characterization of a position group via the Bessel group.** When `N` is left-regular, if `y`
pulls `splitGram ϱ (middleGram N)` back to `J` and carries `v` to `besselFrameMatrix`, then
`g ∈ positionGroup J v` if and only if `g` is the `frameEquiv hy`-image of `w * ι(h)` for some
`w ∈ besselU ϱ (middleGram N)` and `h ∈ U(κ)`. -/
theorem mem_positionGroup_iff_exists_frameEquiv_mul_eq (hN : IsLeftRegular N)
    {J : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R}
    {y : GL (BesselIndex ϱ κ) R}
    (hy : star (y : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *
      splitGram ϱ (middleGram (κ := κ) N) * y = J)
    {v : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) R}
    (hv : (y : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) * v = besselFrameMatrix)
    {g : unitaryGroupOf J} :
    g ∈ positionGroup J v ↔
      ∃ w ∈ besselU ϱ (middleGram N), ∃ h : unitaryGroup κ R,
        unitaryGroupOf.frameEquiv hy (w * splitInclusion ϱ N h) = g := by
  conv_lhs => rw [← (unitaryGroupOf.frameEquiv hy).apply_symm_apply g]
  rw [frameEquiv_mem_positionGroup_iff hy, hv, mem_positionGroup_besselFrameMatrix_iff hN]
  exact exists_congr fun w ↦ and_congr_right fun _ ↦ exists_congr fun h ↦
    (unitaryGroupOf.frameEquiv hy).symm_apply_eq.trans eq_comm

end CommRing

end TauCeti
