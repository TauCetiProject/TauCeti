/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FramePerp
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Position.Witt
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Position.Group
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
  `TauCeti.IsUnitaryPosition.exists_mul_eq_besselFrameMatrix`: the standard position, and Witt's
  theorem carrying every position of norm `-1` to it.
* `TauCeti.splitInclusion_mul_besselFrameMatrix`,
  `TauCeti.splitInclusion_mul_besselInclusionMatrix`: `ι(h)` fixes the frame and acts by `h` on
  `X₀`.
* `TauCeti.lowersFlag_besselFrameMatrix_of_mem_besselU`,
  `TauCeti.sub_one_mul_besselInclusionMatrix_of_mem_besselU`: for `u` in `U`, `u - 1` maps the
  frame and `X₀` into the span of the `e_a`, lowering the frame's flag.
* `TauCeti.lowersFlag_and_inducesModFlag_besselFrameMatrix`,
  `TauCeti.lowersFlag_and_inducesModFlag_conj_of_mul_eq_besselFrameMatrix`: the action of
  `u ι(h)` on the standard position, and on a position carried to it.

Adapted from the first half of
`New.DiscreteSeries.IsPosition.exists_mul_eq_frameCols_and_besselLength_le` in
`grh/src/New/Spanning/Bessel/LargeFunction.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), where the position is given in sign coordinates, and from
`New.DiscreteSeries.exists_sub_one_mul_frameCols_eq`, `exists_sub_one_mul_definiteCols_eq`,
`lowersFlag_besselPairHom` and `inducesOn_besselPairHom` in the same file, stated there for the
group `R` written in the frame of signs.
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
  hP.exists_mul_eq_of_gram_last_eq hσ (isHermitian_splitGram (isHermitian_middleGram (by simp)))
    ((isUnit_iff_isUnit_det _).mp (isUnit_splitGram ϱ (isUnit_middleGram isUnit_one)))
    (mulVec_injective_iff_isUnit.mpr isUnit_one) (isUnitaryPosition_besselFrameMatrix K ϱ κ)
    (by rw [h, besselFrameMatrix_selfGram]; simp)

section SplitInclusion

variable {R : Type*} [CommRing R] [StarRing R]

/-- `ι(h)` fixes the frame vectors. -/
theorem splitInclusion_mul_besselFrameMatrix (N : R) (h : unitaryGroup κ R) :
    ((splitInclusion ϱ N h : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) * besselFrameMatrix = besselFrameMatrix := by
  ext (a | (i | ⟨⟩) | a) b <;> induction b using Fin.lastCases <;>
    simp [Matrix.mul_apply, Matrix.one_apply]

/-- `ι(h)` acts by `h` on the `x_i`. -/
theorem splitInclusion_mul_besselInclusionMatrix (N : R) (h : unitaryGroup κ R) :
    ((splitInclusion ϱ N h : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) * besselInclusionMatrix =
      besselInclusionMatrix * (h : Matrix κ κ R) := by
  ext (a | (i | ⟨⟩) | a) j <;> simp [Matrix.mul_apply]

end SplitInclusion

section BesselGroup

/- `⌜g⌝` is the matrix of an element `g` of `GL (BesselIndex ϱ κ) K`. -/
local notation "⌜" g "⌝" =>
  ((g : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)

variable {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K} {u : unitaryGroupOf (splitGram ϱ T)} {N : K}
  {w : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))}

omit [Fintype κ] [DecidableEq κ] in
/-- Every basis vector off the `e_a` has level at least `ϱ`. -/
private theorem le_splitLevel_inr (i : (κ ⊕ Unit) ⊕ Fin ϱ) :
    ϱ ≤ splitLevel (Sum.inr i : BesselIndex ϱ κ) := by
  rcases i with (i | ⟨⟩) | c <;> simp only [splitLevel_middle, splitLevel_eStar] <;> omega

/-- `u - 1` vanishes at every entry `(i, j)` with `level j ≤ level i`, for `u` in `U`. -/
private theorem sub_one_apply_eq_zero_of_mem_besselU (hu : u ∈ besselU ϱ T)
    {i j : BesselIndex ϱ κ} (hij : splitLevel j ≤ splitLevel i) : (⌜u⌝ - 1) i j = 0 :=
  sub_eq_zero.2 ((mem_besselU_iff_forall_le _ _).1 hu i j hij)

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
          (le_splitLevel_inr i))
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply_ne, sub_zero]
    exact fun h ↦ by simpa using congrArg splitLevel h

/-- For `u` in the unipotent Bessel group, `u - 1` maps each `x_i` into the span of the `e_a`. -/
theorem sub_one_mul_besselInclusionMatrix_of_mem_besselU (hu : u ∈ besselU ϱ T) :
    (⌜u⌝ - 1) * besselInclusionMatrix =
      (besselFrameMatrix (ϱ := ϱ) (κ := κ)).submatrix id Fin.castSucc *
        Matrix.of fun a i ↦ (⌜u⌝ - 1) (Sum.inl a) (Sum.inr (Sum.inl (Sum.inl i))) := by
  ext (a | i) j
  · simp [Matrix.mul_apply]
  · simpa [Matrix.mul_apply] using sub_one_apply_eq_zero_of_mem_besselU hu
      ((splitLevel_middle _).trans_le (le_splitLevel_inr i))

/-- **The Bessel group lowers the standard flag.** For `w` in the unipotent Bessel group and
`h ∈ U(κ)`, `w ι(h) - 1` lowers the flag of the standard frame, with sum
`σ = ∑_a w (e_a, f_{a+1})`, and induces `h - 1` on the standard inclusion of `X₀`. -/
theorem lowersFlag_and_inducesModFlag_besselFrameMatrix (hw : w ∈ besselU ϱ (middleGram N))
    (h : unitaryGroup κ K) :
    LowersFlag besselFrameMatrix (⌜w * splitInclusion ϱ N h⌝ - 1)
        (∑ a : Fin ϱ, ⌜w⌝ (Sum.inl a) (besselFrame a.succ)) ∧
      InducesModFlag besselFrameMatrix besselInclusionMatrix (⌜w * splitInclusion ϱ N h⌝ - 1)
        ((h : Matrix κ κ K) - 1) := by
  have hι : LowersFlag besselFrameMatrix (⌜splitInclusion ϱ N h⌝ - 1) 0 :=
    lowersFlag_iff.mpr ⟨0, fun _ _ _ ↦ rfl, by
      rw [Matrix.sub_mul, splitInclusion_mul_besselFrameMatrix, Matrix.one_mul, sub_self,
        Matrix.mul_zero], by simp⟩
  obtain ⟨C, hC⟩ : ∃ C, ⌜w⌝ * besselInclusionMatrix - besselInclusionMatrix =
      (besselFrameMatrix (ϱ := ϱ) (κ := κ)).submatrix id Fin.castSucc * C :=
    ⟨_, by rw [← sub_one_mul_besselInclusionMatrix_of_mem_besselU hw, Matrix.sub_mul,
      Matrix.one_mul]⟩
  refine ⟨by simpa using (lowersFlag_besselFrameMatrix_of_mem_besselU hw).mul_sub_one hι,
    inducesModFlag_iff.mpr ⟨C * (h : Matrix κ κ K), ?_⟩⟩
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
    {x x' : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} (hx : x' * x = 1)
    {v : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) K} {i₀ : Matrix (BesselIndex ϱ κ) κ K}
    (hv : x * v = besselFrameMatrix) (hi : x * i₀ = besselInclusionMatrix)
    (hw : w ∈ besselU ϱ (middleGram N)) (h : unitaryGroup κ K) :
    LowersFlag v (x' * (⌜w * splitInclusion ϱ N h⌝ - 1) * x)
        (∑ a : Fin ϱ, ⌜w⌝ (Sum.inl a) (besselFrame a.succ)) ∧
      InducesModFlag v i₀ (x' * (⌜w * splitInclusion ϱ N h⌝ - 1) * x)
        ((h : Matrix κ κ K) - 1) := by
  obtain ⟨h₁, h₂⟩ := lowersFlag_and_inducesModFlag_besselFrameMatrix hw h
  rw [← hv] at h₁ h₂
  rw [← hi] at h₂
  exact ⟨h₁.of_mul hx, h₂.of_mul hx⟩

end BesselGroup

end TauCeti
