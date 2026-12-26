/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.OpenCell
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.FrameGram
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FramePerp
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Basic
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.QuasiReflection

/-!
# Bessel frame Gram fibers

On the open cell the cross Gram matrix of the standard frame and its translate classifies the
isometry up to the pointwise stabilizer of the frame on each side. The open-cell condition
ensures that the combined frame has nonsingular Gram matrix, so Witt extension applies to a
map that fixes the first frame and carries one translated frame to the other
(`TauCeti.frameGram_eq_iff_exists_mul_mul_of_mem_besselOpenCell`).

Inversion of the isometry replaces the frame Gram matrix by its conjugate transpose, so it
preserves the discriminant that defines the open cell (`TauCeti.gramDisc_frameGram_inv`). Left
multiplication by an element of the Bessel subgroup preserves it too, since the leading principal
minors of the frame Gram matrix are invariant (`TauCeti.gramDisc_frameGram_mul_of_mem_besselS`).

The fiber description is that of `New.RealPlace.exists_eq_mul_gramSection_mul` in
`grh/src/New/Spanning/Bessel/GramSection.lean` of lsernau/grh-lean at `72fead1`.
-/

public section

open Matrix

namespace TauCeti

section Discriminant

variable {𝕜 : Type*} [SeminormedCommRing 𝕜] [StarRing 𝕜] {r : ℕ} {κ : Type*} [Fintype κ]
  [DecidableEq κ] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) 𝕜}

/-- For the split form of a hermitian `T`, inversion preserves the discriminant of the frame Gram
matrix. -/
theorem gramDisc_frameGram_inv [NormedStarGroup 𝕜] (hT : T.IsHermitian) (N : ℝ)
    (g : unitaryGroupOf (splitGram r T)) :
    gramDisc N (frameGram T ((g⁻¹).val : Matrix (BesselIndex r κ) (BesselIndex r κ) 𝕜)) =
      gramDisc N (frameGram T (g.val : Matrix (BesselIndex r κ) (BesselIndex r κ) 𝕜)) := by
  rw [frameGram_inv hT, gramDisc_conjTranspose]

/-- Left multiplication by an element of the Bessel subgroup preserves the discriminant of the frame
Gram matrix. -/
theorem gramDisc_frameGram_mul_of_mem_besselS (N : ℝ) {s : unitaryGroupOf (splitGram r T)}
    (hs : s ∈ besselS r T) (γ : Matrix (BesselIndex r κ) (BesselIndex r κ) 𝕜) :
    gramDisc N (frameGram T ((s.val : Matrix (BesselIndex r κ) (BesselIndex r κ) 𝕜) * γ)) =
      gramDisc N (frameGram T γ) := by
  have h (j : Fin (r + 2)) : frameMinor T
      ((s.val : Matrix (BesselIndex r κ) (BesselIndex r κ) 𝕜) * γ) j = frameMinor T γ j := by
    have := frameMinor_inv_mul_mul (s := s⁻¹) (s' := 1) (inv_mem hs) (one_mem _) γ j
      (by have := j.is_le; omega)
    simpa only [inv_inv, OneMemClass.coe_one, Units.val_one, Matrix.mul_one] using this
  simp only [gramDisc_def, ← frameMinor_last, ← frameMinor_castSucc_last, h]

end Discriminant

section Fiber

variable {r : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "T" => middleGram (κ := κ) (1 : ℂ)
local notation "J" => splitGram r T
local notation "G" => unitaryGroupOf J
local notation "S" => frameFixingSubgroup r T
local notation "mat" => fun g : G ↦ (g.val : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ)
local notation "E" => Matrix.submatrix (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ)
  (Equiv.refl _) (besselFrame (ϱ := r) (κ := κ))

private theorem frameColumns_gram_pair_eq {g h : G}
    (heq : frameGram T (mat g) = frameGram T (mat h)) :
    (fromCols E (mat g * E))ᴴ * J * fromCols E (mat g * E) =
      (fromCols E (mat h * E))ᴴ * J * fromCols E (mat h * E) := by
  have hT : Tᴴ = T := (isHermitian_middleGram (by simp)).eq
  have hblock (x : G) : (fromCols E (mat x * E))ᴴ * J * fromCols E (mat x * E) =
      fromBlocks (frameGram T 1) (frameGram T (mat x)) (frameGram T (mat x))ᴴ (frameGram T 1) := by
    have h := conjTranspose_besselFramePairMatrix_mul_splitGram_mul T
      (mem_unitaryGroupOf_iff.1 x.property)
    rwa [besselFramePairMatrix_def, besselFrameMatrix_eq_submatrix, hT] at h
  rw [hblock g, hblock h, heq]

private theorem frameColumns_gram_pair_det_ne_zero (g : G)
    (hg : frameGram T (mat g) ∈ TauCeti.Matrix.besselOpenCell ℂ r) :
    ((fromCols E (mat g * E))ᴴ * J * fromCols E (mat g * E)).det ≠ 0 := by
  rw [det_conjTranspose_fromCols_mul_mul_fromCols_mul_of_frame
      (isHermitian_hyperbolicGram (isHermitian_middleGram (by simp)))
      (mem_unitaryGroupOf_iff.1 g.property) besselFrame_selfGram besselFrame_selfGram,
    frameColumns_gram, one_mul, one_mul]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (TauCeti.Matrix.det_mul_star_sub_ne_zero_of_mem_besselOpenCell hg)

/-- On the Bessel open cell, the Gram fiber of `g` is exactly the double coset of `g` by the
pointwise frame stabilizer. -/
theorem frameGram_eq_iff_exists_mul_mul_of_mem_besselOpenCell (g h : G)
    (hg : frameGram T (mat g) ∈ TauCeti.Matrix.besselOpenCell ℂ r) :
    frameGram T (mat g) = frameGram T (mat h) ↔
      ∃ a ∈ S, ∃ b ∈ S, h = a * g * b := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · let A := fromCols E (mat g * E)
    let B := fromCols E (mat h * E)
    have hab := frameColumns_gram_pair_eq heq
    have hdet : (Aᴴ * J * A).Nonsingular :=
      Matrix.nonsingular_iff_det_ne_zero.2 (frameColumns_gram_pair_det_ne_zero g hg)
    have hdet' : (Bᴴ * J * B).Nonsingular := hab ▸ hdet
    have hJu : IsUnit J := isUnit_iff_exists_inv.2 ⟨J, splitGram_middleGram_one_mul_self⟩
    obtain ⟨a, -, ha⟩ := unitaryGroupOf.exists_mem_mul_eq_of_conjTranspose_mul_mul_eq
      ⟨Complex.I, by
        intro he
        have him := congrArg Complex.im he
        norm_num [Complex.star_def] at him⟩
      (isHermitian_hyperbolicGram (isHermitian_middleGram (by simp)))
      (Nondegenerate.of_det_ne_zero ((isUnit_iff_isUnit_det _).mp hJu).ne_zero).separatingLeft
      (fun _ _ _ ↦ Subgroup.mem_top _)
      (mulVec_injective_iff.2 hdet.linearIndependent_col_of_mul)
      (mulVec_injective_iff.2 hdet'.linearIndependent_col_of_mul) hab
    have hcols : mat a * fromCols E (mat g * E) = fromCols E (mat h * E) := ha
    rw [Matrix.mul_fromCols, Matrix.fromCols_ext_iff] at hcols
    have ha₁ : mat (a * g) * E = mat h * E := by
      simpa only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc] using hcols.2
    refine ⟨a, mem_frameFixingSubgroup_iff_mul_frameColumns.2 hcols.1,
      (a * g)⁻¹ * h, mem_frameFixingSubgroup_iff_mul_frameColumns.2 ?_, ?_⟩
    · simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc]
      rw [← ha₁, ← Matrix.mul_assoc, Subgroup.coe_inv, Units.inv_mul, Matrix.one_mul]
    · rw [← mul_assoc, mul_inv_cancel, one_mul]
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact (frameGram_mul_of_mem_frameFixingSubgroup ha hb g).symm

end Fiber

end TauCeti
