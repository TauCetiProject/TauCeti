/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
public import Mathlib.Analysis.Complex.Basic
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.FrameGram
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Basic
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Witt

/-!
# Bessel frame Gram fibers

On the open cell the cross Gram matrix of the standard frame and its translate classifies the
isometry up to the pointwise stabilizer of the frame on each side. The open-cell condition
ensures that the combined frame has nonsingular Gram matrix, so Witt extension applies to a
map that fixes the first frame and carries one translated frame to the other.

The fiber description is that of `New.RealPlace.exists_eq_mul_gramSection_mul` in
`grh/src/New/Spanning/Bessel/GramSection.lean` of lsernau/grh-lean at `72fead1`.
-/

public section

open Matrix

namespace TauCeti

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
  have hJ : Matrix.IsHermitian J := isHermitian_splitGram (isHermitian_middleGram (by simp))
  have hg : star (mat g) * J * mat g = J := mem_unitaryGroupOf_iff.1 g.property
  have hh : star (mat h) * J * mat h = J := mem_unitaryGroupOf_iff.1 h.property
  rw [hJ.conjTranspose_fromCols_mul_mul_fromCols,
    hJ.conjTranspose_fromCols_mul_mul_fromCols, frameColumns_gram, frameColumns_gram, heq,
    conjTranspose_mul_mul_mul_of_star_mul_mul_eq hg,
    conjTranspose_mul_mul_mul_of_star_mul_mul_eq hh]

private theorem frameColumns_gram_pair_det_ne_zero (g : G)
    (hd : ‖((frameGram T (mat g)).submatrix Fin.castSucc Fin.castSucc).det‖ <
        ‖(frameGram T (mat g)).det‖) :
    ((fromCols E (mat g * E))ᴴ * J * fromCols E (mat g * E)).det ≠ 0 := by
  have hself : Eᴴ * J * E = single (Fin.last r) (Fin.last r) (-1 : ℂ) := by
    simpa only [middleGram_inr_inr] using frameColumns_gram_self (ϱ := r) T
  rw [det_conjTranspose_fromCols_mul_mul_fromCols_mul_of_frame
      (isHermitian_splitGram (isHermitian_middleGram (by simp)))
      (mem_unitaryGroupOf_iff.1 g.property) hself hself, frameColumns_gram, one_mul, one_mul]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (sub_ne_zero.mpr ?_)
  simpa only [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
    ne_eq, Complex.ofReal_inj] using
    (pow_lt_pow_left₀ hd (norm_nonneg _) (by decide : 2 ≠ 0)).ne'

/-- If the last principal cofactor of the frame Gram matrix is strictly smaller in norm than
its determinant, the Gram fiber is exactly the double coset of the pointwise frame stabilizer.
The strict inequality is the open-cell condition in terms of minors. -/
theorem frameGram_eq_iff_exists_mul_mul_of_norm_minor_lt (g h : G)
    (hd : ‖((frameGram T (mat g)).submatrix Fin.castSucc Fin.castSucc).det‖ <
        ‖(frameGram T (mat g)).det‖) :
    frameGram T (mat g) = frameGram T (mat h) ↔
      ∃ a ∈ S, ∃ b ∈ S, h = a * g * b := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · let A := fromCols E (mat g * E)
    let B := fromCols E (mat h * E)
    have hab := frameColumns_gram_pair_eq heq
    have hdet : (Aᴴ * J * A).Nonsingular :=
      Matrix.nonsingular_iff_det_ne_zero.2 (frameColumns_gram_pair_det_ne_zero g hd)
    have hdet' : (Bᴴ * J * B).Nonsingular := hab ▸ hdet
    obtain ⟨a, ha⟩ := exists_unitaryGroupOf_mul_eq_of_gram_eq
      (isHermitian_splitGram (isHermitian_middleGram (by simp)))
      (isUnit_iff_exists_inv.2 ⟨J, splitGram_middleGram_one_mul_self⟩)
      ⟨Complex.I, by
        intro he
        have him := congrArg Complex.im he
        norm_num [Complex.star_def] at him⟩
      hdet.linearIndependent_col_of_mul hdet'.linearIndependent_col_of_mul hab
    have hcols : mat a * fromCols E (mat g * E) = fromCols E (mat h * E) := ha
    rw [Matrix.mul_fromCols, Matrix.fromCols_ext_iff] at hcols
    have ha₁ : mat (a * g) * E = mat h * E := by
      simpa only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc] using hcols.2
    refine ⟨a, mem_frameFixingSubgroup_iff_mul_frameColumns.2 hcols.1,
      (a * g)⁻¹ * h, mem_frameFixingSubgroup_iff_mul_frameColumns.2 ?_, ?_⟩
    · have hcancel : mat ((a * g)⁻¹) * mat (a * g) = 1 := by
        rw [← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one,
          Matrix.GeneralLinearGroup.coe_one]
      simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc]
      rw [← ha₁, ← Matrix.mul_assoc, hcancel, Matrix.one_mul]
    · rw [← mul_assoc, mul_inv_cancel, one_mul]
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact (frameGram_mul_of_mem_frameFixingSubgroup ha hb g).symm

/-- The open-cell Gram fiber is the double coset of the pointwise frame stabilizer, using the
last diagonal entry of the inverse as the open-cell test. -/
theorem frameGram_eq_iff_exists_mul_mul_of_norm_inv_lt_one (g h : G)
    (hZ : IsUnit (frameGram T (mat g)))
    (hξ : ‖(frameGram T (mat g))⁻¹ (Fin.last r) (Fin.last r)‖ < 1) :
    frameGram T (mat g) = frameGram T (mat h) ↔
      ∃ a ∈ S, ∃ b ∈ S, h = a * g * b := by
  apply frameGram_eq_iff_exists_mul_mul_of_norm_minor_lt
  let Z := frameGram T (mat g)
  have hratio : ‖Z⁻¹ (Fin.last r) (Fin.last r)‖ =
      ‖(Z.submatrix Fin.castSucc Fin.castSucc).det‖ / ‖Z.det‖ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_last_last_eq_det_submatrix_castSucc, norm_mul, norm_inv, div_eq_inv_mul]
  have hdet : 0 < ‖Z.det‖ := norm_pos_iff.2 ((Matrix.isUnit_iff_isUnit_det _).1 hZ).ne_zero
  rw [hratio, div_lt_iff₀ hdet, one_mul] at hξ
  exact hξ

end Fiber

end TauCeti
