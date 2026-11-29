/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel
public import Mathlib.Analysis.Complex.Basic
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.FrameGram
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

/-- The split Gram matrix with opposite unit entries on the middle summands is an involution. -/
theorem splitGram_middleGram_one_mul_self {R κ : Type*} [Ring R] [Fintype κ] [DecidableEq κ]
    (r : ℕ) : splitGram r (middleGram (κ := κ) (1 : R)) * splitGram r (middleGram (1 : R)) = 1 := by
  ext (i | (i | i) | i) (j | (j | j) | j) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

section Fiber

variable {r : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "Fidx" => Fin (r + 1)
local notation "T" => middleGram (κ := κ) (1 : ℂ)
local notation "J" => splitGram r T
local notation "G" => unitaryGroupOf J
local notation "S" => frameFixingSubgroup r T
local notation "mat" => fun g : G ↦ (g.val : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ)
local notation "E" => Matrix.submatrix (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ)
  id (besselFrame (ϱ := r) (κ := κ))

private theorem mul_frameColumns (A : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ) :
    A * E = A.submatrix id besselFrame := by
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

private theorem frameColumns_conjTranspose_mul (A : Matrix (BesselIndex r κ) Fidx ℂ) :
    Eᴴ * A = A.submatrix besselFrame id := by
  rw [conjTranspose_submatrix, conjTranspose_one]
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

private theorem frameColumns_gram (g : G) :
    Eᴴ * J * (mat g * E) = frameGram T (mat g) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc J, mul_frameColumns, frameColumns_conjTranspose_mul]
  ext i j
  simp

private theorem frameColumns_gram_self :
    Eᴴ * J * E = single (Fin.last r) (Fin.last r) (-1 : ℂ) := by
  simpa using frameColumns_gram (κ := κ) (r := r) (1 : G)

private theorem mem_frameFixingSubgroup_iff_mul_frameColumns {g : G} :
    g ∈ S ↔ mat g * E = E := by
  rw [mul_frameColumns, mem_frameFixingSubgroup]
  constructor
  · intro h
    ext i j
    exact h i (besselFrame j) ⟨j, rfl⟩
  · rintro h i _ ⟨j, rfl⟩
    exact congr_fun (congr_fun h i) j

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
  rw [det_conjTranspose_fromCols_mul_mul_fromCols_mul_of_frame
      (isHermitian_splitGram (isHermitian_middleGram (by simp)))
      (mem_unitaryGroupOf_iff.1 g.property) frameColumns_gram_self frameColumns_gram_self,
    frameColumns_gram, one_mul, one_mul]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (sub_ne_zero.mpr ?_)
  simpa only [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
    ne_eq, Complex.ofReal_inj] using
    (pow_lt_pow_left₀ hd (norm_nonneg _) (by decide : 2 ≠ 0)).ne'

private theorem frameGram_mul_of_mem_frameFixingSubgroup {a b : G} (ha : a ∈ S) (hb : b ∈ S)
    (g : G) : frameGram T (mat (a * g * b)) = frameGram T (mat g) := by
  have hae := mem_frameFixingSubgroup_iff_mul_frameColumns.1 ha
  have hbe := mem_frameFixingSubgroup_iff_mul_frameColumns.1 hb
  rw [← frameColumns_gram, ← frameColumns_gram]
  have hleft : Eᴴ * J * mat a = Eᴴ * J := by
    calc
      Eᴴ * J * mat a = (mat a * E)ᴴ * J * mat a := by rw [hae]
      _ = Eᴴ * J := by
        rw [conjTranspose_mul, ← star_eq_conjTranspose (mat a), Matrix.mul_assoc Eᴴ,
          Matrix.mul_assoc Eᴴ, mem_unitaryGroupOf_iff.1 a.property]
  simpa only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc, hbe] using
    congrArg (fun A ↦ A * (mat g * E)) hleft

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
    have hdet := frameColumns_gram_pair_det_ne_zero g hd
    have hli (C : Matrix (BesselIndex r κ) (Fidx ⊕ Fidx) ℂ)
        (hc : (Cᴴ * J * C).det ≠ 0) : LinearIndependent ℂ C.col := by
      rw [← Matrix.mulVec_injective_iff]
      have hinj := Matrix.mulVec_injective_of_isUnit
        ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hc))
      exact fun x y hxy ↦ hinj (by simp only [← Matrix.mulVec_mulVec, hxy])
    obtain ⟨a, ha⟩ := exists_unitaryGroupOf_mul_eq_of_gram_eq
      (isHermitian_splitGram (isHermitian_middleGram (by simp)))
      (isUnit_iff_exists_inv.2 ⟨J, splitGram_middleGram_one_mul_self r⟩)
      ⟨Complex.I, by
        intro he
        have him := congrArg Complex.im he
        norm_num [Complex.star_def] at him⟩ (hli A hdet) (hli B (hab ▸ hdet)) hab
    have hcols : mat a * fromCols E (mat g * E) = fromCols E (mat h * E) := ha
    rw [Matrix.mul_fromCols] at hcols
    have ha₀ : mat a * E = E := by
      ext i j
      simpa only [Matrix.fromCols_apply_inl] using congr_fun (congr_fun hcols i) (Sum.inl j)
    have ha₁ : mat (a * g) * E = mat h * E := by
      simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc]
      ext i j
      simpa only [Matrix.fromCols_apply_inr] using congr_fun (congr_fun hcols i) (Sum.inr j)
    refine ⟨a, mem_frameFixingSubgroup_iff_mul_frameColumns.2 ha₀,
      (a * g)⁻¹ * h, mem_frameFixingSubgroup_iff_mul_frameColumns.2 ?_, ?_⟩
    · have hcancel : mat ((a * g)⁻¹) * mat (a * g) = 1 := by
        rw [← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel]
        rfl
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
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hZ
  rw [Matrix.nonsing_inv_apply _ hdet, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_last_last_eq_det_submatrix_castSucc, Units.val_inv_eq_inv_val,
    IsUnit.unit_spec, norm_mul, norm_inv, ← div_eq_inv_mul,
    div_lt_iff₀ (norm_pos_iff.2 hdet.ne_zero), one_mul] at hξ
  exact hξ

end Fiber

end TauCeti
