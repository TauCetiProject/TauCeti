/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.GramSection
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.OpenCell
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.FrameTransport
import TauCeti.LinearAlgebra.Matrix.Determinant.FrameGram
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic

/-!
# The measurable Gram section on the open cell

Let `J = TauCeti.splitGram r (TauCeti.middleGram 1)`, `E = (e₀, …, e_{r-1}, z)` the standard
frame and `Φ = TauCeti.besselGramFrame k`. For `Z` in the open cell, `X = (Φ(Zᴴ) | E)` and
`Y = (E | Φ(Z))` have the same nonsingular Gram matrix and `Y = X M`, so
`Matrix.frameTransport J X Y` is an isometry of `J` carrying `X` to `Y`. It sends `E` to `Φ(Z)`,
so its frame Gram matrix is `Z`. Extended by the identity off the open cell, it is a measurable
section of the frame Gram map.

## Main definitions and results

* `TauCeti.besselGramSectionMatrix k Z`: the explicit matrix of the section, and
  `TauCeti.besselGramSection k Z`: the section in the unitary group of `J`.
* `TauCeti.conjTranspose_besselGramSectionMatrix_mul_mul`: on the open cell the matrix is an
  isometry of `J`.
* `TauCeti.besselGramSectionMatrix_mul_frame`: it sends the frame to `TauCeti.besselGramFrame k Z`.
* `TauCeti.frameGram_besselGramSection`: the frame Gram matrix of the section at `Z` is `Z`.
* `TauCeti.measurable_besselGramSection`: the section is measurable.

## References

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/New/Spanning/Bessel/GramSection.lean`, declarations `New.RealPlace.sectionMatrix`,
`New.RealPlace.sectionMatrix_isometry`, `New.RealPlace.gramSection`,
`New.RealPlace.measurable_gramSection`, `New.RealPlace.coe_gramSection` and
`New.RealPlace.realFrameGram_gramSection`.
-/

public section

open Matrix Fin TauCeti.Matrix

namespace TauCeti

variable {r : ℕ} {κ : Type*} [DecidableEq κ] {Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ}

local notation "T" => middleGram (κ := κ) (1 : ℂ)
local notation "J" => splitGram r T
local notation "E" => Matrix.submatrix (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ)
  (Equiv.refl _) (besselFrame (ϱ := r) (κ := κ))

private theorem isHermitian_J : (J).IsHermitian :=
  isHermitian_splitGram (isHermitian_middleGram (by simp))

private theorem frame_mul_submatrix {m : Type*} (V : Matrix (BesselIndex r κ) m ℂ)
    (hV : ∀ i, (∀ a, besselFrame a ≠ i) → V i = 0) : E * V.submatrix besselFrame id = V := by
  ext i j
  by_cases h : ∃ a, besselFrame a = i
  · obtain ⟨a, rfl⟩ := h
    simp [Matrix.mul_apply, Matrix.one_apply, besselFrame_injective.eq_iff]
  · simp [Matrix.mul_apply, fun a ↦ Ne.symm (not_exists.1 h a), hV i (not_exists.1 h)]

private theorem conjTranspose_mem_besselOpenCell (hZ : Z ∈ besselOpenCell ℂ r) :
    Zᴴ ∈ besselOpenCell ℂ r := by
  rw [mem_besselOpenCell_iff_gramDisc_pos, gramDisc_def] at hZ ⊢
  simpa only [det_conjTranspose, ← conjTranspose_submatrix, norm_star] using hZ

-- `Φ(Z)` lies in the span of `Φ(Zᴴ)` and `E`: off `E`, the rows of `Φ(W)` are rows of `W`.
private theorem besselGramFrame_eq (k : κ) (hZ : IsUnit Z) :
    besselGramFrame k Z = besselGramFrame k Zᴴ * (Zᴴ⁻¹ * Z) +
      E * (besselGramFrame k Z - besselGramFrame k Zᴴ * (Zᴴ⁻¹ * Z)).submatrix besselFrame id := by
  have hrow (i : BesselIndex r κ) (c : ℂ) (a : Fin (r + 1))
      (h : ∀ l, besselGramFrame k Zᴴ i l = c * Zᴴ a l) (l : Fin (r + 1)) :
      (besselGramFrame k Zᴴ * (Zᴴ⁻¹ * Z)) i l = c * Z a l := by
    rw [Matrix.mul_apply]
    simp_rw [h, mul_assoc, ← Finset.mul_sum, ← Matrix.mul_apply,
      mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det Zᴴ).mp hZ.star)]
  have hV : ∀ i, (∀ a, besselFrame a ≠ i) →
      (besselGramFrame k Z - besselGramFrame k Zᴴ * (Zᴴ⁻¹ * Z)) i = 0 := by
    rintro (a | ((j | ⟨⟩) | a)) h <;> funext l
    · exact absurd (besselFrame_castSucc a) (h a.castSucc)
    · rw [Matrix.sub_apply, hrow _ _ _ (besselGramFrame_apply_x k Zᴴ j) l,
        besselGramFrame_apply_x, ← conjTranspose_nonsing_inv, conjTranspose_apply, norm_star,
        sub_self, Pi.zero_apply]
    · exact absurd besselFrame_last (h (last r))
    · rw [Matrix.sub_apply, hrow _ 1 a.castSucc (fun l ↦ by simp) l, besselGramFrame_apply_eStar,
        one_mul, sub_self, Pi.zero_apply]
  rw [frame_mul_submatrix _ hV, add_sub_cancel]

variable [Fintype κ]

/-- The matrix of the Gram section at `Z`: `Matrix.frameTransport J X Y` with `X = (Φ(Zᴴ) | E)` and
`Y = (E | Φ(Z))`, where `E` is the standard frame and `Φ = TauCeti.besselGramFrame k`. -/
noncomputable def besselGramSectionMatrix (k : κ) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :
    Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ :=
  frameTransport J (fromCols (besselGramFrame k Zᴴ) E) (fromCols E (besselGramFrame k Z))

private theorem frame_gram_frame : Eᴴ * J * E = single (last r) (last r) (-1) := by
  simpa only [middleGram_inr_inr] using frameColumns_gram_self (ϱ := r) T

private theorem frame_gram_besselGramFrame (k : κ) (W : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :
    Eᴴ * J * besselGramFrame k W = W := by
  conv_rhs => rw [← besselGramFrame_crossGram k W]
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

private theorem besselGramFrame_gram_frame (k : κ) (W : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :
    (besselGramFrame k W)ᴴ * J * E = Wᴴ := by
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, isHermitian_J.eq,
    Matrix.mul_assoc] using congrArg conjTranspose (frame_gram_besselGramFrame k W)

private theorem isUnit_det_gram (k : κ) (hZ : Z ∈ besselOpenCell ℂ r) :
    IsUnit ((fromCols (besselGramFrame k Zᴴ) E)ᴴ * J * fromCols (besselGramFrame k Zᴴ) E).det := by
  obtain ⟨hZu, hZc⟩ := mem_besselOpenCell_iff.1 (conjTranspose_mem_besselOpenCell hZ)
  have hdisc := mem_besselOpenCell_iff_gramDisc_pos.1 hZ
  rw [gramDisc_def, one_pow, one_mul] at hdisc
  rw [isUnit_iff_ne_zero, det_conjTranspose_fromCols_mul_mul_fromCols_of_frame isHermitian_J
    (besselGramFrame_selfGram k hZu hZc.le) frame_gram_frame, besselGramFrame_gram_frame,
    conjTranspose_conjTranspose, one_mul, one_mul]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (sub_ne_zero.mpr ?_)
  simpa only [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ne_eq, Complex.ofReal_inj]
    using (sub_pos.mp hdisc).ne'

/-- On the open cell, the Gram section matrix is an isometry of the split form. -/
theorem conjTranspose_besselGramSectionMatrix_mul_mul (k : κ) (hZ : Z ∈ besselOpenCell ℂ r) :
    (besselGramSectionMatrix k Z)ᴴ * J * besselGramSectionMatrix k Z = J := by
  obtain ⟨hZu, hZc⟩ := mem_besselOpenCell_iff.1 hZ
  obtain ⟨hHu, hHc⟩ := mem_besselOpenCell_iff.1 (conjTranspose_mem_besselOpenCell hZ)
  refine conjTranspose_frameTransport_mul_mul isHermitian_J (M := fromBlocks 0 (Zᴴ⁻¹ * Z) 1
    ((besselGramFrame k Z - besselGramFrame k Zᴴ * (Zᴴ⁻¹ * Z)).submatrix besselFrame id)) ?_ ?_
  · rw [fromCols_mul_fromBlocks, Matrix.mul_zero, zero_add, Matrix.mul_one,
      ← besselGramFrame_eq k hZu]
  · simp only [isHermitian_J.conjTranspose_fromCols_mul_mul_fromCols, frame_gram_frame,
      frame_gram_besselGramFrame, besselGramFrame_selfGram k hZu hZc.le,
      besselGramFrame_selfGram k hHu hHc.le, besselGramFrame_gram_frame,
      conjTranspose_conjTranspose]

/-- On the open cell, the Gram section matrix sends the standard frame to
`TauCeti.besselGramFrame k Z`. -/
theorem besselGramSectionMatrix_mul_frame (k : κ) (hZ : Z ∈ besselOpenCell ℂ r) :
    besselGramSectionMatrix k Z * E = besselGramFrame k Z :=
  ((fromCols_ext_iff _ _ _ _).1 ((Matrix.mul_fromCols _ _ _).symm.trans
    (frameTransport_mul (isUnit_det_gram k hZ)))).2

open scoped Classical in
/-- The Gram section `Z ↦ γ_Z`: on the open cell, the element of the unitary group of the split form
with matrix `TauCeti.besselGramSectionMatrix k Z`; off the open cell, the identity. -/
noncomputable def besselGramSection (k : κ) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :
    unitaryGroupOf J :=
  if hZ : Z ∈ besselOpenCell ℂ r then
    unitaryGroupOf.ofMatrix (isUnit_splitGram r (isUnit_middleGram isUnit_one)) _
      (conjTranspose_besselGramSectionMatrix_mul_mul k hZ)
  else 1

/-- On the open cell, the matrix of the Gram section is `TauCeti.besselGramSectionMatrix k Z`. -/
theorem coe_besselGramSection (k : κ) (hZ : Z ∈ besselOpenCell ℂ r) :
    ((besselGramSection k Z).val : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ) =
      besselGramSectionMatrix k Z := by simp [besselGramSection, hZ]

/-- Off the open cell, the Gram section is the identity. -/
theorem besselGramSection_of_notMem (k : κ) (hZ : Z ∉ besselOpenCell ℂ r) :
    besselGramSection k Z = 1 := by simp [besselGramSection, hZ]

/-- **The Gram section is a section of the frame Gram map on the open cell**: the frame Gram
matrix of `γ_Z` is `Z`. -/
theorem frameGram_besselGramSection (k : κ) (hZ : Z ∈ besselOpenCell ℂ r) :
    frameGram T ((besselGramSection k Z).val : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ) =
      Z := by
  rw [← frameColumns_gram, coe_besselGramSection k hZ, besselGramSectionMatrix_mul_frame k hZ,
    frame_gram_besselGramFrame]

private theorem continuousOn_besselGramSectionMatrix (k : κ) :
    ContinuousOn (besselGramSectionMatrix (r := r) k) (besselOpenCell ℂ r) := by
  intro Z hZ
  have hU {W} (hW : W ∈ besselOpenCell ℂ r) : ContinuousAt (besselGramFrame k) W :=
    ((continuousOn_besselGramFrame k).mono fun _ hV ↦ (mem_besselOpenCell_iff.1 hV).1).continuousAt
      (isOpen_besselOpenCell.mem_nhds hW)
  have hfc {m₁ m₂ : Type} : Continuous fun p : Matrix (BesselIndex r κ) m₁ ℂ ×
      Matrix (BesselIndex r κ) m₂ ℂ ↦ fromCols p.1 p.2 := continuous_matrix fun i j ↦ by
    cases j <;> simp only [fromCols_apply_inl, fromCols_apply_inr] <;> fun_prop
  have hX : ContinuousAt (fun W ↦ fromCols (besselGramFrame k Wᴴ) E) Z :=
    hfc.continuousAt.comp (((hU (conjTranspose_mem_besselOpenCell hZ)).comp
      continuous_id.matrix_conjTranspose.continuousAt).prodMk continuousAt_const)
  have hY : ContinuousAt (fun W ↦ fromCols E (besselGramFrame k W)) Z :=
    hfc.continuousAt.comp (continuousAt_const.prodMk (hU hZ))
  refine ContinuousAt.continuousWithinAt ?_
  unfold besselGramSectionMatrix
  simp only [frameTransport_def]
  fun_prop (disch := exact (isUnit_det_gram k hZ).ne_zero)

/-- **The Gram section is measurable**, for any Borel σ-algebra on the unitary group of the split
form. -/
theorem measurable_besselGramSection [MeasurableSpace (unitaryGroupOf J)]
    [BorelSpace (unitaryGroupOf J)] (k : κ) : Measurable (besselGramSection (r := r) k) := by
  classical
  have h : besselGramSection k = (besselOpenCell ℂ r).piecewise (besselGramSection k) 1 := by
    ext1 Z
    by_cases hZ : Z ∈ besselOpenCell ℂ r <;> simp [hZ, besselGramSection_of_notMem]
  rw [h]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const isOpen_besselOpenCell.measurableSet
  exact (unitaryGroupOf.isInducing_val (isUnit_splitGram r (isUnit_middleGram isUnit_one))
    |>.continuousOn_iff).2 <| (continuousOn_besselGramSectionMatrix k).congr fun Z hZ ↦
      coe_besselGramSection k hZ

end TauCeti
