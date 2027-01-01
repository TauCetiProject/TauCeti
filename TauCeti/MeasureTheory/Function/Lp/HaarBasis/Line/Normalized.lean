/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Line.Piece
public import TauCeti.Analysis.Fourier.Haar.Basic
public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Basic
import TauCeti.Analysis.Fourier.Haar.Grid.Piece

/-!
# Normalized Haar functions on shifted grids of the line

The real function `gridHaarFun b i` has square integral one and mean zero. On a
compatible grid these functions are their own biorthogonal tests. For coefficients
in a Banach space, pairing a finite Haar polynomial with one of these tests recovers
the corresponding vector coefficient, including zero for an omitted cell. For
incomplete spaces, the polynomial norm bounds use coefficient recovery in the completion.

The pointwise projection `gridPiece` is the product of this normalized function and
the Bochner integral against it. Only integrability on the cell is needed. The
calculation uses the signed average formula
`MeasureTheory.IntegrableOn.haarPiece_left_eq_integral_haarStep_smul` and the
cancellation of distinct projections in `IsDyadicOffset.gridPiece_gridPiece`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 287–290.
-/

public noncomputable section

open MeasureTheory Set Real
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The L²-normalized Haar function of a grid cell. The left half has positive sign. -/
def gridHaarFun (b : ℤ → ℝ) (i : ℤ × ℤ) (x : ℝ) : ℝ :=
  let l := (2 : ℝ) ^ (-i.1)
  (√l)⁻¹ * haarStep ((x - dyadicGridPoint b i.1 i.2) / l)

/-- A normalized Haar function is a translate and dilate of the unit Haar step. -/
theorem gridHaarFun_def (b : ℤ → ℝ) (i : ℤ × ℤ) (x : ℝ) :
    gridHaarFun b i x = (√((2 : ℝ) ^ (-i.1)))⁻¹ *
      haarStep ((x - dyadicGridPoint b i.1 i.2) / (2 : ℝ) ^ (-i.1)) := (rfl)

/-- The values on the two half-open children and off the cell. -/
theorem gridHaarFun_apply (b : ℤ → ℝ) (i : ℤ × ℤ) (x : ℝ) :
    let a := dyadicGridPoint b i.1 i.2
    let l := (2 : ℝ) ^ (-i.1)
    gridHaarFun b i x = if x ∈ Ico a (a + l / 2) then (√l)⁻¹
      else if x ∈ Ico (a + l / 2) (a + l) then -(√l)⁻¹ else 0 := by
  intro a l
  have hl : 0 < l := by positivity
  simp only [gridHaarFun_def, haarStep_apply, mem_Ico, le_div_iff₀ hl, div_lt_iff₀ hl,
    a, l, zero_mul, one_mul]
  split_ifs <;> simp only [mul_one, mul_neg_one, mul_zero] <;> grind

/-- The square is the normalized indicator of the cell. -/
theorem gridHaarFun_mul_self (b : ℤ → ℝ) (i : ℤ × ℤ) (x : ℝ) :
    gridHaarFun b i x * gridHaarFun b i x =
      (dyadicGridCell b i.1 i.2).indicator (fun _ ↦ ((2 : ℝ) ^ (-i.1))⁻¹) x := by
  have hl : 0 < (2 : ℝ) ^ (-i.1) := by positivity
  simp only [gridHaarFun_apply, dyadicGridCell_eq_Ico, indicator, mem_Ico]
  split_ifs <;> simp only [neg_mul_neg, ← mul_inv, Real.mul_self_sqrt hl.le, zero_mul] <;> grind

/-- Normalized grid Haar functions are measurable. -/
@[fun_prop]
theorem measurable_gridHaarFun (b : ℤ → ℝ) (i : ℤ × ℤ) : Measurable (gridHaarFun b i) := by
  unfold gridHaarFun
  fun_prop

/-- Every normalized grid Haar function belongs to all Lᵖ spaces, including L∞. -/
theorem memLp_gridHaarFun (p : ℝ≥0∞) (b : ℤ → ℝ) (i : ℤ × ℤ) :
    MemLp (gridHaarFun b i) p volume := by
  refine (memLp_indicator_const p (measurableSet_dyadicGridCell b i.1 i.2).nullMeasurableSet
    (√((2 : ℝ) ^ (-i.1)))⁻¹ (Or.inr (by simp))).of_le
      (measurable_gridHaarFun b i).aestronglyMeasurable ?_
  refine ae_of_all _ fun x ↦ ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← sq_le_sq, sq, gridHaarFun_mul_self, sq]
  simp only [indicator]
  split
  · rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  · simp

/-- The normalized grid Haar function has square integral one. -/
@[simp]
theorem integral_gridHaarFun_mul_self (b : ℤ → ℝ) (i : ℤ × ℤ) :
    ∫ x, gridHaarFun b i x * gridHaarFun b i x = 1 := by
  simp_rw [gridHaarFun_mul_self]
  rw [integral_indicator_const _ (measurableSet_dyadicGridCell _ _ _),
    measureReal_dyadicGridCell, smul_eq_mul, mul_inv_cancel₀ (by positivity)]

/-- The Haar projection is synthesis from the normalized integral coefficient.
The input need only be integrable on the given cell. -/
theorem _root_.MeasureTheory.IntegrableOn.gridPiece_eq_gridHaarFun_smul_integral
    {b : ℤ → ℝ} {i : ℤ × ℤ} {f : ℝ → E}
    (hf : IntegrableOn f (dyadicGridCell b i.1 i.2) volume) (x : ℝ) :
    gridPiece b i f x = gridHaarFun b i x • ∫ y, gridHaarFun b i y • f y := by
  let a := dyadicGridPoint b i.1 i.2
  let l := (2 : ℝ) ^ (-i.1)
  have hl : 0 < l := by positivity
  rw [dyadicGridCell_eq_Ico] at hf
  have hc : (√l)⁻¹ • (∫ y, gridHaarFun b i y • f y) = haarPiece a l f a := by
    simp_rw [gridHaarFun_def, mul_smul]
    rw [integral_smul, smul_smul, ← mul_inv, Real.mul_self_sqrt hl.le]
    exact (hf.haarPiece_left_eq_integral_haarStep_smul hl).symm
  have ha : a ∈ Ico a (a + l / 2) := ⟨le_rfl, by linarith⟩
  rw [haarPiece_def, ite_eq_left ha] at hc
  dsimp only [a, l] at hc
  rw [gridPiece_def, haarPiece_def, gridHaarFun_apply]
  split_ifs <;> simp only [neg_smul, zero_smul, hc]

/-- Projection onto its own cell fixes a normalized Haar function. -/
@[simp]
theorem gridPiece_gridHaarFun_self (b : ℤ → ℝ) (i : ℤ × ℤ) :
    gridPiece b i (gridHaarFun b i) = gridHaarFun b i := by
  have hi := memLp_one_iff_integrable.mp (memLp_gridHaarFun 1 b i)
  ext x
  rw [hi.integrableOn.gridPiece_eq_gridHaarFun_smul_integral]
  simp only [smul_eq_mul, integral_gridHaarFun_mul_self, mul_one]

/-- The two halves of a normalized grid Haar function cancel. -/
@[simp]
theorem integral_gridHaarFun (b : ℤ → ℝ) (i : ℤ × ℤ) :
    ∫ x, gridHaarFun b i x = 0 := by
  rw [← gridPiece_gridHaarFun_self b i, gridPiece_def, integral_haarPiece]

variable {b : ℤ → ℝ}

/-- Projection onto a different cell of a compatible grid annihilates a Haar function. -/
@[simp]
theorem IsDyadicOffset.gridPiece_gridHaarFun_of_ne (hb : IsDyadicOffset b)
    {i j : ℤ × ℤ} (hij : i ≠ j) : gridPiece b i (gridHaarFun b j) = 0 := by
  rw [← gridPiece_gridHaarFun_self b j, hb.gridPiece_gridPiece, ite_eq_right hij]

/-- The normalized Haar functions on a compatible grid are their own biorthogonal
tests for every exponent. -/
theorem IsDyadicOffset.biorthogonalAt_gridHaarFun (hb : IsDyadicOffset b) (p : ℝ≥0∞) :
    BiorthogonalAt (gridHaarFun b) (gridHaarFun b) p volume where
  memLp_left := memLp_gridHaarFun p b
  memLp_right := memLp_gridHaarFun _ b
  integral_mul_conj_self i := by simp
  integral_mul_conj_of_ne i j hij := by
    have hi := memLp_one_iff_integrable.mp (memLp_gridHaarFun 1 b j)
    have h := congrFun (hb.gridPiece_gridHaarFun_of_ne hij) (dyadicGridPoint b i.1 i.2)
    rw [hi.integrableOn.gridPiece_eq_gridHaarFun_smul_integral, gridHaarFun_def] at h
    have hn : √((2 : ℝ) ^ i.1) ≠ 0 := by positivity
    simpa [haarStep_apply, smul_eq_mul, hn] using h

/-- For coefficients in a Banach space, pairing a finite Haar polynomial with a normalized
Haar function extracts the vector coefficient of that cell, or zero for an omitted cell. -/
@[simp]
theorem IsDyadicOffset.integral_gridHaarFun_smul_sum [CompleteSpace E] (hb : IsDyadicOffset b)
    (s : Finset (ℤ × ℤ)) (v : ℤ × ℤ → E) (i : ℤ × ℤ) :
    ∫ x, gridHaarFun b i x • (∑ j ∈ s, gridHaarFun b j x • v j) =
      if i ∈ s then v i else 0 := by
  simpa using (hb.biorthogonalAt_gridHaarFun 2).integral_smul_finsetSum_conj_smul s v i

end TauCeti
