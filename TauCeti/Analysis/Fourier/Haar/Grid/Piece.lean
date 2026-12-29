/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Grid.Average
public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Line.Basic
import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Line.Affine

/-!
# Single-cell Haar shifts on the line

`randomHaarShiftPiece` is the contribution of one cell to a dyadic shift. For positive
dilations and inputs integrable on that cell, its coefficient is the ordinary Haar
projection evaluated at the left endpoint. With the indexing of `gridPiece`, the cell
`(m, n)` belongs to the generation at scale `-m`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1 (dyadic shifts).
-/

public noncomputable section

open MeasureTheory Set

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {k : ℝ → ℝ} {f : ℝ → X} {r : ℝ}

/-- The shift contribution of cell `i` on a binary grid dilated by `r`. In units of
the cell length the left endpoint is the normalized offset plus the cell number. -/
def randomHaarShiftPiece (k : ℝ → ℝ) (f : ℝ → X) (r : ℝ) (i : ℤ × ℤ)
    (ω : ℤ → Fin 2) (x : ℝ) : X :=
  haarShiftTerm k (fun y ↦ f (((2 : ℝ) ^ (-i.1) * r) * y))
    (randomDyadicOffset ω (-i.1) / (2 : ℝ) ^ (-i.1) + i.2)
    (x / ((2 : ℝ) ^ (-i.1) * r))

/-- The single-cell shift in the coordinates of the unit interval. -/
theorem randomHaarShiftPiece_def (k : ℝ → ℝ) (f : ℝ → X) (r : ℝ) (i : ℤ × ℤ)
    (ω : ℤ → Fin 2) (x : ℝ) :
    randomHaarShiftPiece k f r i ω x =
      haarShiftTerm k (fun y ↦ f (((2 : ℝ) ^ (-i.1) * r) * y))
        (randomDyadicOffset ω (-i.1) / (2 : ℝ) ^ (-i.1) + i.2)
        (x / ((2 : ℝ) ^ (-i.1) * r)) := (rfl)

/-- The zero generator contributes nothing on each cell. -/
@[simp]
theorem randomHaarShiftPiece_zero_left (f : ℝ → X) (r : ℝ) (i : ℤ × ℤ)
    (ω : ℤ → Fin 2) (x : ℝ) : randomHaarShiftPiece 0 f r i ω x = 0 := by
  simp [randomHaarShiftPiece_def]

/-- Every cell coefficient of the zero input vanishes. -/
@[simp]
theorem randomHaarShiftPiece_zero_right (k : ℝ → ℝ) (r : ℝ) (i : ℤ × ℤ)
    (ω : ℤ → Fin 2) (x : ℝ) : randomHaarShiftPiece k (0 : ℝ → X) r i ω x = 0 := by
  simp [randomHaarShiftPiece_def, haarShiftTerm_def]

/-- In physical coordinates the shift pairs the input with the Haar step on the cell
and divides the coefficient by its length. -/
theorem randomHaarShiftPiece_eq_integral (k : ℝ → ℝ) (f : ℝ → X) (hr : 0 < r)
    (i : ℤ × ℤ) (ω : ℤ → Fin 2) (x : ℝ) :
    let a := r * dyadicGridPoint (fun m ↦ randomDyadicOffset ω (-m)) i.1 i.2
    let l := (2 : ℝ) ^ (-i.1) * r
    randomHaarShiftPiece k f r i ω x =
      k ((x - a) / l) • (l⁻¹ • ∫ y, haarStep ((y - a) / l) • f y) := by
  intro a l
  have ha : randomDyadicOffset ω (-i.1) / (2 : ℝ) ^ (-i.1) + i.2 = a / l := by
    simp only [a, l, dyadicGridPoint_def]
    field_simp
  rw [randomHaarShiftPiece_def, ha]
  exact haarShiftTerm_dilate k f (by positivity) a x

/-- At the left endpoint, the ordinary Haar projection is the signed average used
as the vector coefficient of a shift. -/
theorem _root_.MeasureTheory.IntegrableOn.haarPiece_left_eq_integral_haarStep_smul
    {a l : ℝ} (hf : IntegrableOn f (Ico a (a + l)) volume) (hl : 0 < l) :
    haarPiece a l f a = l⁻¹ • ∫ y, haarStep ((y - a) / l) • f y := by
  have he (y : ℝ) : haarStep ((y - a) / l) • f y =
      (Ico a (a + l / 2)).indicator f y - (Ico (a + l / 2) (a + l)).indicator f y := by
    simp only [haarStep_apply, indicator, mem_Ico, le_div_iff₀ hl, div_lt_iff₀ hl]
    split_ifs <;> simp <;> grind
  have hleft := hf.mono_set (Ico_subset_Ico le_rfl (show a + l / 2 ≤ a + l by linarith))
  have hright := hf.mono_set (Ico_subset_Ico_left (show a ≤ a + l / 2 by linarith))
  simp_rw [he]
  rw [integral_sub (hleft.integrable_indicator measurableSet_Ico)
    (hright.integrable_indicator measurableSet_Ico), integral_indicator measurableSet_Ico,
    integral_indicator measurableSet_Ico, haarPiece_def, ite_eq_left]
  exact ⟨le_rfl, by linarith⟩

/-- The cell shift depends on the input only through the matching ordinary grid
projection after undoing the dilation. Integrability is needed only on the dilated cell. -/
theorem randomHaarShiftPiece_eq_smul_gridPiece (k : ℝ → ℝ) (hr : 0 < r)
    (i : ℤ × ℤ) (ω : ℤ → Fin 2)
    (hf : IntegrableOn f (let a := r * dyadicGridPoint (fun m ↦ randomDyadicOffset ω (-m)) i.1 i.2
      Ico a (a + (2 : ℝ) ^ (-i.1) * r)) volume) (x : ℝ) :
    let b := fun m ↦ randomDyadicOffset ω (-m)
    let a := dyadicGridPoint b i.1 i.2
    randomHaarShiftPiece k f r i ω x =
      k ((x - r * a) / ((2 : ℝ) ^ (-i.1) * r)) • gridPiece b i (fun t ↦ f (r * t)) a := by
  intro b a
  have he := haarPiece_comp_add_mul f 0 a ((2 : ℝ) ^ (-i.1)) hr a
  simp only [zero_add, mul_comm r ((2 : ℝ) ^ (-i.1))] at he
  rw [randomHaarShiftPiece_eq_integral k f hr, gridPiece_def, he,
    hf.haarPiece_left_eq_integral_haarStep_smul (by positivity)]

/-- For a generator supported on `[0, 1)`, cell `(m, n)` contributes zero unless
`n` is the floor of the normalized coordinate relative to the grid offset. -/
theorem randomHaarShiftPiece_eq_zero_of_ne_floor (hk : Function.support k ⊆ Ico 0 1)
    (f : ℝ → X) (r : ℝ) {m n : ℤ} {ω : ℤ → Fin 2} {x : ℝ}
    (hn : n ≠ ⌊x / ((2 : ℝ) ^ (-m) * r) - randomDyadicOffset ω (-m) / (2 : ℝ) ^ (-m)⌋) :
    randomHaarShiftPiece k f r (m, n) ω x = 0 := by
  rw [randomHaarShiftPiece_def]
  exact haarShiftTerm_eq_zero_of_ne_floor hk _ hn

/-- A generation is the single cell selected by the integer part of the normalized
coordinate, also at the grid points. -/
theorem randomHaarShiftGeneration_eq_randomHaarShiftPiece (hk : Function.support k ⊆ Ico 0 1)
    (f : ℝ → X) (r : ℝ) (j : ℤ) (ω : ℤ → Fin 2) (x : ℝ) :
    randomHaarShiftGeneration k f r j ω x =
      randomHaarShiftPiece k f r
        (-j, ⌊x / ((2 : ℝ) ^ j * r) - randomDyadicOffset ω j / (2 : ℝ) ^ j⌋) ω x := by
  simp only [randomHaarShiftGeneration_def, haarShiftGeneration_eq_haarShiftTerm_floor hk,
    randomHaarShiftPiece_def, neg_neg]

end TauCeti
