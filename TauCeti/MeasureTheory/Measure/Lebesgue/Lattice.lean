/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Lebesgue measure and the cells of a lattice

For centres `a i` and spans `h i ≠ 0` of any sign, the points `a + h m`, for `m : ι → ℤ`, form the
lattice `∏ᵢ (aᵢ + hᵢ ℤ)` in `ι → ℝ`. The point `x` lies in the cell of position
`(⌊(xᵢ - aᵢ) / hᵢ⌋)ᵢ`.

## Main results

* `TauCeti.map_volume_floor_sub_div`: the cells all have volume `|∏ᵢ hᵢ|`: the position of the cell
  carries Lebesgue measure to `|∏ᵢ hᵢ|` times counting measure.
* `MeasureTheory.Measure.map_withDensity_floor_sub_div`: every measure on `ι → ℤ` is the image,
  under the position of the cell, of the measure on `ι → ℝ` that spreads each mass uniformly over
  the corresponding cell.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- The position of the cell of a lattice that contains a point depends measurably on the point. -/
theorem measurable_floor_sub_div {ι : Type*} (a h : ι → ℝ) :
    Measurable fun (x : ι → ℝ) i ↦ ⌊(x i - a i) / h i⌋ :=
  .of_eval fun i ↦ Int.measurable_floor.comp (by fun_prop)

variable {ι : Type*} [Fintype ι]

/-- **The cells of a lattice all have the same volume.** For spans `h i ≠ 0` of any sign and centres
`a i`, the map `x ↦ (⌊(xᵢ - aᵢ) / hᵢ⌋)ᵢ`, sending a point to the position of its cell in the lattice
`∏ᵢ (aᵢ + hᵢ ℤ)`, carries Lebesgue measure on `ι → ℝ` to `|∏ᵢ hᵢ|` times counting measure on
`ι → ℤ`. -/
theorem map_volume_floor_sub_div (a : ι → ℝ) {h : ι → ℝ} (hh : ∀ i, h i ≠ 0) :
    (volume : Measure (ι → ℝ)).map (fun x i ↦ ⌊(x i - a i) / h i⌋) =
      ENNReal.ofReal |∏ i, h i| • Measure.count := by
  refine Measure.ext_of_singleton fun m ↦ ?_
  have hpre : (fun (x : ι → ℝ) (i : ι) ↦ ⌊(x i - a i) / h i⌋) ⁻¹' {m} =
      univ.pi fun i ↦ (· + -a i) ⁻¹' ((· * (h i)⁻¹) ⁻¹' Ico (m i : ℝ) (m i + 1)) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, funext_iff, Int.floor_eq_iff, mem_univ_pi, mem_Ico,
      div_eq_mul_inv, sub_eq_add_neg]
  have hvol (i : ι) : volume ((· + -a i) ⁻¹' ((· * (h i)⁻¹) ⁻¹' Ico (m i : ℝ) (m i + 1))) =
      ENNReal.ofReal |h i| := by
    rw [measure_preimage_add_right, Real.volume_preimage_mul_right (inv_ne_zero (hh i)), inv_inv]
    simp
  rw [Measure.map_apply (measurable_floor_sub_div a h) (measurableSet_singleton m), hpre,
    volume_pi_pi, Finset.prod_congr rfl fun i _ ↦ hvol i,
    ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ abs_nonneg _, ← Finset.abs_prod]
  simp

end TauCeti

namespace MeasureTheory.Measure

/-- **Spreading masses over the cells of a lattice.** For a measure `μ` on `ι → ℤ` and spans
`h i ≠ 0`, the density at `x` that is the mass under `μ` of the position of the cell of `x`, divided
by the volume `|∏ᵢ hᵢ|` of the cells, defines a measure on `ι → ℝ` whose image under the position of
the cell is `μ`. -/
theorem map_withDensity_floor_sub_div {ι : Type*} [Fintype ι] (μ : Measure (ι → ℤ)) (a : ι → ℝ)
    {h : ι → ℝ} (hh : ∀ i, h i ≠ 0) :
    ((volume : Measure (ι → ℝ)).withDensity fun x ↦
      ENNReal.ofReal |∏ i, h i|⁻¹ * μ {fun i ↦ ⌊(x i - a i) / h i⌋}).map
        (fun x i ↦ ⌊(x i - a i) / h i⌋) = μ := by
  have hmap := map_withDensity_comp (μ := volume)
    (g := fun m ↦ ENNReal.ofReal |∏ i, h i|⁻¹ * μ {m})
    (TauCeti.measurable_floor_sub_div a h).aemeasurable Measurable.of_discrete.aemeasurable
  refine hmap.trans (ext_of_singleton fun m ↦ ?_)
  have hvol : ENNReal.ofReal |∏ i, h i|⁻¹ * ENNReal.ofReal |∏ i, h i| = 1 := by
    have hpos : 0 < |∏ i, h i| := abs_pos.2 (Finset.prod_ne_zero_iff.2 fun i _ ↦ hh i)
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]
  simp [TauCeti.map_volume_floor_sub_div a hh, withDensity_apply_singleton .of_discrete,
    mul_right_comm _ (μ {m}), hvol]

end MeasureTheory.Measure
