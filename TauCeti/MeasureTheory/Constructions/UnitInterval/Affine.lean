/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.MeasureTheory.Measure.Real

/-!
# Affine images of the unit interval

The affine map `s ↦ b + L s`, `L > 0`, carries the unit interval `I` onto the cell
`[b, b + L]` of the line. It is a measurable embedding, and it pushes Lebesgue measure on `I`
forward to `L⁻¹` times Lebesgue measure on the half-open cell `[b, b + L)`. Since the right
endpoint of `I` is a null set, almost every point of `I` lies in `[0, 1)`.
Pulling back along this affine map preserves `MemLp` on the cell and, for finite `p`,
rescales `eLpNorm` by `ENNReal.ofReal L⁻¹ ^ (1 / p).toReal`.

## Main results

* `TauCeti.unitInterval.ae_coe_lt_one`: almost every point of `I` is below `1`.
* `TauCeti.map_volume_unitInterval_add_mul`: the pushforward of Lebesgue measure on `I` under
  `s ↦ b + L s` is `L⁻¹` times Lebesgue measure on `[b, b + L)`.
* `TauCeti.measurableEmbedding_unitInterval_add_mul`: `s ↦ b + L s` is a measurable embedding
  of `I` into the line.
* `TauCeti.memLp_comp_unitInterval_add_mul`: pulling back from the cell to `I` preserves
  membership in `Lᵖ`.
* `TauCeti.eLpNorm_comp_unitInterval_add_mul`: the pullback seminorm is the cell seminorm
  times `ENNReal.ofReal L⁻¹ ^ (1 / p).toReal` for finite `p`.
-/

public section

open MeasureTheory Set
open scoped ENNReal unitInterval

namespace TauCeti

/-- Almost every point of the unit interval lies below its right endpoint. -/
theorem unitInterval.ae_coe_lt_one : ∀ᵐ s : I, (s : ℝ) < 1 := by
  have hsub : {s : I | ¬ (s : ℝ) < 1} ⊆ {1} := fun s hs ↦
    Subtype.ext (le_antisymm s.property.2 (not_lt.1 hs))
  exact ae_iff.2 (measure_mono_null hsub (measure_singleton 1))

/-- The affine image of the unit interval with its Lebesgue measure is a rescaled Lebesgue
measure on the image cell. -/
theorem map_volume_unitInterval_add_mul {b L : ℝ} (hL : 0 < L) :
    (volume : Measure I).map (fun s : I ↦ b + L * (s : ℝ)) =
      ENNReal.ofReal L⁻¹ • volume.restrict (Ico b (b + L)) := by
  have hψ : Measurable (fun u : ℝ ↦ b + L * u) := by fun_prop
  have hpre : (fun u : ℝ ↦ b + L * u) ⁻¹' Icc b (b + L) = I := by
    ext u
    simp only [mem_preimage, unitInterval, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
  have hmap : volume.map (fun u : ℝ ↦ b + L * u) = ENNReal.ofReal L⁻¹ • volume := by
    simpa only [add_comm, abs_of_pos (inv_pos.2 hL)] using map_volume_mul_add hL.ne' b
  -- The map on `I` is the affine map of the line after the inclusion of `I`.
  have hcomp := Measure.map_map hψ measurable_subtypeVal (μ := (volume : Measure I))
  simp only [Function.comp_def] at hcomp
  rw [← hcomp, unitInterval.measurePreserving_subtypeVal.map_eq, ← hpre,
    ← Measure.restrict_map hψ measurableSet_Icc, hmap, Measure.restrict_smul,
    Measure.restrict_congr_set Ico_ae_eq_Icc]

/-- The affine map from the unit interval onto a cell of the line is a measurable embedding. -/
theorem measurableEmbedding_unitInterval_add_mul (b : ℝ) {L : ℝ} (hL : 0 < L) :
    MeasurableEmbedding (fun s : I ↦ b + L * (s : ℝ)) :=
  ((measurableEmbedding_addLeft b).comp (measurableEmbedding_mulLeft₀ hL.ne')).comp
    unitInterval.measurableEmbedding_subtypeVal

variable {X : Type*} [TopologicalSpace X] [ContinuousENorm X]
  {f : ℝ → X} {p : ℝ≥0∞} {b L : ℝ}

/-- Pulling an `Lᵖ` function on a positive-length cell back to the unit interval preserves
membership in `Lᵖ`. -/
theorem memLp_comp_unitInterval_add_mul (hL : 0 < L)
    (hf : MemLp f p (volume.restrict (Ico b (b + L)))) :
    MemLp (f ∘ fun s : I ↦ b + L * (s : ℝ)) p volume := by
  rw [← (measurableEmbedding_unitInterval_add_mul b hL).memLp_map_measure_iff,
    map_volume_unitInterval_add_mul hL]
  exact hf.smul_measure ENNReal.ofReal_ne_top

/-- The `Lᵖ` seminorm of the pullback from a positive-length cell to the unit interval is
the cell seminorm times the factor from rescaling Lebesgue measure. -/
theorem eLpNorm_comp_unitInterval_add_mul (hL : 0 < L) (hp : p ≠ ∞)
    (hf : AEStronglyMeasurable f (volume.restrict (Ico b (b + L)))) :
    eLpNorm (f ∘ fun s : I ↦ b + L * (s : ℝ)) p volume =
      ENNReal.ofReal L⁻¹ ^ (1 / p).toReal * eLpNorm f p (volume.restrict (Ico b (b + L))) := by
  rw [← (measurableEmbedding_unitInterval_add_mul b hL).eLpNorm_map_measure,
    map_volume_unitInterval_add_mul hL, eLpNorm_smul_measure_of_ne_top hp _ _ hf, smul_eq_mul]

end TauCeti
