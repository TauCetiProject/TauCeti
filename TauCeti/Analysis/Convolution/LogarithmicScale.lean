/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Logarithmic scale integrability of convolution

A bounded measurable kernel supported in `[-1, 1]` can be convolved with a locally integrable
normed-space-valued input and integrated over a compact interval of positive scales with weight
`dr/r`. The joint scale-space integrability estimate also supports exchanging those integrals.
-/

public noncomputable section

open MeasureTheory Set ContinuousLinearMap
open scoped Convolution

namespace TauCeti

/-- The kernel `φ(y/r)/r²` is jointly measurable in scale and space for measurable `φ`. -/
theorem measurable_scale_kernel {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable (fun z : ℝ × ℝ ↦ φ (z.2 / z.1) / z.1 ^ 2) :=
  (hφ.comp (measurable_snd.div measurable_fst)).div (measurable_fst.pow_const 2)

section Real

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A bounded measurable kernel supported in `[-1, 1]`, dilated with the logarithmic scale
weight, is jointly integrable against a locally integrable input on a compact positive scale
interval and the whole spatial line. -/
theorem integrable_scale_pair {φ : ℝ → ℝ} {M a b : ℝ}
    (hφ : Measurable φ) (hM : ∀ t, ‖φ t‖ ≤ M) (hs : Function.support φ ⊆ Icc (-1) 1)
    (ha : 0 < a) {f : ℝ → X} (hf : LocallyIntegrable f) (x : ℝ) :
    Integrable (fun z : ℝ × ℝ ↦
      (φ (z.2 / z.1) / z.1 ^ 2) • f (x - z.2))
      ((volume.restrict (Ioc a b)).prod volume) := by
  have hM0 : 0 ≤ M := (norm_nonneg (φ 0)).trans (hM 0)
  let g : ℝ → ℝ := (Icc (-b) b).indicator (fun y ↦ ‖f (x - y)‖)
  have hgn : IntegrableOn (fun y ↦ ‖f (x - y)‖) (Icc (-b) b) :=
    ((hf.comp_sub_left x).integrableOn_isCompact isCompact_Icc).norm
  have hg : Integrable g := hgn.integrable_indicator measurableSet_Icc
  have hdom := (integrable_const (M / a ^ 2)
    (μ := volume.restrict (Ioc a b))).mul_prod hg
  apply hdom.mono' ((measurable_scale_kernel hφ).aestronglyMeasurable.smul
    (hf.comp_sub_left x).aestronglyMeasurable.comp_snd)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Ioc)] with z hz
  have hr : 0 < z.1 := ha.trans hz.1
  by_cases hy : z.2 ∈ Icc (-b) b
  · simp only [Pi.smul_apply', g, indicator_of_mem hy, norm_smul, norm_div,
      Real.norm_of_nonneg (sq_nonneg _)]
    gcongr
    · exact hM _
    · nlinarith [hz.1]
  · have hφ : φ (z.2 / z.1) = 0 := by
      apply Function.notMem_support.1
      intro h
      have hsupport := hs h
      have hlt : |z.2 / z.1| ≤ 1 := abs_le.mpr hsupport
      have hle : |z.2| ≤ b := by
        rw [abs_div, abs_of_pos hr, div_le_one hr] at hlt
        exact hlt.trans hz.2
      exact hy (abs_le.mp hle)
    simp [hφ, g, indicator_of_notMem hy]

/-- Logarithmic convolution by a bounded measurable kernel supported in `[-1, 1]` is
Bochner integrable on every compact interval of positive scales for locally integrable inputs. -/
theorem intervalIntegrable_inv_smul_convolution {φ : ℝ → ℝ} {M a b : ℝ}
    (hφ : Measurable φ) (hM : ∀ t, ‖φ t‖ ≤ M) (hs : Function.support φ ⊆ Icc (-1) 1)
    (ha : 0 < a) (hb : 0 < b) {f : ℝ → X} (hf : LocallyIntegrable f) (x : ℝ) :
    IntervalIntegrable (fun r : ℝ ↦ r⁻¹ •
      ((fun y ↦ r⁻¹ * φ (r⁻¹ * y)) ⋆[lsmul ℝ ℝ] f) x) volume a b := by
  have hi := (integrable_scale_pair (a := min a b) (b := max a b)
    hφ hM hs (lt_min ha hb) hf x).integral_prod_left
  rw [intervalIntegrable_iff, uIoc]
  apply hi.congr
  filter_upwards with r
  simp only [convolution_def, lsmul_apply, ← integral_smul, smul_smul]
  congr 1
  ext y
  congr 1
  simp only [div_eq_mul_inv, mul_comm y]
  ring

end Real

end TauCeti
