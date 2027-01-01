/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Integrals over intervals of the half-line as interval integrals

The integral over `[0, t]`, or over `(s, t]` for `s ≤ t`, of a function of a nonnegative real
variable, for Lebesgue measure `TauCeti.nnvolume` on `ℝ≥0`, is the interval integral from `0` or
`s` to `t` of its extension to `ℝ` by `Real.toNNReal`. If this extension is interval integrable from
`0` to `t`, the integral over `(s, t]` is also the increment of its primitive from `0`. For the
restriction to `ℝ≥0` of a function on the real line, either integral is the interval integral of
this function. This gives access to the fundamental theorem of calculus.

Over all of `ℝ≥0`, the integral of the restriction equals the integral over `(0, ∞)`
(`TauCeti.integral_nnvolume_comp_coe`), and integrability transfers in the same way
(`TauCeti.integrable_nnvolume_comp_coe_iff`).
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace TauCeti

/-- The integral of `f` over `[0, t]` for Lebesgue measure on `ℝ≥0` is an interval integral on the
real line. The identity holds for every `f`, measurable or not. -/
theorem setIntegral_Iic_nnvolume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ≥0 → E) (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ x in (0 : ℝ)..t, f x.toNNReal := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Iic (t : ℝ) = Iic t := by
    ext s
    simp
  calc ∫ s in Iic t, f s ∂nnvolume
      = ∫ s in ((↑) : ℝ≥0 → ℝ) ⁻¹' Iic (t : ℝ), f (s : ℝ).toNNReal ∂nnvolume := by
        simp only [hpre, Real.toNNReal_coe]
    _ = ∫ x in Icc 0 (t : ℝ), f x.toNNReal := by
        rw [← NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map
          (fun x ↦ f x.toNNReal), map_coe_nnvolume, Measure.restrict_restrict measurableSet_Iic,
          Iic_inter_Ici]
    _ = ∫ x in (0 : ℝ)..t, f x.toNNReal := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le t.coe_nonneg]

/-- For `s ≤ t` the integral of `f` over `(s, t]` for Lebesgue measure on `ℝ≥0` is the interval
integral from `s` to `t` on the real line. The identity holds for every `f`, measurable or not. -/
theorem setIntegral_Ioc_nnvolume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ≥0 → E) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ r in Ioc s t, f r ∂nnvolume = ∫ x in (s : ℝ)..t, f x.toNNReal := by
  have hind (x : ℝ) : (Ioi s).indicator f x.toNNReal =
      (Ioi (s : ℝ)).indicator (fun x ↦ f x.toNNReal) x :=
    indicator_eq_indicator (by simp only [mem_Ioi, Real.lt_toNNReal_iff_coe_lt]) rfl
  rw [← Ioi_inter_Iic, inter_comm, ← setIntegral_indicator measurableSet_Ioi,
    setIntegral_Iic_nnvolume, intervalIntegral.integral_of_le t.coe_nonneg,
    intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 hst)]
  simp only [hind]
  rw [setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, sup_eq_right.2 s.coe_nonneg]

/-- For `s ≤ t`, if the extension `x ↦ f x.toNNReal` of `f` to the real line is interval integrable
from `0` to `t`, then the integral of `f` over `(s, t]` for Lebesgue measure on `ℝ≥0` is the
increment from `s` to `t` of the interval integral of this extension from `0`. -/
theorem setIntegral_Ioc_nnvolume_eq_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ≥0 → E} {s t : ℝ≥0} (hst : s ≤ t)
    (hf : IntervalIntegrable (fun x : ℝ ↦ f x.toNNReal) volume 0 t) :
    ∫ r in Ioc s t, f r ∂nnvolume =
      (∫ x in (0 : ℝ)..t, f x.toNNReal) - ∫ x in (0 : ℝ)..s, f x.toNNReal := by
  rw [setIntegral_Ioc_nnvolume f hst, intervalIntegral.integral_interval_sub_left hf]
  refine hf.mono_set ?_
  rw [uIcc_of_le s.coe_nonneg, uIcc_of_le t.coe_nonneg]
  exact Icc_subset_Icc_right (NNReal.coe_le_coe.2 hst)

/-- The integral over `[0, t]` of the restriction to `ℝ≥0` of a function `f` on the real line, for
Lebesgue measure on `ℝ≥0`, is the interval integral of `f` from `0` to `t`. -/
theorem setIntegral_Iic_nnvolume_comp_coe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (t : ℝ≥0) : ∫ s in Iic t, f s ∂nnvolume = ∫ x in (0 : ℝ)..t, f x := by
  rw [setIntegral_Iic_nnvolume]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le t.coe_nonneg] at hx
  simp only [Real.coe_toNNReal x hx.1]

/-- The integral over `ℝ≥0` of the restriction of a function `f` on the real line, for Lebesgue
measure on `ℝ≥0`, is the integral of `f` over `(0, ∞)`. The identity holds for every `f`,
measurable or not. -/
theorem integral_nnvolume_comp_coe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : ∫ p, f p ∂nnvolume = ∫ x in Ioi 0, f x := by
  rw [← NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map, map_coe_nnvolume,
    integral_Ici_eq_integral_Ioi]

/-- The restriction to `ℝ≥0` of a function `f` on the real line is integrable for Lebesgue measure
on `ℝ≥0` if and only if `f` is integrable on `(0, ∞)`. -/
theorem integrable_nnvolume_comp_coe_iff {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} :
    Integrable (fun p : ℝ≥0 ↦ f p) nnvolume ↔ IntegrableOn f (Ioi 0) := by
  rw [← integrableOn_Ici_iff_integrableOn_Ioi, IntegrableOn, ← map_coe_nnvolume,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff, Function.comp_def]

/-- For `s ≤ t`, the integral over `(s, t]` of the restriction to `ℝ≥0` of a function `f` on the
real line, for Lebesgue measure on `ℝ≥0`, is the interval integral of `f` from `s` to `t`. -/
theorem setIntegral_Ioc_nnvolume_comp_coe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ u in Ioc s t, f u ∂nnvolume = ∫ x in (s : ℝ)..t, f x := by
  rw [setIntegral_Ioc_nnvolume _ hst]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le (NNReal.coe_le_coe.2 hst)] at hx
  simp only [Real.coe_toNNReal x (s.coe_nonneg.trans hx.1)]

end TauCeti
