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

The integral over `[0, t]` of a function of a nonnegative real variable, for Lebesgue measure
`TauCeti.nnvolume` on `ℝ≥0`, is the interval integral from `0` to `t` of its extension to `ℝ` by
`Real.toNNReal`. For the restriction to `ℝ≥0` of a function on the real line, it is the interval
integral of this function, and similarly for the integral over `(s, t]`. This gives access to the
fundamental theorem of calculus.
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

/-- The integral over `[0, t]` of the restriction to `ℝ≥0` of a function `f` on the real line, for
Lebesgue measure on `ℝ≥0`, is the interval integral of `f` from `0` to `t`. -/
theorem setIntegral_Iic_nnvolume_comp_coe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (t : ℝ≥0) : ∫ s in Iic t, f s ∂nnvolume = ∫ x in (0 : ℝ)..t, f x := by
  rw [setIntegral_Iic_nnvolume]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le t.coe_nonneg] at hx
  simp only [Real.coe_toNNReal x hx.1]

/-- For `s ≤ t`, the integral over `(s, t]` of the restriction to `ℝ≥0` of a function `f` on the
real line, for Lebesgue measure on `ℝ≥0`, is the interval integral of `f` from `s` to `t`. -/
theorem setIntegral_Ioc_nnvolume_comp_coe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ u in Ioc s t, f u ∂nnvolume = ∫ x in (s : ℝ)..t, f x := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (s : ℝ) t = Ioc s t := by
    ext u
    simp
  have hsub : Ioc (s : ℝ) t ⊆ Ici 0 := fun _ hx ↦ s.coe_nonneg.trans hx.1.le
  rw [← hpre, ← NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map, map_coe_nnvolume,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 hsub,
    intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 hst)]

end TauCeti
