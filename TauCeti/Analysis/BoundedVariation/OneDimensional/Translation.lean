/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.BoundedVariation
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Translation of functions of bounded variation on the line

A function `f : ℝ → E` of total variation `V` satisfies `∫ ‖f (x + h) - f x‖ dx ≤ |h| V` for every
real `h`. Cut the line into the translates of `[0, |h|)` by multiples of `h`: for each `x`, the
increments of `f` along the grid `x + hℤ` add up to at most `V`, and it remains to integrate over
`x ∈ [0, |h|)`.

The pointwise variation `eVariationOn` is used, and the estimate in `ℝ≥0∞` holds for values in an
arbitrary pseudo-extended-metric space. For real functions on an arbitrary finite-dimensional space,
the analogous estimate with the distributional variation is
`TauCeti.lintegral_enorm_comp_add_sub_le_mul_totalVariationOn`.

## Main results

* `BoundedVariationOn.lintegral_edist_comp_add_right_le`: the estimate in `ℝ≥0∞`.
* `BoundedVariationOn.integrable_comp_add_right_sub`: `x ↦ f (x + h) - f x` is integrable, even
  when `f` is not.
* `BoundedVariationOn.integral_norm_comp_add_right_sub_le`: the estimate for the Bochner integral.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoundedVariationOn

section PseudoEMetric

variable {M : Type*} [PseudoEMetricSpace M] {f : ℝ → M}

private theorem lintegral_edist_comp_add_right_le_of_pos (hf : BoundedVariationOn f univ) {h : ℝ}
    (hh : 0 < h) :
    ∫⁻ x, edist (f (x + h)) (f x) ≤ ENNReal.ofReal h * eVariationOn f univ := by
  have hmeas : Measurable fun x ↦ edist (f (x + h)) (f x) :=
    ((hf.stronglyMeasurable.comp_measurable (measurable_add_const h)).edist
      hf.stronglyMeasurable).measurable
  -- For each `x`, the increments along the grid `x + hℤ` add up to at most the variation.
  have hgrid (x : ℝ) : ∑' n : ℤ, edist (f (x + n • h + h)) (f (x + n • h)) ≤
      eVariationOn f univ := by
    have hmono : Monotone fun n : ℤ ↦ x + n • h := fun m n hmn ↦ by
      simpa using mul_le_mul_of_nonneg_right (Int.cast_le.2 hmn) hh.le
    calc ∑' n : ℤ, edist (f (x + n • h + h)) (f (x + n • h))
        = eVariationOn (f ∘ fun n : ℤ ↦ x + n • h) univ := by
          rw [eVariationOn.univ_eq_tsum_edist_succ]
          simp [add_mul, add_assoc]
      _ ≤ eVariationOn f univ :=
          eVariationOn.comp_le_of_monotoneOn f _ (hmono.monotoneOn _) (mapsTo_univ _ _)
  calc ∫⁻ x, edist (f (x + h)) (f x)
      = ∫⁻ x in Ico 0 (0 + h), ∑' n : ℤ, edist (f (x + n • h + h)) (f (x + n • h)) :=
        TauCeti.lintegral_eq_setLIntegral_Ico_tsum_add_zsmul hh 0 hmeas
    _ ≤ ∫⁻ _ in Ico 0 (0 + h), eVariationOn f univ := lintegral_mono hgrid
    _ = ENNReal.ofReal h * eVariationOn f univ := by
        rw [setLIntegral_const, Real.volume_Ico, add_sub_cancel_left, mul_comm]

/-- **Translation estimate.** A function `f` of bounded variation on the line satisfies
`∫ edist (f (x + h)) (f x) dx ≤ |h| V`, where `V` is its total variation. -/
theorem lintegral_edist_comp_add_right_le (hf : BoundedVariationOn f univ) (h : ℝ) :
    ∫⁻ x, edist (f (x + h)) (f x) ≤ ENNReal.ofReal |h| * eVariationOn f univ := by
  rcases lt_trichotomy h 0 with hh | rfl | hh
  · -- Substitute `x + h` for `x` to replace `h` by `-h`.
    rw [abs_of_neg hh, ← lintegral_add_right_eq_self _ (-h)]
    simpa [edist_comm] using hf.lintegral_edist_comp_add_right_le_of_pos (neg_pos.2 hh)
  · simp
  · rw [abs_of_pos hh]
    exact hf.lintegral_edist_comp_add_right_le_of_pos hh

end PseudoEMetric

variable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}

/-- If `f` has bounded variation on the line, the increment `x ↦ f (x + h) - f x` is integrable.
Integrability of `f` is not needed. -/
theorem integrable_comp_add_right_sub (hf : BoundedVariationOn f univ) (h : ℝ) :
    Integrable fun x ↦ f (x + h) - f x := by
  refine ⟨((hf.stronglyMeasurable.comp_measurable (measurable_add_const h)).sub
    hf.stronglyMeasurable).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simp_rw [← eDist_eq_eNorm_sub]
  exact (hf.lintegral_edist_comp_add_right_le h).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.lt_top)

/-- **Translation estimate**, for the Bochner integral: `∫ ‖f (x + h) - f x‖ dx ≤ |h| V`, where
`V` is the total variation of `f`. -/
theorem integral_norm_comp_add_right_sub_le (hf : BoundedVariationOn f univ) (h : ℝ) :
    ∫ x, ‖f (x + h) - f x‖ ≤ |h| * (eVariationOn f univ).toReal := by
  rw [integral_norm_eq_lintegral_eNorm (hf.integrable_comp_add_right_sub h).aestronglyMeasurable]
  simp_rw [← eDist_eq_eNorm_sub]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)
    (hf.lintegral_edist_comp_add_right_le h)).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg h)]

end BoundedVariationOn
