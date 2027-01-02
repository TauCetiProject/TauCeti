/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Analysis.SpecialFunctions.Log.Midpoint

/-!
# Suprema of log-ratios of midpoints

Let `p i` be a family of nonnegative functions and `f` a positive function. The logarithm of the
ratio `p i x / f x` is badly behaved where `p i x = 0`. The ratio of the midpoint
`(p i x + f x) / 2` to `f x` is at least `1 / 2`, and what is known about the supremum over `i` of
the original ratios passes to the midpoints.

## Main results

* `MeasureTheory.aemeasurable_iSup_log_midpoint_sub_log`: if `⨆ i, p i x / f x` is almost everywhere
  measurable, so is `⨆ i, log ((p i x + f x) / 2) - log (f x)`.
* `MeasureTheory.lintegral_iSup_ofReal_log_midpoint_sub_log_le`: the positive part of
  `log ((p i x + f x) / 2) - log (f x)` has, after the supremum over `i`, at most the integral of
  the positive part of `log (p i x / f x)`.
-/

public section

open Filter Set
open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The log-ratio of the midpoint `(a + b) / 2` to `b` as a function of the ratio `a / b`. -/
private theorem log_midpoint_sub_log_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Real.log ((a + b) / 2) - Real.log b = Real.log ((max (a / b) 0 + 1) / 2) := by
  rw [← Real.log_div (by positivity) hb.ne', max_eq_left (by positivity)]
  congr 1
  field_simp

/-- Let `p i` be nonnegative and `f` positive almost everywhere, with `i ↦ p i x` bounded above for
almost every `x`. If the supremum of the ratios `p i x / f x` is almost everywhere measurable, so is
the supremum of the log-ratios `log ((p i x + f x) / 2) - log (f x)` of the midpoints. No
measurability of a single `p i` or of `f` is assumed. -/
theorem aemeasurable_iSup_log_midpoint_sub_log {ι : Sort*} {p : ι → X → ℝ} {f : X → ℝ}
    (h0 : ∀ᵐ x ∂μ, ∀ i, 0 ≤ p i x) (hf : ∀ᵐ x ∂μ, 0 < f x)
    (hbdd : ∀ᵐ x ∂μ, BddAbove (range fun i ↦ p i x))
    (hm : AEMeasurable (fun x ↦ ⨆ i, p i x / f x) μ) :
    AEMeasurable (fun x ↦ ⨆ i, Real.log ((p i x + f x) / 2) - Real.log (f x)) μ := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp only [Real.iSup_of_isEmpty, aemeasurable_const]
  have hφ := Real.continuous_log_midpoint one_pos
  refine (hφ.measurable.comp_aemeasurable hm).congr ?_
  filter_upwards [h0, hf, hbdd] with x hx hfx ⟨B, hB⟩
  simp only [Function.comp_apply, log_midpoint_sub_log_eq (hx _) hfx]
  refine (Real.monotone_log_midpoint one_pos).map_ciSup_of_continuousAt hφ.continuousAt
    ⟨B / f x, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact div_le_div_of_nonneg_right (hB ⟨i, rfl⟩) hfx.le

/-- Let `p i` be nonnegative and `f` positive almost everywhere. The supremum over `i` of the
positive parts of the log-ratios `log ((p i x + f x) / 2) - log (f x)` of the midpoints has at most
the integral of the supremum of the positive parts of `log (p i x / f x)`. -/
theorem lintegral_iSup_ofReal_log_midpoint_sub_log_le {ι : Sort*} {p : ι → X → ℝ} {f : X → ℝ}
    (h0 : ∀ᵐ x ∂μ, ∀ i, 0 ≤ p i x) (hf : ∀ᵐ x ∂μ, 0 < f x) :
    ∫⁻ x, ⨆ i, ENNReal.ofReal (Real.log ((p i x + f x) / 2) - Real.log (f x)) ∂μ ≤
      ∫⁻ x, ⨆ i, ENNReal.ofReal (Real.log (p i x / f x)) ∂μ := by
  refine lintegral_mono_ae ?_
  filter_upwards [h0, hf] with x hx hfx
  refine iSup_mono fun i ↦ ?_
  have hs : 0 ≤ p i x / f x := div_nonneg (hx i) hfx.le
  rw [log_midpoint_sub_log_eq (hx i) hfx, max_eq_left hs]
  rcases le_total (p i x / f x) 1 with h | h
  · rw [ENNReal.ofReal_of_nonpos (Real.log_nonpos (by positivity) (by linarith))]
    exact zero_le
  · exact ENNReal.ofReal_le_ofReal (Real.log_le_log (by positivity) (by linarith))

end MeasureTheory
