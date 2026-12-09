/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Interval integrability of the derivative of a `C¹` function

The derivative of a function that is `C¹` on `[[a, b]]` is interval-integrable on `a..b`. The
within-interval derivative is continuous on the compact interval, and it agrees with `deriv`
on the interior, hence almost everywhere. The same argument makes every continuous function
of the derivative integrable on `[a, b]`.

## Provenance

Adapted from `ClosedPwC1Curve.deriv_intervalIntegrable_piece` in the AINTLIB
`LeanModularForms` development's `PaperPwC1Immersion.lean`, restated for an arbitrary function.
-/

public section

open MeasureTheory Set
open scoped ContDiff

/-- A continuous function of the derivative of a `C¹` curve on `[a, b]` is integrable on
`[a, b]`. The ordinary and within-interval derivatives agree away from the endpoints. -/
theorem ContDiffOn.integrableOn_Icc_comp_deriv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] {f : ℝ → E} {a b : ℝ} {n : ℕ∞ω}
    (hf : ContDiffOn ℝ n f (Icc a b)) (hn : 1 ≤ n) {g : E → F} (hg : Continuous g) :
    IntegrableOn (fun t ↦ g (deriv f t)) (Icc a b) := by
  rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
  by_cases hab : a < b
  · have hc := hg.comp_continuousOn (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) hn)
    refine (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
    intro t ht
    simp only [Function.comp_apply, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  · simp [Ioo_eq_empty hab]

/-- The derivative of a function that is `C¹` on `[[a, b]]` is interval-integrable on `a..b`. -/
theorem ContDiffOn.intervalIntegrable_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} {n : ℕ∞ω} (hf : ContDiffOn ℝ n f (uIcc a b)) (hn : 1 ≤ n) :
    IntervalIntegrable (deriv f) volume a b := by
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hf
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hf.integrableOn_Icc_comp_deriv hn continuous_id)
  · rw [uIcc_of_ge hba] at hf
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hba).mpr
      (hf.integrableOn_Icc_comp_deriv hn continuous_id)).symm
