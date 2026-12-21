/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Lower integrals of periodic functions over a period

For a `T`-periodic function `f : ℝ → ℝ≥0∞`, the lower integral of `f` over an interval
`(t, t + T]` does not depend on `t` (`Function.Periodic.setLIntegral_Ioc_add_eq`). This is the
lower-integral version of Mathlib's `Function.Periodic.intervalIntegral_add_eq`. Like that lemma,
it holds for every periodic `f`, because every interval of length `T > 0` is a fundamental domain
for the translations by multiples of `T`. Consequently, an almost everywhere measurable periodic
function whose lower integral over one period is finite is finite almost everywhere
(`Function.Periodic.ae_lt_top`): the intervals `(t + n T, t + (n + 1) T]`, `n ∈ ℤ`, cover `ℝ`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

/-- The lower integral of a `T`-periodic function over an interval `(t, t + T]` does not depend
on `t`. -/
theorem Function.Periodic.setLIntegral_Ioc_add_eq {f : ℝ → ℝ≥0∞} {T : ℝ} (hf : Periodic f T)
    (t s : ℝ) : ∫⁻ x in Ioc t (t + T), f x = ∫⁻ x in Ioc s (s + T), f x := by
  rcases le_or_gt T 0 with hT | hT
  · rw [Ioc_eq_empty (by linarith), Ioc_eq_empty (by linarith)]
  have : VAddInvariantMeasure (AddSubgroup.zmultiples T) ℝ volume :=
    ⟨fun c s _ => measure_preimage_add _ _ _⟩
  apply IsAddFundamentalDomain.setLIntegral_eq (G := AddSubgroup.zmultiples T)
  exacts [isAddFundamentalDomain_Ioc hT t, isAddFundamentalDomain_Ioc hT s,
    hf.map_vadd_zmultiples]

/-- An almost everywhere measurable `T`-periodic function, `T > 0`, whose lower integral over one
period `(t, t + T]` is finite, is finite almost everywhere on `ℝ`. -/
theorem Function.Periodic.ae_lt_top {f : ℝ → ℝ≥0∞} {T : ℝ} (hf : Periodic f T) (hT : 0 < T)
    (hfm : AEMeasurable f) {t : ℝ} (h : ∫⁻ x in Ioc t (t + T), f x ≠ ∞) : ∀ᵐ x, f x < ∞ := by
  rw [← Measure.restrict_univ (μ := volume), ← iUnion_Ioc_add_zsmul hT t, ae_restrict_iUnion_iff]
  refine fun n => ae_lt_top' hfm.restrict ?_
  rwa [add_smul, one_smul, ← add_assoc, hf.setLIntegral_Ioc_add_eq _ t]
