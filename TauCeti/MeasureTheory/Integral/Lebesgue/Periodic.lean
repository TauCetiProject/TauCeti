/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Lower integrals of periodic functions over a period

For a `T`-periodic function `f : ℝ → ℝ≥0∞`, the lower integral of `f` over an interval
`(t, t + T]` does not depend on `t` (`Function.Periodic.setLIntegral_Ioc_add_eq`). This is the
lower-integral version of Mathlib's `Function.Periodic.intervalIntegral_add_eq`; unlike the Bochner
version it needs neither measurability nor integrability of `f`, since every interval of length
`T > 0` is a fundamental domain for the translations by multiples of `T`.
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
