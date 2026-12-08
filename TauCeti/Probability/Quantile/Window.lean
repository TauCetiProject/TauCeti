/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Quantile.Basic
import Mathlib.Probability.HasLaw
import TauCeti.MeasureTheory.Integral.IntervalIntegral.SlidingWindow

/-!
# Windows of quantile levels

For a probability law `μ` on `ℝ`, a nondecreasing integrable `f`, and `α ∈ [0, 1)`,
`TauCeti.exists_setIntegral_comp_quantile_eq_mul` gives a window `(a, a + α) ⊆ (0, 1)`
carrying the fraction `α` of `∫ f dμ`. Inverse transform sampling reduces this to the
sliding-window intermediate value theorem for a monotone integrand on an interval.

Adapted from B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>), file
`CKSD/Inference/IntervalTestConstruction.lean` (`exists_setIntegral_comp_quantile_eq_mul`).

## References

* M. J. Schervish, *Theory of Statistics*, Springer, 1995, Lemma 4.81, p. 248.
-/

public section

open MeasureTheory MeasureTheory.Measure Set

namespace TauCeti

/-- For a probability law `μ`, a nondecreasing integrable `f`, and `α ∈ [0, 1)`, an interior
window of quantile levels of length `α` carries the fraction `α` of `∫ f dμ`. -/
theorem exists_setIntegral_comp_quantile_eq_mul (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Monotone f) (hfi : Integrable f μ) {α : ℝ} (hα : α ∈ Ico 0 1) :
    ∃ a, 0 < a ∧ a + α < 1 ∧
      ∫ v in Ioo a (a + α), f (μ.quantile v) = α * ∫ t, f t ∂μ := by
  have hmp := measurePreserving_quantile μ
  have hh : IntegrableOn (fun v ↦ f (μ.quantile v)) (Ioo 0 1) :=
    (hmp.integrable_comp hfi.1).2 hfi
  have hm : ∫ t, f t ∂μ = ∫ v in Ioo 0 1, f (μ.quantile v) :=
    (hmp.hasLaw.integral_comp hfi.1).symm
  simpa only [sub_zero, mul_one, hm] using
    exists_setIntegral_Ioo_eq_mul_of_monotoneOn zero_lt_one hh
      (hf.comp_monotoneOn (monotoneOn_quantile μ)) hα

end TauCeti
