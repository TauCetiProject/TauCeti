/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder

/-!
# Strict positivity and strict monotonicity of completely monotone functions

A function `f` that is continuous on `[0, ∞)` and completely monotone on `(0, ∞)` is nonnegative
and nonincreasing on `[0, ∞)`. Bernstein's theorem makes both properties strict, apart from the
constant functions: `f` is the Laplace transform of a finite measure, which is positive unless the
measure is `0`, and strictly decreasing unless the measure is concentrated at `0`.

## Main results

* `TauCeti.IsContinuousCompletelyMonotoneOnIoi.pos`: if `f 0 ≠ 0`, then `f` is positive on `[0, ∞)`.
* `TauCeti.IsContinuousCompletelyMonotoneOnIoi.strictAntiOn`: if `f` is not constant on `[0, ∞)`,
  then it is strictly decreasing there.

## References

* R. Schilling, R. Song, Z. Vondraček, *Bernstein Functions* (de Gruyter, 2nd ed. 2012),
  Theorem 1.4.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace TauCeti

namespace IsContinuousCompletelyMonotoneOnIoi

variable {f : ℝ → ℝ}

/-- A function that is continuous on `[0, ∞)`, completely monotone on `(0, ∞)` and nonzero at `0`
is positive on `[0, ∞)`. -/
theorem pos (hf : IsContinuousCompletelyMonotoneOnIoi f) (h0 : f 0 ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    0 < f t := by
  rw [← laplaceTransform_bernsteinMeasure hf ht]
  refine laplaceTransform_pos (fun h ↦ h0 ?_) (integrable_exp_neg_mul _ ht)
  simpa [h] using (bernsteinMeasure_real_univ hf).symm

/-- A function that is continuous on `[0, ∞)`, completely monotone on `(0, ∞)` and not constant on
`[0, ∞)` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn (hf : IsContinuousCompletelyMonotoneOnIoi f)
    (h : ∃ t, 0 ≤ t ∧ f t ≠ f 0) : StrictAntiOn f (Ici 0) := by
  have hμ : 0 < bernsteinMeasure f ({0} : Set ℝ≥0)ᶜ := by
    refine pos_iff_ne_zero.2 fun h0 ↦ ?_
    obtain ⟨t, ht, hne⟩ := h
    -- a measure concentrated at `0` has a constant Laplace transform
    refine hne ?_
    rw [← laplaceTransform_bernsteinMeasure hf ht, ← laplaceTransform_bernsteinMeasure hf le_rfl,
      laplaceTransform_apply, laplaceTransform_apply]
    refine integral_congr_ae ?_
    filter_upwards [mem_ae_iff.2 h0] with p hp
    simp [mem_singleton_iff.1 hp]
  intro s hs t ht hst
  rw [← laplaceTransform_bernsteinMeasure hf hs, ← laplaceTransform_bernsteinMeasure hf ht]
  exact (bernsteinMeasure f).laplaceTransform_lt_laplaceTransform
    (integrable_exp_neg_mul _ hs) hst hμ

end IsContinuousCompletelyMonotoneOnIoi

end TauCeti
