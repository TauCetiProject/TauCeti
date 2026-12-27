/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.MeasureTheory.Measure.Tight.Coercive

/-!
# Tightness from a uniform moment bound

On a proper pseudometric space, a set of measures whose moments `∫⁻ edist x a ^ p` about a
center `a`, of some order `p > 0`, are bounded by a common finite constant `C` is tight. By
Markov's inequality, for every radius `r > 0` each member puts mass at most `C / r ^ p` outside
the closed ball of radius `r` about `a`, and this bound tends to zero as `r → ∞` uniformly over
the set.

Bounded second moments are how tightness enters the method of moments on the real line: a family
of probability measures whose moments converge has eventually bounded second moments, so the
family restricted to an eventual set of indices is tight and Prokhorov's theorem applies there.

## Main results

* `TauCeti.isTightMeasureSet_of_lintegral_edist_rpow_le`: uniformly bounded `p`-th moments about
  a center give tightness.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- **Tightness from a uniform moment bound.** On a proper pseudometric space, a set of measures
whose `p`-th moments `∫⁻ edist x a ^ p` about a center `a`, for some `p > 0`, are bounded by a
common finite constant `C` is tight: for every `r > 0` each member puts mass at most `C / r ^ p`
outside the closed ball of radius `r` about `a`. -/
theorem isTightMeasureSet_of_lintegral_edist_rpow_le [ProperSpace X] {S : Set (Measure X)}
    (a : X) {p : ℝ} (hp : 0 < p) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ μ ∈ S, ∫⁻ x, edist x a ^ p ∂μ ≤ C) :
    IsTightMeasureSet S := by
  refine isTightMeasureSet_of_lintegral_le (V := fun x ↦ edist x a ^ p)
    (fun μ _ ↦ ((continuous_id.edist continuous_const).measurable.pow_const p).aemeasurable)
    (fun r ↦ ⟨Metric.closedBall a (r ^ p⁻¹ : ℝ≥0), isCompact_closedBall _ _, fun x hx ↦ ?_⟩) hC h
  have hx' : edist x a ≤ (r : ℝ≥0∞) ^ p⁻¹ := (ENNReal.le_rpow_inv_iff hp).2 hx
  rwa [← ENNReal.coe_rpow_of_nonneg _ (inv_nonneg.2 hp.le), edist_le_coe, ← NNReal.coe_le_coe,
    coe_nnDist] at hx'

end TauCeti
