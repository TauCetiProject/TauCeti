/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Topology.EMetricSpace.BoundedVariation.AtInfinity

/-!
# Integrable functions of bounded variation on the line

A function of bounded variation on the line has limits at `±∞`. If it is also integrable, both
limits are `0`, so the function is bounded by its total variation `V`, and even by `V / 2`: it has
to climb to each of its values and come down again.

Integrability cannot be dropped: the indicator of `[0, ∞)` has total variation `1` and tends to `1`
at `+∞`. The values lie in an arbitrary normed group, which need not be complete.

## Main results

* `BoundedVariationOn.tendsto_atTop_zero_of_integrable`,
  `BoundedVariationOn.tendsto_atBot_zero_of_integrable`: an integrable function of bounded
  variation tends to `0` at `±∞`.
* `BoundedVariationOn.two_mul_norm_le_eVariationOn_of_integrable`: `2 ‖f x‖ ≤ V`.
* `BoundedVariationOn.norm_le_eVariationOn_of_integrable`: `‖f x‖ ≤ V`.
-/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace BoundedVariationOn

variable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}

/-- An integrable function of bounded variation on the line tends to `0` at `+∞`. -/
theorem tendsto_atTop_zero_of_integrable (hf : BoundedVariationOn f univ) (hfi : Integrable f) :
    Tendsto f atTop (𝓝 0) := by
  -- Since `f` is integrable, it takes arbitrarily small values arbitrarily far to the right.
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∃ᶠ y in atTop, ‖f y‖ < ε := by
    intro hev
    obtain ⟨a, ha⟩ := eventually_atTop.1 hev
    refine (hfi.measure_norm_ge_lt_top hε).ne (measure_mono_top (fun y hy ↦ ?_)
      (Real.volume_Ici (a := a)))
    exact not_lt.1 (ha y hy)
  -- Far to the right `f` varies little, so all its values there are small.
  have hvar := hf.tendsto_eVariationOn_Ici_zero
  simp only [univ_inter, principal_univ, top_inf_eq] at hvar
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨a, ha⟩ := (hvar.eventually_lt_const (ENNReal.ofReal_pos.2 (half_pos hε))).exists
  obtain ⟨y, hy, hay⟩ := ((hsmall (ε / 2) (half_pos hε)).and_eventually (Ici_mem_atTop a)).exists
  refine ⟨a, fun x hx ↦ ?_⟩
  have hd : dist (f x) (f y) < ε / 2 := by
    rw [← ENNReal.ofReal_lt_ofReal_iff (half_pos hε), ← edist_dist]
    exact (eVariationOn.edist_le f hx hay).trans_lt ha
  linarith [dist_triangle (f x) (f y) 0, dist_zero_right (f y)]

/-- An integrable function of bounded variation on the line tends to `0` at `-∞`. -/
theorem tendsto_atBot_zero_of_integrable (hf : BoundedVariationOn f univ) (hfi : Integrable f) :
    Tendsto f atBot (𝓝 0) := by
  have hneg : BoundedVariationOn (f ∘ Neg.neg) univ := ne_top_of_le_ne_top hf <|
    eVariationOn.comp_le_of_antitoneOn f _ (fun _ _ _ _ h ↦ neg_le_neg h) (mapsTo_univ _ _)
  simpa [Function.comp_def] using
    (hneg.tendsto_atTop_zero_of_integrable hfi.comp_neg).comp tendsto_neg_atBot_atTop

/-- An integrable function of bounded variation on the line is bounded by half its total
variation. -/
theorem two_mul_norm_le_eVariationOn_of_integrable (hf : BoundedVariationOn f univ)
    (hfi : Integrable f) (x : ℝ) : 2 * ‖f x‖ ≤ (eVariationOn f univ).toReal := by
  have h := ENNReal.toReal_mono hf (eVariationOn.two_mul_edist_le_of_tendsto
    (hf.tendsto_atBot_zero_of_integrable hfi) (hf.tendsto_atTop_zero_of_integrable hfi) x)
  simpa [edist_zero_right] using h

/-- An integrable function of bounded variation on the line is bounded by its total variation. -/
theorem norm_le_eVariationOn_of_integrable (hf : BoundedVariationOn f univ) (hfi : Integrable f)
    (x : ℝ) : ‖f x‖ ≤ (eVariationOn f univ).toReal := by
  linarith [hf.two_mul_norm_le_eVariationOn_of_integrable hfi x, norm_nonneg (f x)]

end BoundedVariationOn
