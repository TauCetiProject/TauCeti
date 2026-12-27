/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.CameronMartin
import TauCeti.Probability.BrownianMotion.Version

/-!
# Cameron–Martin shifts: a line, a square root and a jump at the origin

The line `t ↦ 2 * t` is a Cameron–Martin shift with constant velocity. The function `√t` is
continuous and starts at `0`, but its velocity `1 / (2 * √t)` is not square integrable at `0`, so
that the laws of `B` and `B + √` are mutually singular on every horizon `T > 0`. A function that
does not start at `0` is never a Cameron–Martin shift.

## Main results

* `TauCeti.Examples.CameronMartin.isCameronMartinShift_two_mul` and
  `TauCeti.Examples.CameronMartin.integral_sq_velocity_two_mul`: `2 * t` is a shift, of energy
  `12` on `[0, 3]`.
* `TauCeti.Examples.CameronMartin.not_isCameronMartinShift_sqrt` and
  `TauCeti.Examples.CameronMartin.mutuallySingular_map_add_sqrt`: `√t` is not a shift.
* `TauCeti.Examples.CameronMartin.not_isCameronMartinShift_of_eval_zero_eq_one`: a function with
  value `1` at `0` is not a shift, on any horizon.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open TauCeti.Probability
open scoped NNReal Topology

namespace TauCeti.Examples.CameronMartin

/-- The line `2 * t` is a Cameron–Martin shift with constant velocity `2`. -/
theorem isCameronMartinShift_two_mul (T : ℝ≥0) :
    IsCameronMartinShift T (fun t ↦ 2 * t) fun _ ↦ 2 :=
  isCameronMartinShift_mul T 2

/-- The energy `∫₀³ u²` of the line `2 * t` is `12`, for every choice `u` of its velocity. -/
theorem integral_sq_velocity_two_mul {u : ℝ≥0 → ℝ}
    (hu : IsCameronMartinShift 3 (fun t ↦ 2 * t) u) : ∫ s, u s ^ 2 ∂timeMeasure 3 = 12 := by
  have h : ∫ s, u s ^ 2 ∂timeMeasure 3 = ∫ _, (2 : ℝ) ^ 2 ∂timeMeasure 3 :=
    integral_congr_ae ((hu.ae_eq (isCameronMartinShift_two_mul 3)).fun_comp (· ^ 2))
  rw [h]
  norm_num [measureReal_def]

/-- The function `√t` is not a Cameron–Martin shift on any horizon `T > 0`. -/
theorem not_isCameronMartinShift_sqrt {T : ℝ≥0} (hT : 0 < T) (u : ℝ≥0 → ℝ) :
    ¬IsCameronMartinShift T (fun t ↦ √(t : ℝ)) u := fun h ↦ by
  have h1 : Tendsto (fun t : ℝ≥0 ↦ √(t : ℝ) ^ 2 / t) (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Real.sq_sqrt t.coe_nonneg, div_self (NNReal.coe_ne_zero.2 (ne_of_gt ht))]
  exact one_ne_zero (tendsto_nhds_unique h1 (h.tendsto_sq_div hT))

/-- For a Brownian motion `B`, the laws of `B t + √t` and of `B t` on `[0, T]` are mutually
singular, on every horizon `T > 0`. -/
theorem mutuallySingular_map_add_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {T : ℝ≥0} (hT : 0 < T) :
    P.map (fun ω (t : Iic T) ↦ B t ω + √((t : ℝ≥0) : ℝ)) ⟂ₘ P.map (fun ω (t : Iic T) ↦ B t ω) :=
  hB.toIsPreBrownianReal.mutuallySingular_map_add (h := fun t ↦ √(t : ℝ))
    ((Set.measurable_restrict (Iic T)).comp_aemeasurable hB.aemeasurable_pi)
    fun ⟨u, hu⟩ ↦ not_isCameronMartinShift_sqrt hT u hu

/-- A function with value `1` at `0` is not a Cameron–Martin shift. -/
theorem not_isCameronMartinShift_of_eval_zero_eq_one {T : ℝ≥0} {h : ℝ≥0 → ℝ} (h0 : h 0 = 1)
    (u : ℝ≥0 → ℝ) : ¬IsCameronMartinShift T h u := fun hh ↦
  one_ne_zero (h0.symm.trans hh.eval_zero)

end TauCeti.Examples.CameronMartin
