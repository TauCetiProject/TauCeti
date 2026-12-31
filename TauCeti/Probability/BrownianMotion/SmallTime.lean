/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Small-time tails of a pre-Brownian motion

For a pre-Brownian motion `B` and `ε > 0`, `B t` has the law `N(0, t)`, so the polynomial Gaussian
tail bound gives `P(|B t| ≥ ε) ≤ 8 t² / ε⁴`. Hence `t⁻¹ P(|B t| ≥ ε) → 0` as `t ↓ 0`, consistent
with the Lévy measure of Brownian motion being `0`. This concerns only the law of each `B t`, not
the paths. No measurability of the coordinates is needed.

## Main results

* `ProbabilityTheory.IsPreBrownianReal.tendsto_measureReal_le_abs_div`: `t⁻¹ P(|B t| ≥ ε) → 0`
  as `t ↓ 0`.
-/

public section

open MeasureTheory Filter Topology
open scoped NNReal

namespace ProbabilityTheory.IsPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **Brownian tails are `o(t)`.** For a pre-Brownian motion and `ε > 0`,
`t⁻¹ P(|B t| ≥ ε) ≤ 8 t / ε⁴` for `t > 0`, by
`TauCeti.Probability.measureReal_gaussianReal_abs_sub_ge_le_div`, so it tends to `0` as `t ↓ 0`. -/
theorem tendsto_measureReal_le_abs_div (hB : IsPreBrownianReal B P) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t : ℝ≥0 ↦ P.real {ω | ε ≤ |B t ω|} / t) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ≥0 ↦ 8 * (t : ℝ) / ε ^ 4) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((NNReal.continuous_coe.tendsto' 0 0 NNReal.coe_zero).mono_left
      nhdsWithin_le_nhds).const_mul 8).div_const (ε ^ 4)
  refine squeeze_zero' (.of_forall fun t ↦ by positivity) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  rw [(hB.hasLaw_eval t).measureReal_eq (p := fun x ↦ ε ≤ |x|)
    (measurableSet_le measurable_const continuous_abs.measurable), div_le_iff₀ ht']
  have h := TauCeti.Probability.measureReal_gaussianReal_abs_sub_ge_le_div 0 t hε
  simp only [sub_zero] at h
  exact h.trans_eq (by ring)

end ProbabilityTheory.IsPreBrownianReal
