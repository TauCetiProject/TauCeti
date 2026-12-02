/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Limits of the logarithm

The logarithmic scale of a fixed nonzero numerator divided by a variable approaching zero
tends to infinity. This supplies the diverging scale in logarithmic cutoff estimates. In the other
direction, `log (y + 1)` grows sublinearly.

## Main results

* `Real.tendsto_log_div_nhdsNE_zero`: for `δ ≠ 0`, `log (δ / ε) → ∞` as `ε → 0`, `ε ≠ 0`.
* `Real.tendsto_log_add_one_div_atTop`: `log (y + 1) / y → 0` as `y → ∞`.

Adapted from Giada Franz’s formalization in
[ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory),
`ForTauCeti/Geometry/Manifold/Riemannian/Surface/LogCutoff/Tendsto.lean`.
-/

public section

open Filter Topology

namespace Real

/-- For fixed `δ ≠ 0`, the scale `log (δ / ε)` tends to infinity as `ε → 0`
through nonzero values. -/
theorem tendsto_log_div_nhdsNE_zero {δ : ℝ} (hδ : δ ≠ 0) :
    Tendsto (fun ε ↦ Real.log (δ / ε)) (𝓝[≠] 0) atTop := by
  have h := tendsto_atTop_add_const_left _ (Real.log δ)
    (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsNE_zero)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp only [Function.comp_apply, Real.log_div hδ hε]
  ring

/-- `log (y + 1) / y → 0` as `y → ∞`. -/
theorem tendsto_log_add_one_div_atTop :
    Tendsto (fun y : ℝ ↦ Real.log (y + 1) / y) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_id)
  refine h.congr fun y ↦ ?_
  simp

end Real

namespace TauCeti

/-- If `|x|` tends to infinity along `l`, an eventual lower bound on `V x / log |x|`
implies the corresponding lower bound on `V x`. -/
theorem eventually_mul_log_abs_le_of_eventually_le_div_log {l : Filter ℝ} {V : ℝ → ℝ} {c : ℝ}
    (habs : Tendsto (fun x : ℝ ↦ |x|) l atTop)
    (hV : ∀ᶠ x in l, c ≤ V x / Real.log |x|) :
    ∀ᶠ x in l, c * Real.log |x| ≤ V x := by
  filter_upwards [hV, habs.eventually_gt_atTop 1] with x hx hxlarge
  exact (le_div_iff₀ (Real.log_pos hxlarge)).mp hx

end TauCeti
