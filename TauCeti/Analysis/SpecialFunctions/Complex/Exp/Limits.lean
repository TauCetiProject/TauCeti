/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Limits of the complex exponential and logarithm at `Re ζ → +∞`

As `Re ζ → +∞`, `exp ζ` tends to infinity (Mathlib's `Complex.tendsto_exp_comap_re_atTop`), so
`exp (-ζ)` tends to `0`. In the logarithmic coordinate `z = exp ζ` this is `z⁻¹ → 0` as
`z → ∞`. Conversely `ζ = log z` has `Re ζ → +∞` as `z → ∞`, so a limit in the logarithmic
coordinate pulls back to one in `z`.

## Main results

* `Complex.tendsto_exp_neg_comap_re_atTop`: `exp (-ζ) → 0` as `Re ζ → +∞`.
* `Complex.tendsto_log_cobounded`: `Re (log z) → +∞` as `z → ∞`.
-/

public section

open Bornology Filter
open scoped Topology

namespace Complex

/-- `exp (-ζ)` tends to `0` as `Re ζ → +∞`. -/
theorem tendsto_exp_neg_comap_re_atTop :
    Tendsto (fun ζ ↦ exp (-ζ)) (comap re atTop) (𝓝 0) := by
  simpa only [Function.comp_def, exp_neg] using
    tendsto_inv₀_cobounded.comp tendsto_exp_comap_re_atTop

/-- The real part of `log z` tends to `+∞` as `z → ∞`. -/
theorem tendsto_log_cobounded : Tendsto log (cobounded ℂ) (comap re atTop) := by
  rw [← comap_exp_cobounded, tendsto_comap_iff]
  exact tendsto_id.congr' ((eventually_ne_cobounded 0).mono fun z hz => (exp_log hz).symm)

end Complex
