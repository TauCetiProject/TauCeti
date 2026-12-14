/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A real power against `exp (-b / t)` as `t → 0⁺`

For `b > 0` the factor `exp (-b / t)` beats every real power of `t` as `t → 0⁺`:
`t ^ s * exp (-b / t) → 0`. This is the image under `t ↦ t⁻¹` of Mathlib's
`tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero`, `x ^ s * exp (-b x) → 0` as `x → ∞`. It is how
the off-diagonal decay `exp (-d² / (4t))` of the heat kernel absorbs its normalizing factor
`(4πt)^(-1/2)` at small times.

## Main results

* `TauCeti.tendsto_rpow_mul_exp_neg_div_nhdsGT_zero`: `t ^ s * exp (-b / t) → 0` as `t → 0⁺`,
  for any real `s` and `b > 0`.
-/

public section

open Filter Topology Real

namespace TauCeti

/-- The function `t ^ s * exp (-b / t)` tends to `0` as `t → 0⁺`, for any real `s` and `b > 0`. -/
theorem tendsto_rpow_mul_exp_neg_div_nhdsGT_zero (s : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun t : ℝ ↦ t ^ s * exp (-b / t)) (𝓝[>] 0) (𝓝 0) := by
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-s) b hb).comp
    tendsto_inv_nhdsGT_zero).congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
  simp only [Function.comp_apply]
  rw [inv_rpow ht.le, ← rpow_neg ht.le, neg_neg, div_eq_mul_inv]

end TauCeti
