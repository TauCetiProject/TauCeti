/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exponential decay beats a shifted real power

For every real `K` and every `b > 0`, the polynomially modulated exponential
`(1 + t) ^ K e^{-b t}` tends to `0` as `t → ∞`. This is the shifted form of Mathlib's
`tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero`; the shift `1 + t` keeps the base positive
for every `t ≥ 0`, which is the form in which growth bounds `C (1 + |y|) ^ K e^{σ |y|}` occur.

## Main results

* `Real.tendsto_one_add_rpow_mul_exp_neg_mul_atTop_nhds_zero`: `(1 + t) ^ K e^{-b t} → 0` as
  `t → ∞`, for `0 < b`.
-/

public section

open Filter
open scoped Topology

namespace Real

/-- For every real `K` and every `b > 0`, the polynomially modulated exponential
`(1 + t) ^ K e^{-b t}` tends to `0` as `t → ∞`. -/
theorem tendsto_one_add_rpow_mul_exp_neg_mul_atTop_nhds_zero (K : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun t : ℝ => (1 + t) ^ K * exp (-(b * t))) atTop (𝓝 0) := by
  have := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero K b hb).comp
    (tendsto_atTop_add_const_left _ 1 tendsto_id)).mul_const (exp b)
  rw [zero_mul] at this
  refine this.congr fun t => ?_
  simp only [Function.comp, id, mul_assoc, ← exp_add]
  ring_nf

end Real
