/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Data.ENNReal.GeomSum

/-!
# The ratio `(1 - (1 - x) ^ k) / x` as `x → 0`

If an event has probability `x`, the probability that at least one of `k` independent copies of it
occurs is `1 - (1 - x) ^ k`. This file proves that, for probabilities in `ℝ≥0∞`, it is equivalent
to `k * x` as `x → 0`: the ratio `(1 - (1 - x) ^ k) / x` tends to `k`.

## References

* I. Kortchemski, *random-trees-lean* v1.1.2
  (https://github.com/igor-kortchemski/random-trees-lean), module
  `BGW.StableTrees.Attraction.GeneratingFunctionSourceAux`, `tendsto_one_sub_pow_div`, proves this
  limit for real numbers, also through the finite geometric sum.
-/

public section

open Filter Topology
open scoped ENNReal

/-- As `x → 0` in `ℝ≥0∞` with `x ≠ 0`, the ratio `(1 - (1 - x) ^ k) / x` tends to `k`. -/
theorem ENNReal.tendsto_one_sub_one_sub_pow_div (k : ℕ) :
    Tendsto (fun x : ℝ≥0∞ ↦ (1 - (1 - x) ^ k) / x) (𝓝[≠] 0) (𝓝 k) := by
  have hcont : Continuous fun x : ℝ≥0∞ ↦ ∑ i ∈ Finset.range k, (1 - x) ^ i := by
    have := ENNReal.continuous_sub_left one_ne_top
    fun_prop
  have hsum : Tendsto (fun x : ℝ≥0∞ ↦ ∑ i ∈ Finset.range k, (1 - x) ^ i) (𝓝 0) (𝓝 k) := by
    simpa using hcont.tendsto 0
  refine (hsum.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)]
    with x hx0 hx1
  rw [← ENNReal.geom_sum_mul_one_sub, ENNReal.sub_sub_cancel one_ne_top hx1,
    ENNReal.mul_div_cancel_right hx0 (ne_top_of_le_ne_top one_ne_top hx1)]
