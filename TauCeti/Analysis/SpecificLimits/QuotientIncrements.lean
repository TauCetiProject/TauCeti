/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Ring.Lemmas

/-!
# Increments of normalised sequences

Let `S` and `a` be real sequences and `u n = S n / a n`. The increments of `u` split as

  `u (n + 1) - u n = (S (n + 1) - S n) / a (n + 1) + u n * (a n / a (n + 1) - 1)`

whenever `a n ≠ 0`. So `u` has increments tending to `0` as soon as the increments of `S` are small
compared with `a`, the ratio `a n / a (n + 1)` tends to `1`, and `u` stays bounded.

This is the form in which the normalised partial sums `S n / a n` of the law of the iterated
logarithm are shown to move by vanishing steps, which makes their set of cluster points an interval
(`TauCeti.mapClusterPt_atTop_iff_of_tendsto_sub`).

## Main results

* `TauCeti.tendsto_div_add_one_sub_div`: the increments of a bounded quotient `S n / a n` tend to
  `0` when `(S (n + 1) - S n) / a (n + 1) → 0` and `a n / a (n + 1) → 1`.
-/

public section

open Filter Topology

namespace TauCeti

/-- **Increments of a bounded normalised sequence.** Let `S` and `a` be real sequences. If
`(S (n + 1) - S n) / a (n + 1)` tends to `0`, `a n / a (n + 1)` tends to `1` and `S n / a n` stays
bounded, then the increments `S (n + 1) / a (n + 1) - S n / a n` of the quotient tend to `0`. -/
theorem tendsto_div_add_one_sub_div {S a : ℕ → ℝ}
    (hS : Tendsto (fun n ↦ (S (n + 1) - S n) / a (n + 1)) atTop (𝓝 0))
    (ha : Tendsto (fun n ↦ a n / a (n + 1)) atTop (𝓝 1))
    (hb : IsBoundedUnder (· ≤ ·) atTop fun n ↦ |S n / a n|) :
    Tendsto (fun n ↦ S (n + 1) / a (n + 1) - S n / a n) atTop (𝓝 0) := by
  have hratio : Tendsto (fun n ↦ a n / a (n + 1) - 1) atTop (𝓝 0) := by
    simpa using ha.sub_const 1
  have hprod : Tendsto (fun n ↦ S n / a n * (a n / a (n + 1) - 1)) atTop (𝓝 0) :=
    isBoundedUnder_le_mul_tendsto_zero (by simpa [Function.comp_def] using hb) hratio
  -- Eventually `a n ≠ 0`, since `a n / a (n + 1)` tends to `1`.
  have hne : ∀ᶠ n in atTop, a n ≠ 0 := by
    filter_upwards [ha.eventually_ne one_ne_zero] with n hn h0
    simp [h0] at hn
  have hsum := hS.add hprod
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hne] with n hn
  field_simp
  ring

end TauCeti
