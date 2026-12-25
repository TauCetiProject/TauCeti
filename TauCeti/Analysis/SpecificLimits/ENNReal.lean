/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Topology.Instances.ENNReal

/-!
# Specific limits of sequences in `ℝ≥0∞`

## Main results

* `ENNReal.tendsto_natCast_div_add_atTop`: `n / (n + c) → 1` for finite `c`, the counterpart in
  `ℝ≥0∞` of Mathlib's `tendsto_natCast_div_add_atTop`, which is about division semirings.
-/

public section

open Filter
open scoped ENNReal Topology

namespace ENNReal

/-- For finite `c`, the sequence `n / (n + c)` tends to `1` in `ℝ≥0∞`. For `c = ∞` it is `0`. -/
theorem tendsto_natCast_div_add_atTop {c : ℝ≥0∞} (hc : c ≠ ∞) :
    Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞) / (n + c)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ ↦ 1 + c / n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat hc)
  have hinv := tendsto_inv_iff.2 h
  rw [inv_one] at hinv
  refine hinv.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [← ENNReal.div_self hn0 (natCast_ne_top n), ← ENNReal.add_div,
    ENNReal.inv_div (.inl (natCast_ne_top n)) (.inl hn0)]

end ENNReal
