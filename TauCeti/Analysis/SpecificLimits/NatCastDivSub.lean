/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Topology.Instances.ENNReal

/-!
# The limit of `n / (n - c)` in `ℝ≥0∞`

For a natural number `c`, the quotients `n / (n - c)` converge to `1` in `ℝ≥0∞`. They are the
factors that compare a probability at size `n` with one at size `n - c`.

## Main results

* `ENNReal.tendsto_natCast_div_natCast_sub_atTop`: `n / (n - c) → 1` in `ℝ≥0∞`.
-/

public section

open Filter
open scoped ENNReal Topology

namespace ENNReal

/-- For a natural number `c`, the sequence `n / (n - c)` tends to `1` in `ℝ≥0∞`. The subtraction is
the truncated one of `ℕ`, which only matters for the terms with `n < c`. -/
theorem tendsto_natCast_div_natCast_sub_atTop (c : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞) / (n - c : ℕ)) atTop (𝓝 1) := by
  rw [← tendsto_add_atTop_iff_nat c]
  have h : Tendsto (fun n : ℕ ↦ 1 + (c : ℝ≥0∞) / n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_div_atTop_nhds_zero_nat (natCast_ne_top c))
  refine h.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
  dsimp only
  rw [Nat.add_sub_cancel, Nat.cast_add, ENNReal.add_div,
    ENNReal.div_self (Nat.cast_ne_zero.2 hn) (natCast_ne_top _)]

end ENNReal
