/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Powers of `max p (1 - p)`

For `0 < p < 1` the larger one of the two weights `p` and `1 - p` is less than `1`, so its powers
tend to zero. For two letters of weights `p` and `1 - p`, the `n`-th power is the largest weight of
a word of length `n`.

## Main results

* `TauCeti.tendsto_max_one_sub_pow`: for `0 < p < 1`, `max p (1 - p) ^ n` tends to zero.
-/

public section

open Filter Topology

namespace TauCeti

/-- For `0 < p < 1` the powers of `max p (1 - p)` tend to zero. -/
theorem tendsto_max_one_sub_pow {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] [TopologicalSpace K] [OrderTopology K] {p : K} (h0 : 0 < p) (h1 : p < 1) :
    Tendsto (fun n : ℕ ↦ max p (1 - p) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (h0.le.trans (le_max_left _ _))
    (max_lt h1 (sub_lt_self 1 h0))

end TauCeti
