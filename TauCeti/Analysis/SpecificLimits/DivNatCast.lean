/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The limit of `C / n` from above

For a positive constant `C` in a linearly ordered semifield with a topology for which the
multiplication and the scalar action of `ℚ≥0` are continuous, `C / n` tends to `0` from above as
the natural number `n` tends to infinity. This refines `tendsto_const_div_atTop_nhds_zero_nat`,
which gives the limit in `𝓝 0`.

## Main results

* `TauCeti.tendsto_const_div_atTop_nhdsGT_zero_nat`: `C / n → 0+` for `0 < C`.
-/

public section

open Filter Topology

namespace TauCeti

/-- For `0 < C`, `C / n` tends to `0` from above as the natural number `n` tends to infinity.

The topology of `𝕜` must make the multiplication and the scalar action of `ℚ≥0` continuous. -/
theorem tendsto_const_div_atTop_nhdsGT_zero_nat {𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [ContinuousSMul ℚ≥0 𝕜] [ContinuousMul 𝕜]
    {C : 𝕜} (hC : 0 < C) :
    Tendsto (fun n : ℕ ↦ C / n) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat C,
    (eventually_gt_atTop 0).mono fun _ hn ↦ div_pos hC (Nat.cast_pos.2 hn)⟩

end TauCeti
