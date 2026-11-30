/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Bounds on the mixed logarithmic rate

The rate `log x / (√(log x) + log q)` appears in prime number estimates that are uniform in a
conductor `q`: it grows like `√(log x)` when `q` is small and like `log x / log q` when `q` is
large. Outside the range where such an estimate comes from an explicit formula, namely when the
cutoff `x` is bounded or when `√x ≤ q`, the rate is bounded. There the corresponding mixed
exponential is bounded below by a positive constant, so a trivial bound can be absorbed into it.
-/

public section

namespace Real

/-- The mixed rate `log x / (√(log x) + log q)` is at most `max 2 (√(log X))` when either the
cutoff is bounded, `x ≤ X`, or the conductor is large, `√x ≤ q`. In the first case the rate is at
most `√(log x) ≤ √(log X)`; in the second `log x ≤ 2 log q`, so it is at most `2`. -/
theorem log_div_sqrt_log_add_log_le_max {q x X : ℝ} (hq : 1 < q) (hx : 1 ≤ x)
    (h : x ≤ X ∨ √x ≤ q) :
    log x / (√(log x) + log q) ≤ max 2 (√(log X)) := by
  have hlogq := log_pos hq
  have hden : 0 < √(log x) + log q := by positivity
  rcases h with hxX | hqx
  · have hs := sqrt_le_sqrt (log_le_log (zero_lt_one.trans_le hx) hxX)
    refine ((div_le_iff₀ hden).mpr ?_ : log x / (√(log x) + log q) ≤ √(log X)).trans
      (le_max_right _ _)
    calc
      log x = √(log x) * √(log x) := by rw [← pow_two, sq_sqrt (log_nonneg hx)]
      _ ≤ √(log X) * (√(log x) + log q) := by gcongr; linarith
  · have hlog := log_le_log (sqrt_pos.mpr (zero_lt_one.trans_le hx)) hqx
    rw [log_sqrt (by positivity : 0 ≤ x)] at hlog
    have hrate : log x / (√(log x) + log q) ≤ 2 := by
      apply (div_le_iff₀ hden).mpr
      linarith [sqrt_nonneg (log x)]
    exact hrate.trans (le_max_left _ _)

end Real
