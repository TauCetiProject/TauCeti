/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Mass cannot split under a concave power

For `0 < t ≤ 1` and `0 ≤ α ≤ 1`, the power `u ↦ u ^ t` lies above the diagonal on `[0, 1]`, so
`α ^ t + (1 - α) ^ t ≥ α + (1 - α) = 1`. Hence, if `c (1 - α) ^ t + Y α ^ t ≤ Y` for constants
`0 < c` and `Y < c`, the mass `α` must be `1`: for `Y ≤ 0` because `Y α ^ t ≥ Y` forces
`c (1 - α) ^ t ≤ 0`, and for `Y > 0` because rearranging gives
`(c - Y) (1 - α) ^ t ≤ Y (1 - α ^ t - (1 - α) ^ t) ≤ 0`. Either way `(1 - α) ^ t = 0`.

This is the arithmetic of the dichotomy step of concentration-compactness arguments: when a
minimization problem with constant `Y` splits a unit mass into a part `α` that stays and a part
`1 - α` that concentrates at a strictly higher cost `c > Y`, no mass can be lost. It closes the
compactness argument for Yamabe minimizing sequences below the sphere threshold
(`TauCeti.Analysis.PDE.Yamabe.Compactness`).

## Main results

* `Real.eq_one_of_mul_rpow_add_mul_rpow_le`: if `c (1 - α) ^ t + Y α ^ t ≤ Y` with `0 ≤ α ≤ 1`,
  `0 < t ≤ 1`, `0 < c` and `Y < c`, then `α = 1`.
-/

public section

namespace Real

/-- **No splitting of mass under a concave power.** If `c (1 - α) ^ t + Y α ^ t ≤ Y` with
`0 ≤ α ≤ 1`, `0 < t ≤ 1`, `0 < c` and `Y < c`, then `α = 1`. -/
theorem eq_one_of_mul_rpow_add_mul_rpow_le {Y c t α : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hc : 0 < c) (hYc : Y < c)
    (h : c * (1 - α) ^ t + Y * α ^ t ≤ Y) : α = 1 := by
  set s := (1 - α) ^ t
  have hs : s = 0 := by
    refine le_antisymm (not_lt.1 fun hs ↦ ?_) (rpow_nonneg (by linarith) t)
    rcases le_or_gt Y 0 with hY | hY
    · -- For `Y ≤ 0`, `Y α ^ t ≥ Y`, so `c s ≤ 0`.
      have hαt : α ^ t ≤ 1 := rpow_le_one hα0 hα1 ht0.le
      nlinarith [mul_pos hc hs]
    · -- For `Y > 0`, `α ^ t + s ≥ α + (1 - α) = 1`, so `c s ≤ Y s`.
      have h1 : α ≤ α ^ t := self_le_rpow_of_le_one hα0 hα1 ht1
      have h2 : 1 - α ≤ s := self_le_rpow_of_le_one (by linarith) (by linarith) ht1
      nlinarith [mul_pos (sub_pos.2 hYc) hs]
  linarith [(rpow_eq_zero (by linarith) ht0.ne').1 hs]

end Real
