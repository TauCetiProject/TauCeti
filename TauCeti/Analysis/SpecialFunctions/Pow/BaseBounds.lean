/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Real powers of a base between two positive bounds

For `0 < a ≤ x ≤ b` and any real exponent `s`, of either sign, `x ^ s ≤ a ^ s + b ^ s`
(`Real.rpow_le_rpow_add_rpow_of_le_of_le`): the power is monotone in the base for `s ≥ 0` and
antitone for `s ≤ 0`, so it is at most the power of one of the two bounds. This is how a power of
a ratio known only up to constants, such as `2^j / ‖ξ‖` on the support of a Littlewood–Paley
cutoff, is bounded without splitting on the sign of the exponent.

It is the companion, in the base, of `Real.rpow_le_rpow_add_rpow_of_mem_Icc`, which bounds
`u ^ p` for an exponent `p` between two bounds.
-/

public section

namespace Real

/-- For `0 < a ≤ x ≤ b` and any real `s`, `x ^ s ≤ a ^ s + b ^ s`. -/
theorem rpow_le_rpow_add_rpow_of_le_of_le {a b x s : ℝ} (ha : 0 < a) (hax : a ≤ x)
    (hxb : x ≤ b) : x ^ s ≤ a ^ s + b ^ s := by
  rcases le_total 0 s with hs | hs
  · exact (rpow_le_rpow (ha.le.trans hax) hxb hs).trans
      (le_add_of_nonneg_left (rpow_nonneg ha.le s))
  · exact (rpow_le_rpow_of_nonpos ha hax hs).trans
      (le_add_of_nonneg_right (rpow_nonneg (ha.le.trans (hax.trans hxb)) s))

end Real
