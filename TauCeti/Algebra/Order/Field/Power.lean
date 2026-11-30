/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Power bounds in ordered fields

Bernoulli's inequality bounds powers of a base near one uniformly up to a given exponent.
-/

public section

namespace TauCeti

/-- If the base is at least `1 - p / (N + 1)` and at least `-1`, then its powers with
exponents up to `N + 1` are at least `1 - p` for nonnegative `p`. -/
theorem one_sub_le_pow_of_le {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {p c : 𝕜} {d N : ℕ} (hp : 0 ≤ p) (hdN : d ≤ N + 1)
    (hc : -1 ≤ c) (hbase : 1 - p / (N + 1) ≤ c) :
    1 - p ≤ c ^ d := by
  have hdiv : (d : 𝕜) * (p / (N + 1)) ≤ p := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm p]
    have hd : (d : 𝕜) ≤ (N : 𝕜) + 1 := by exact_mod_cast hdN
    exact mul_le_mul_of_nonneg_right hd hp
  have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hbase 1) (Nat.cast_nonneg d)
  exact (by linarith : 1 - p ≤ 1 + d * (c - 1)).trans (one_add_mul_sub_le_pow hc d)

end TauCeti
