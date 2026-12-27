/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Convexity of powers on `[0, ∞]`

The extended nonnegative reals form a module over the semifield `ℝ≥0`. On `[0, ∞]`, the powers
`t ↦ t ^ p` with a real exponent `p ≥ 1` (`ENNReal.convexOn_rpow`) and with a natural exponent
(`ENNReal.convexOn_pow`) are convex over `ℝ≥0`. By `ConvexOn.const_mul`, so are their multiples by
constants of `[0, ∞]`.
-/

public section

open scoped ENNReal NNReal

namespace ENNReal

/-- The power `t ↦ t ^ p` with a real exponent `p ≥ 1` is convex on `[0, ∞]`. -/
theorem convexOn_rpow {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ≥0 Set.univ fun t : ℝ≥0∞ ↦ t ^ p :=
  ⟨convex_univ, fun x _ y _ a b _ _ hab ↦
    rpow_arith_mean_le_arith_mean2_rpow a b x y (by exact_mod_cast hab) hp⟩

/-- The power `t ↦ t ^ n` with a natural exponent is convex on `[0, ∞]`. -/
theorem convexOn_pow (n : ℕ) : ConvexOn ℝ≥0 Set.univ fun t : ℝ≥0∞ ↦ t ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa only [pow_zero] using convexOn_const (1 : ℝ≥0∞) convex_univ
  · simpa only [rpow_natCast] using convexOn_rpow (p := n) (by exact_mod_cast hn)

end ENNReal
