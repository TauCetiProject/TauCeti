/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import TauCeti.Analysis.SpecialFunctions.Pow.PositiveRootLift.Basic
import Mathlib.NumberTheory.Niven

/-!
# Algebraicity of rational powers and of root lifts

A rational power `t ^ q` of a real number `t` that is algebraic over `ℚ` is again algebraic
(`Real.isIntegral_rpow_ratCast`). For `t ≥ 0` it is an integer power of the `n`-th root of `t`,
where `n` is the denominator of `q`. For `t < 0` the real power is `(-t) ^ q * cos (q π)`, and
`cos (q π)` is algebraic by Niven's theory. Consequently every coordinate of the positive root
lift of a tuple of algebraic numbers is algebraic (`TauCeti.isIntegral_positiveRootLift`).

## Main results

* `Real.isIntegral_rpow_ratCast`: rational powers of algebraic real numbers are algebraic.
* `TauCeti.isIntegral_positiveRootLift`: if `x i` is algebraic over `ℚ`, so is every
  `positiveRootLift d x i`.
-/

public section

namespace Real

/-- **Rational powers of algebraic numbers are algebraic.** If the real number `t` is algebraic
over `ℚ`, so is the real power `t ^ q` for every `q : ℚ`. -/
theorem isIntegral_rpow_ratCast {t : ℝ} (ht : IsIntegral ℚ t) (q : ℚ) :
    IsIntegral ℚ (t ^ (q : ℝ)) := by
  -- For `s ≥ 0`, `s ^ q = (s ^ (1 / q.den)) ^ q.num`, an integer power of an algebraic root.
  have key {s : ℝ} (hs : 0 ≤ s) (hsI : IsIntegral ℚ s) : IsIntegral ℚ (s ^ (q : ℝ)) := by
    have hroot : IsIntegral ℚ (s ^ ((q.den : ℝ)⁻¹)) :=
      IsIntegral.of_pow q.den_pos (by rwa [rpow_inv_natCast_pow hs q.den_ne_zero])
    rw [Rat.cast_def, div_eq_inv_mul, rpow_mul hs, rpow_intCast]
    exact hroot.zpow _
  rcases le_or_gt 0 t with h0 | h0
  · exact key h0 ht
  -- For `t < 0` the real power is `(-t) ^ q * cos (q π)`, and `cos (q π)` is algebraic.
  have hcos : IsIntegral ℚ (cos (q * π)) :=
    ((isAlgebraic_cos_rat_mul_pi q).extendScalars (S := ℚ)
      (algebraMap ℤ ℚ).injective_int).isIntegral
  rw [rpow_def_of_neg h0, ← log_neg_eq_log, ← rpow_def_of_pos (neg_pos.2 h0)]
  exact (key (neg_nonneg.2 h0.le) ht.neg).mul hcos

end Real

namespace TauCeti

variable {ι : Type*} {x : ι → ℝ} {i : ι}

/-- **Root lifts of algebraic numbers are algebraic.** If `x i` is algebraic over `ℚ`, then so is
`positiveRootLift d x i`, for every `d`. -/
theorem isIntegral_positiveRootLift (hx : IsIntegral ℚ (x i)) (d : ℕ) :
    IsIntegral ℚ (positiveRootLift d x i) := by
  rw [positiveRootLift_apply]
  simpa using Real.isIntegral_rpow_ratCast hx (d : ℚ)⁻¹

end TauCeti
