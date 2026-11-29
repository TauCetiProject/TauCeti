/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Differences of complex powers divided by the exponent

On a positive real interval above one, the increment of a complex power divided by its
exponent is bounded by the same increment at any positive real exponent above its real part.
This avoids a reciprocal-norm loss near exponent zero.
-/

public section

namespace Complex

/-- Integrating the real-variable power derivative bounds the difference quotient by the
increment at a real majorant exponent. At exponent zero the quotient is totalized to zero. -/
theorem norm_sub_cpow_div_le_sub_rpow_div {a b σ : ℝ} {z : ℂ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hσ : 0 < σ) (hz : z.re ≤ σ) :
    ‖((b : ℂ) ^ z - (a : ℂ) ^ z) / z‖ ≤ (b ^ σ - a ^ σ) / σ := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hI : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    exact fun h ↦ ha₀.not_ge h.1
  rcases eq_or_ne z 0 with rfl | hz₀
  · simpa using div_nonneg
      (sub_nonneg.mpr (Real.rpow_le_rpow (zero_le_one.trans ha) hab hσ.le)) hσ.le
  have hcomp : ‖∫ t in a..b, (t : ℂ) ^ (z - 1)‖ ≤ ∫ t in a..b, t ^ (σ - 1) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hab (Filter.Eventually.of_forall ?_) ?_
    · intro t ht
      have ht₁ := ha.trans ht.1.le
      rw [norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le ht₁), sub_re, one_re]
      exact Real.rpow_le_rpow_of_exponent_le ht₁ (sub_le_sub_right hz _)
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hab]
      exact continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ha₀.trans_le ht.1).ne'
  have hz' : z - 1 ≠ -1 := fun h ↦ hz₀ (by linear_combination h)
  have hs' : -1 < σ - 1 := by linarith
  simpa only [integral_cpow (.inr ⟨hz', hI⟩), integral_rpow (.inl hs'), sub_add_cancel]
    using hcomp

end Complex
