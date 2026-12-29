/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Finite-time integral of an exponential with shifted rate

A shift to a positive decay rate gives a bound uniform over rates bounded below,
even when the unshifted exponential grows.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- On `(0,T]`, shifting the rate from `a` to `a + c` costs at most a factor of
`exp (|c| * T)` in the half-line integral bound. -/
theorem lintegral_Ioc_ofReal_exp_neg_mul_le {a c : ℝ} (T : ℝ) (ha : 0 < a + c) :
    ∫⁻ r in Ioc 0 T, ENNReal.ofReal (Real.exp (-(a * r))) ≤
      ENNReal.ofReal (Real.exp (|c| * T) / (a + c)) := by
  calc
    _ ≤ ∫⁻ r in Ioc 0 T, ENNReal.ofReal
        (Real.exp (|c| * T) * Real.exp (-(a + c) * r)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      apply ENNReal.ofReal_le_ofReal
      rw [← Real.exp_add, Real.exp_le_exp]
      have hc := (mul_le_mul_of_nonneg_right (le_abs_self c) hr.1.le).trans
        (mul_le_mul_of_nonneg_left hr.2 (abs_nonneg c))
      linarith
    _ ≤ ∫⁻ r in Ioi 0, ENNReal.ofReal
        (Real.exp (|c| * T) * Real.exp (-(a + c) * r)) :=
      lintegral_mono_set Ioc_subset_Ioi_self
    _ = _ := by
      simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioi_ofReal_exp_neg_mul ha,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, div_eq_mul_inv]

end TauCeti
