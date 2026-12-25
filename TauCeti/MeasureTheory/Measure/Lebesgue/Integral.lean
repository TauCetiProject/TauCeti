/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integrals of functions of absolute value and translated interval indicators

The radial integral formula reduces the integral of a vector-valued function of `|x|`
to an integral over the positive half-line. The integral of the product of two translated
interval indicators gives the length of their overlap.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- The integral over `ℝ` of `x ↦ f |x|` is twice the integral of `f` over `(0, ∞)`, for a
function `f` with values in any real normed space (Mathlib's `integral_comp_abs` is the
real-valued case). -/
theorem integral_comp_abs_eq_two_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} : ∫ x, f |x| = (2 : ℝ) • ∫ x in Ioi (0 : ℝ), f x := by
  simpa only [Real.norm_eq_abs, Module.finrank_self, Real.volume_real_ball zero_le_one,
    mul_one, Nat.sub_self, pow_zero, one_smul] using
    integral_fun_norm_addHaar (volume : Measure ℝ) f

/-- The overlap of two intervals of length `a` with left end points `-x` and `-y`, written as an
integral of indicators, is `(a - |x - y|)₊`. -/
theorem integral_indicator_Icc_mul (a x y : ℝ) :
    ∫ s, (Icc 0 a).indicator 1 (s + x) * (Icc 0 a).indicator (1 : ℝ → ℝ) (s + y) =
      max (a - |x - y|) 0 := by
  have h : (fun s ↦ (Icc 0 a).indicator 1 (s + x) * (Icc 0 a).indicator (1 : ℝ → ℝ) (s + y)) =
      (Icc (max (-x) (-y)) (min (-x + a) (-y + a))).indicator 1 := by
    rw [← Icc_inter_Icc, inter_indicator_one]
    ext s
    simp [indicator_apply, neg_le_iff_add_nonneg, neg_add_eq_sub, le_sub_iff_add_le]
  rw [h, integral_indicator_one measurableSet_Icc, measureReal_def, volume_Icc_max_min_add_add,
    ENNReal.toReal_ofReal', neg_sub_neg, abs_sub_comm]

end TauCeti
