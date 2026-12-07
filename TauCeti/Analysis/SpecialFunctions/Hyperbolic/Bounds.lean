/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Otis Chodosh, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds and nonvanishing estimates for hyperbolic functions

At a positive argument, the real hyperbolic cotangent is strictly smaller than the reciprocal
plus one third of the argument (`Real.cosh_div_sinh_lt_inv_add_div_three`). Two derivative
comparisons, each starting at zero, give the strict inequality. The radius sign is essential.
The Gaussian bound `Real.cosh_le_exp_half_sq` for `cosh` bounds a sum of two exponentials by the
mean and the squared difference of the exponents (`Real.exp_add_exp_le_two_mul_exp`), adapted
from `exp_add_exp_le_two` in `DLMF/Gamma/Inequalities.lean` of
[lean-DLMF](https://github.com/bjbraams/lean-DLMF).

This converts hyperbolic cotangent comparison terms into reciprocal-plus-linear bounds
for distance-support estimates, comparing the matched hyperbolic and linear profiles.

At a nonnegative argument, `sinh x` is at least `x + x ^ 3 / 6`
(`Real.add_pow_three_div_six_le_sinh`), the first two terms of its power series.

For the complex hyperbolic functions on the imaginary axis,
`Complex.cosh_pi_mul_I_div_ne_zero` and `Complex.sinh_ofReal_mul_pi_mul_I_div_ne_zero` give
nonvanishing at rational multiples of `π * I` from the corresponding trigonometric positivity
bounds, and `Complex.norm_ofReal_tanh_lt_one` places the real hyperbolic tangent in the open unit
disc of `ℂ`. Since `cosh t` never vanishes, the real hyperbolic tangent times `cosh t` is `sinh t`
(`Complex.ofReal_tanh_mul_ofReal_cosh`).

Adapted from Otis Chodosh's formalization in
`ForTauCeti/Analysis/SpecialFunctions/Hyperbolic/Bounds.lean` in
[ColdingMinicozziTheory][source].

[source]: https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/6966e539d9352a70e8cdeb9596f6cc098b2a18cb/ForTauCeti/Analysis/SpecialFunctions/Hyperbolic/Bounds.lean
-/

public noncomputable section

open Set

namespace Real

/-- `x + x ^ 3 / 6 ≤ sinh x` for `x ≥ 0`: the first two terms of the power series of
`Real.sinh` bound it from below. -/
theorem add_pow_three_div_six_le_sinh {x : ℝ} (hx : 0 ≤ x) : x + x ^ 3 / 6 ≤ sinh x := by
  have h := sum_le_hasSum (Finset.range 2) (fun n _ ↦ by positivity) (hasSum_sinh x)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  exact h

private theorem sinh_lt_mul_cosh_of_pos {x : ℝ} (hx : 0 < x) : sinh x < x * cosh x := by
  have hd (t : ℝ) : HasDerivAt (fun t ↦ t * cosh t - sinh t) (t * sinh t) t := by
    convert (((hasDerivAt_id t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t)) using 1
    · rfl
    · dsimp
      ring
  have hmono : StrictMonoOn (fun t ↦ t * cosh t - sinh t) (Ici 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).hasDerivWithinAt) fun t ht ↦ by
        rw [interior_Ici, mem_Ioi] at ht
        exact mul_pos ht (sinh_pos_iff.mpr ht)
  have h := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx
  simpa only [zero_mul, sinh_zero, sub_zero, sub_pos] using h

private theorem linear_sinh_sub_mul_cosh_pos {x : ℝ} (hx : 0 < x) :
    0 < (x ^ 2 + 3) * sinh x - 3 * x * cosh x := by
  have hd (t : ℝ) : HasDerivAt (fun t ↦ (t ^ 2 + 3) * sinh t - 3 * t * cosh t)
      (t * (t * cosh t - sinh t)) t := by
    convert (((((hasDerivAt_id t).pow 2).add_const 3).mul (hasDerivAt_sinh t)).sub
      (((hasDerivAt_id t).const_mul 3).mul (hasDerivAt_cosh t))) using 1
    · rfl
    · dsimp
      ring
  have hmono : StrictMonoOn (fun t ↦ (t ^ 2 + 3) * sinh t - 3 * t * cosh t) (Ici 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).hasDerivWithinAt) fun t ht ↦ by
        rw [interior_Ici, mem_Ioi] at ht
        exact mul_pos ht (sub_pos.mpr (sinh_lt_mul_cosh_of_pos ht))
  simpa only [sinh_zero, mul_zero, zero_mul, sub_zero] using
    hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx

/-- At a positive argument, the hyperbolic cotangent is strictly less than the reciprocal
plus one third of that argument. -/
theorem cosh_div_sinh_lt_inv_add_div_three {x : ℝ} (hx : 0 < x) :
    cosh x / sinh x < x⁻¹ + x / 3 := by
  apply (div_lt_iff₀ (sinh_pos_iff.mpr hx)).mpr
  have hpos : 0 < 3 * x := by positivity
  apply (mul_lt_mul_iff_right₀ hpos).mp
  have hfactor : 3 * x * ((x⁻¹ + x / 3) * sinh x) = (x ^ 2 + 3) * sinh x := by
    field_simp [hx.ne']
    ring
  rw [hfactor]
  exact sub_pos.mp (linear_sinh_sub_mul_cosh_pos hx)

/-- The sum of two real exponentials is at most twice the exponential of the mean plus one eighth
of the squared difference: `exp x + exp y ≤ 2 exp ((x + y) / 2 + (x - y)² / 8)`. -/
theorem exp_add_exp_le_two_mul_exp (x y : ℝ) :
    exp x + exp y ≤ 2 * exp ((x + y) / 2 + (x - y) ^ 2 / 8) := by
  have heq : exp x + exp y = 2 * exp ((x + y) / 2) * cosh ((x - y) / 2) := by
    rw [cosh_eq, mul_assoc, mul_div_assoc', mul_add, ← exp_add, ← exp_add]
    ring_nf
  calc exp x + exp y ≤ 2 * exp ((x + y) / 2) * exp (((x - y) / 2) ^ 2 / 2) := by
        rw [heq]
        gcongr
        exact cosh_le_exp_half_sq _
    _ = 2 * exp ((x + y) / 2 + (x - y) ^ 2 / 8) := by
        rw [mul_assoc, ← exp_add]
        ring_nf

end Real

namespace Complex

open scoped Real

/-- The real hyperbolic tangent, viewed in `ℂ`, lies in the open unit disc:
`‖tanh t‖ < 1`. -/
theorem norm_ofReal_tanh_lt_one (t : ℝ) : ‖(Real.tanh t : ℂ)‖ < 1 := by
  rw [norm_real, Real.norm_eq_abs]
  exact Real.abs_tanh_lt_one t

/-- `tanh t cosh t = sinh t` for real `t`, read in `ℂ`; here `cosh t` never vanishes. -/
theorem ofReal_tanh_mul_ofReal_cosh (t : ℝ) :
    (Real.tanh t : ℂ) * Real.cosh t = Real.sinh t := by
  rw [Real.tanh_eq_sinh_div_cosh, ofReal_div,
    div_mul_cancel₀ _ (ofReal_ne_zero.2 (Real.cosh_pos t).ne')]

/-- For a real denominator `2 < x`, `cosh (π * I / x)` is nonzero. -/
theorem cosh_pi_mul_I_div_ne_zero {x : ℝ} (hx : 2 < x) : cosh (π * I / x) ≠ 0 := by
  rw [mul_div_right_comm, ← ofReal_div, cosh_ofReal_mul_I_ne_zero]
  exact (TauCeti.cos_pi_div_pos hx).ne'

/-- For real `0 < x < l`, `sinh (x * (π * I / l))` is nonzero. -/
theorem sinh_ofReal_mul_pi_mul_I_div_ne_zero {x l : ℝ} (h0 : 0 < x) (hx : x < l) :
    sinh ((x : ℂ) * (π * I / l)) ≠ 0 := by
  have h : (x : ℂ) * (π * I / l) = ↑(x * π / l) * I := by
    rw [ofReal_div, ofReal_mul]
    ring
  rw [h, sinh_ofReal_mul_I_ne_zero]
  exact (TauCeti.sin_mul_pi_div_pos h0 hx).ne'

end Complex
