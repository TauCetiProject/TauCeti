/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.Deriv.Integrable
import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.EqOne
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Positive divided differences of the real exponential

The divided difference of the exponential is the integral of the exponential along the segment
between its arguments. In particular it is strictly positive, including when the arguments
coincide. It is jointly real analytic, including on the diagonal. These divided differences
are the scalar coefficients in the derivative of the matrix exponential at a Hermitian matrix.
Symmetrically rescaled, they are at least `1`: `e^(-x/2) [x, y; exp] e^(-y/2) ≥ 1`
(`TauCeti.one_le_exp_mul_dslope_exp_mul_exp`), since for `x ≠ y` the left side is `sinh u / u`
with `u = (y - x) / 2` and `sinh u / u ≥ 1` (`Real.one_le_sinh_div_self`).

At base point `0`, `TauCeti.dslope_exp_zero_of_ne` identifies `dslope exp 0 u` with
`(exp u - 1) / u` away from `0`, so `(exp u - 1) / u` agrees almost everywhere with a continuous
function (`TauCeti.continuous_dslope_exp_zero`) and is interval integrable on every closed interval
(`Real.intervalIntegrable_exp_sub_one_div`, and `Real.intervalIntegrable_one_sub_exp_neg_div` for
`(1 - exp (-t)) / t`), with Taylor series
`∑' n, u ^ n / (n + 1)!` (`Real.hasSum_dslope_exp_zero`, `Real.dslope_exp_zero_eq_tsum`). Termwise
integration and quantitative estimates for the resulting exponential-integral series live in
`TauCeti.Analysis.SpecialFunctions.Exp.ExpIntegralSeries`.

The divided difference `dslope exp 0 w` of the complex exponential vanishes exactly at the nonzero
periods `2πin`, so it is nonzero on the open disc `‖w‖ < 2π` (`Complex.dslope_exp_zero_ne_zero`).
Its reciprocal, the generating function `w / (exp w - 1)` of the Bernoulli numbers, is therefore
holomorphic there.
-/

public section

open Filter MeasureTheory
open scoped ContDiff Nat

namespace Real

/-- The divided difference of the exponential is its average along a segment. -/
theorem dslope_exp_eq_integral (a b : ℝ) :
    dslope exp a b = ∫ t in (0 : ℝ)..1, exp ((1 - t) * a + t * b) := by
  have heq (t : ℝ) : (1 - t) * a + t * b = a + t * (b - a) := by ring
  simp_rw [heq]
  have h := intervalIntegral.integral_unitInterval_deriv_eq_sub
    (by fun_prop : ContinuousOn (fun t : ℝ ↦ exp (a + t * (b - a))) (Set.Icc 0 1))
    (fun t _ ↦ hasDerivAt_exp (a + t * (b - a)))
  simp only [smul_eq_mul, add_sub_cancel] at h
  by_cases hab : b = a
  · simp [hab]
  · rw [dslope_of_ne exp hab, slope_def_field, div_eq_iff (sub_ne_zero.mpr hab)]
    simpa only [mul_comm] using h.symm

/-- All divided differences of the real exponential are strictly positive. -/
theorem dslope_exp_pos (a b : ℝ) : 0 < dslope exp a b := by
  rw [dslope_exp_eq_integral]
  exact intervalIntegral.integral_pos (by norm_num) (by fun_prop)
    (fun t _ ↦ (exp_pos _).le) ⟨0, by simp, exp_pos _⟩

/-- Translating the real exponential divided difference to zero extracts the factor `exp a`. -/
theorem dslope_exp_eq_exp_mul_dslope_zero (a b : ℝ) :
    dslope exp a b = exp a * dslope exp 0 (b - a) := by
  rw [dslope_exp_eq_integral a b, dslope_exp_eq_integral 0 (b - a),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [← exp_add]
  congr 1
  ring

/-- The real exponential divided difference is jointly smooth, including its removable
value at equal arguments. The regularity parameter also permits real analyticity. -/
theorem contDiff_dslope_exp (m : ℕ∞ω) :
    ContDiff ℝ m (fun p : ℝ × ℝ ↦ dslope exp p.1 p.2) := by
  have hz : ContDiff ℝ m (dslope exp 0) :=
    ((analyticOnNhd_rexp (u := Set.univ)).dslope 0).contDiff
  have h : ContDiff ℝ m (fun p : ℝ × ℝ ↦ exp p.1 * dslope exp 0 (p.2 - p.1)) :=
    (contDiff_fst.exp).mul (hz.comp (contDiff_snd.sub contDiff_fst))
  convert h using 1
  funext p
  exact dslope_exp_eq_exp_mul_dslope_zero p.1 p.2

end Real

namespace TauCeti

open _root_.Real

/-- Away from `0`, `dslope exp 0 u = (exp u - 1) / u`. -/
theorem dslope_exp_zero_of_ne {u : ℝ} (hu : u ≠ 0) :
    dslope exp 0 u = (exp u - 1) / u := by
  rw [dslope_of_ne exp hu, slope_def_field, exp_zero, sub_zero]

/-- `dslope exp 0` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_dslope_exp_zero : Continuous (dslope exp 0) :=
  (contDiff_dslope_exp 0).continuous.comp (continuous_const.prodMk continuous_id)

/-- The symmetrically rescaled divided difference of the exponential is at least `1`:
`e^(-x/2) [x, y; exp] e^(-y/2) ≥ 1`. For `x ≠ y` the left side is `sinh u / u` with
`u = (y - x) / 2`, and for `x = y` it is `1`. -/
theorem one_le_exp_mul_dslope_exp_mul_exp (x y : ℝ) :
    1 ≤ exp (-x / 2) * dslope exp x y * exp (-y / 2) := by
  rcases eq_or_ne y x with rfl | hxy
  · have h0 : -y / 2 + y + -y / 2 = 0 := by ring
    rw [dslope_same, Real.deriv_exp, ← exp_add, ← exp_add, h0, exp_zero]
  set u := (y - x) / 2 with hu_def
  have hu : u ≠ 0 := by simpa [hu_def, sub_eq_zero] using hxy
  have hkey : exp (-x / 2) * dslope exp x y * exp (-y / 2) = sinh u / u := by
    have hyx : y - x = 2 * u := by rw [hu_def]; ring
    have h1 : exp (-x / 2) * exp y * exp (-y / 2) = exp u := by
      rw [← exp_add, ← exp_add]; congr 1; rw [hu_def]; ring
    have h2 : exp (-x / 2) * exp x * exp (-y / 2) = exp (-u) := by
      rw [← exp_add, ← exp_add]; congr 1; rw [hu_def]; ring
    rw [dslope_of_ne _ hxy, slope_def_field, sinh_eq, hyx, ← h1, ← h2]
    field_simp
  rw [hkey]
  exact one_le_sinh_div_self hu

end TauCeti

namespace Real

/-- Power series for `dslope exp 0`: `∑' n, u ^ n / (n + 1)! = dslope exp 0 u` for all `u : ℝ`. -/
theorem hasSum_dslope_exp_zero (u : ℝ) :
    HasSum (fun n : ℕ ↦ u ^ n / ((n + 1)! : ℝ)) (dslope exp 0 u) := by
  by_cases hu : u = 0
  · subst hu
    rw [dslope_same, Real.deriv_exp, exp_zero]
    simpa using hasSum_single (0 : ℕ) (f := fun n : ℕ ↦ (0 : ℝ) ^ n / ((n + 1)! : ℝ))
      (fun n hn ↦ by simp [zero_pow hn])
  · have hsumm : Summable fun n : ℕ ↦ u ^ n / ((n + 1)! : ℝ) := by
      refine .of_norm_bounded (summable_pow_div_factorial |u|) fun n ↦ ?_
      simp only [norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
      gcongr
      exact Nat.le_succ n
    rw [TauCeti.dslope_exp_zero_of_ne hu, ← Real.tsum_pow_div_factorial_succ hu]
    exact hsumm.hasSum

/-- `tsum` form of `Real.hasSum_dslope_exp_zero`. -/
theorem dslope_exp_zero_eq_tsum (u : ℝ) :
    dslope exp 0 u = ∑' n : ℕ, u ^ n / ((n + 1)! : ℝ) :=
  (hasSum_dslope_exp_zero u).tsum_eq.symm

/-- The function `u ↦ (exp u - 1) / u` is interval integrable on every closed interval `[a, b]`
(including across `0`). -/
theorem intervalIntegrable_exp_sub_one_div (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ (exp u - 1) / u) volume a b := by
  simpa [div_eq_inv_mul] using
    continuous_exp.locallyIntegrable.intervalIntegrable_inv_smul_sub (differentiableAt_exp (x := 0))
      a b

/-- The function `t ↦ (1 - exp (-t)) / t` is interval integrable on every closed interval `[a, b]`
(including across `0`); it is `(exp u - 1) / u` at `u = -t`. -/
theorem intervalIntegrable_one_sub_exp_neg_div (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - exp (-t)) / t) volume a b := by
  have heq : (fun t : ℝ ↦ (1 - exp (-t)) / t) = fun t : ℝ ↦ (exp (-t) - 1) / (-t) := by
    ext t
    rw [← neg_sub 1 (exp (-t)), neg_div_neg_eq]
  rw [heq]
  simpa only [neg_neg] using
    (IntervalIntegrable.iff_comp_neg (a := -a) (b := -b)).mp
      (intervalIntegrable_exp_sub_one_div (-a) (-b))

end Real

namespace Complex

/-- The divided difference `dslope exp 0 w` of the complex exponential does not vanish on the
open disc `‖w‖ < 2π`: its zeros are the nonzero periods `2πin` of `exp`. -/
theorem dslope_exp_zero_ne_zero {w : ℂ} (hw : ‖w‖ < 2 * Real.pi) : dslope exp 0 w ≠ 0 := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp [dslope_same]
  rw [dslope_of_ne _ hw0, slope_def_field, exp_zero, sub_zero]
  exact div_ne_zero (sub_ne_zero.2 fun h ↦ hw0 (eq_zero_of_exp_eq_one_of_norm_lt h hw)) hw0

end Complex
