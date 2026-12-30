/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import TauCeti.MeasureTheory.Group.Circle
import TauCeti.Analysis.Polynomial.MahlerMeasure
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap

/-!
# The Mahler measure of a complex polynomial as an integral over the circle

For `Q ∈ ℂ[X]`, Mathlib's `Polynomial.logMahlerMeasure Q` is the circle average of
`log ‖Q‖` on the unit circle. Parametrizing the circle by `s ↦ e^{2πi s}`, `s ∈ [0, 1]`, it is
the integral `∫_{[0,1]} log ‖Q(e^{2πi s})‖ ds`. It is also the integral of `log ‖Q‖` over
`Circle` against normalized arc length.

## Main results

* `Polynomial.integrable_log_norm_eval_circle` and `Polynomial.integral_log_norm_eval_circle`:
  `log ‖Q‖` is integrable against normalized arc length on `Circle`, with integral
  `Q.logMahlerMeasure`.
* `Polynomial.integrableOn_log_norm_eval_exp_two_pi_I_mul`: `s ↦ log ‖Q(e^{2πi s})‖` is
  integrable on `[0, 1]`.
* `Polynomial.integral_log_norm_eval_exp_two_pi_I_mul`: its integral is `Q.logMahlerMeasure`.
* `Polynomial.integral_norm_log_norm_eval_exp_two_pi_I_mul_le`: if `‖Q‖ ≤ C` on the circle, then
  `∫_{[0,1]} |log ‖Q(e^{2πi s})‖| ds ≤ 2 log⁺ C - log ‖a‖`, with `a` the leading coefficient.
* `Polynomial.countable_setOf_eval_exp_two_pi_I_mul_eq_zero`: for `Q ≠ 0`, the set of `s ∈ ℝ`
  with `Q(e^{2πi s}) = 0` is countable.

The proofs of the statements over `[0, 1]` and `ℝ` are adapted from B. Braams, `lean-POLY`
(<https://github.com/bjbraams/lean-POLY>), file `POLY/IntegerPolynomial/SeveralVariables.lean`.
-/

public section

open MeasureTheory

namespace Polynomial

/-- The logarithm of the norm of a complex polynomial is integrable against normalized arc length on
the unit circle. -/
theorem integrable_log_norm_eval_circle (Q : ℂ[X]) :
    Integrable (fun z : Circle ↦ Real.log ‖Q.eval (z : ℂ)‖) TauCeti.normalizedCircleArcLength :=
  (TauCeti.integrable_normalizedCircleArcLength_iff (g := fun z ↦ Real.log ‖Q.eval z‖)).2
    ((circleIntegrable_def _ _ _).2 Q.intervalIntegrable_mahlerMeasure)

/-- The logarithmic Mahler measure of `Q` is the integral of `log ‖Q‖` against normalized arc length
on the unit circle. -/
theorem integral_log_norm_eval_circle (Q : ℂ[X]) :
    ∫ z : Circle, Real.log ‖Q.eval (z : ℂ)‖ ∂TauCeti.normalizedCircleArcLength =
      Q.logMahlerMeasure := by
  rw [TauCeti.integral_normalizedCircleArcLength fun z ↦ Real.log ‖Q.eval z‖, logMahlerMeasure_def]

/-- The function `s ↦ log ‖Q(e^{2πi s})‖` is integrable on `[0, 1]`. -/
theorem integrableOn_log_norm_eval_exp_two_pi_I_mul (Q : ℂ[X]) :
    IntegrableOn (fun s : ℝ ↦ Real.log ‖Q.eval (Complex.exp (2 * Real.pi * Complex.I * s))‖)
      (Set.Icc 0 1) := by
  have h := (intervalIntegrable_mahlerMeasure (p := Q)).comp_mul_left (c := 2 * Real.pi)
  rw [zero_div, div_self (by positivity)] at h
  rw [integrableOn_Icc_iff_integrableOn_Ioc, ← intervalIntegrable_iff_integrableOn_Ioc_of_le
    zero_le_one]
  simpa only [TauCeti.circleMap_zero_one_two_pi_mul] using h

/-- The logarithmic Mahler measure of `Q` is `∫_{[0,1]} log ‖Q(e^{2πi s})‖ ds`. -/
theorem integral_log_norm_eval_exp_two_pi_I_mul (Q : ℂ[X]) :
    ∫ s in Set.Icc (0 : ℝ) 1, Real.log ‖Q.eval (Complex.exp (2 * Real.pi * Complex.I * s))‖ =
      Q.logMahlerMeasure := by
  simp_rw [← TauCeti.circleMap_zero_one_two_pi_mul]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left (fun θ ↦ Real.log ‖Q.eval (circleMap 0 1 θ)‖)
      (by positivity), mul_zero, mul_one, logMahlerMeasure_def, Real.circleAverage_def,
    smul_eq_mul]

/-- If `‖Q‖ ≤ C` on the unit circle, then `∫_{[0,1]} |log ‖Q(e^{2πi s})‖| ds ≤ 2 log⁺ C - log ‖a‖`,
where `a` is the leading coefficient of `Q`. -/
theorem integral_norm_log_norm_eval_exp_two_pi_I_mul_le {Q : ℂ[X]} {C : ℝ}
    (hQ : ∀ s : ℝ, ‖Q.eval (Complex.exp (2 * Real.pi * Complex.I * s))‖ ≤ C) :
    ∫ s in Set.Icc (0 : ℝ) 1, ‖Real.log ‖Q.eval (Complex.exp (2 * Real.pi * Complex.I * s))‖‖ ≤
      2 * Real.posLog C - Real.log ‖Q.leadingCoeff‖ := by
  set q : ℝ → ℂ := fun s ↦ Q.eval (Complex.exp (2 * Real.pi * Complex.I * s))
  have hint : IntegrableOn (fun s ↦ Real.log ‖q s‖) (Set.Icc 0 1) :=
    integrableOn_log_norm_eval_exp_two_pi_I_mul Q
  -- from above `log ‖Q‖ ≤ log⁺ C`, and Jensen's formula gives `∫ log ‖Q‖ ≥ log ‖a‖`
  have hle (s : ℝ) : ‖Real.log ‖q s‖‖ ≤ 2 * Real.posLog C - Real.log ‖q s‖ := by
    have h1 := Real.half_mul_log_add_log_abs (x := ‖q s‖)
    have h2 := Real.posLog_le_posLog ((neg_nonpos.mpr zero_le_one).trans (norm_nonneg _)) (hQ s)
    rw [Real.norm_eq_abs]
    linarith
  have hjensen := log_norm_leadingCoeff_le_logMahlerMeasure Q
  calc ∫ s in Set.Icc (0 : ℝ) 1, ‖Real.log ‖q s‖‖
      ≤ ∫ s in Set.Icc (0 : ℝ) 1, (2 * Real.posLog C - Real.log ‖q s‖) :=
        integral_mono hint.norm ((integrable_const _).sub hint) hle
    _ = 2 * Real.posLog C - Q.logMahlerMeasure := by
        rw [integral_sub (integrable_const _) hint, integral_const,
          integral_log_norm_eval_exp_two_pi_I_mul]
        simp
    _ ≤ _ := by linarith

/-- For `Q ≠ 0`, the set of `s ∈ ℝ` with `Q(e^{2πi s}) = 0` is countable. -/
theorem countable_setOf_eval_exp_two_pi_I_mul_eq_zero {Q : ℂ[X]} (hQ : Q ≠ 0) :
    {s : ℝ | Q.eval (Complex.exp (2 * Real.pi * Complex.I * s)) = 0}.Countable := by
  have hsub : {s : ℝ | Q.eval (Complex.exp (2 * Real.pi * Complex.I * s)) = 0} ⊆
      ⋃ z ∈ Q.roots.toFinset, {s : ℝ | Complex.exp (2 * Real.pi * Complex.I * s) = z} := by
    intro s hs
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Multiset.mem_toFinset, exists_prop,
      exists_eq_right']
    exact (mem_roots hQ).mpr hs
  refine (Set.Countable.biUnion Q.roots.toFinset.countable_toSet fun z _ ↦ ?_).mono hsub
  by_cases h : ∃ s₀ : ℝ, Complex.exp (2 * Real.pi * Complex.I * s₀) = z
  · obtain ⟨s₀, rfl⟩ := h
    refine (Set.countable_range fun n : ℤ ↦ s₀ + n).mono fun s hs ↦ ?_
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hs
    refine ⟨n, ?_⟩
    have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : ((s₀ + n : ℝ) : ℂ) = s := by
      apply mul_left_cancel₀ h2
      push_cast
      linear_combination -hn
    exact_mod_cast this
  · simp only [not_exists] at h
    simp [h]

end Polynomial
