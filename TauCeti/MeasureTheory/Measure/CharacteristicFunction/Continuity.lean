/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Topology.Circle.Metric

/-!
# Bounds for the modulus of continuity of a characteristic function

`MeasureTheory.Measure.norm_charFun_sub_charFun_le` bounds the difference at two frequencies
by their distance and the mass outside a ball. It is used both for locally uniform convergence
under weak convergence and for concentration of arrays of laws.

`MeasureTheory.Measure.eNorm_charFun_sub_charFun_le` bounds the same difference at the frequencies
`s` and `t` by `(2 + ‖s - t‖) ∫ min (‖x‖, 1) dμ`. For laws `μ` concentrating at the origin, such as
the laws of the increments of a process over short times, it is of the order of the truncated first
moment.

## References

* V. V. Petrov, *Sums of Independent Random Variables*, Springer, 1975, Theorem I.9, p. 15.
-/

public section

open MeasureTheory Filter Set Complex TauCeti
open scoped Topology RealInnerProductSpace

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- `|e^{i⟪x, s⟫} - e^{i⟪x, t⟫}| ≤ ‖x‖ ‖s - t‖`: `Circle.exp` is `1`-Lipschitz, and
`|⟪x, s⟫ - ⟪x, t⟫| = |⟪x, s - t⟫|`. -/
private lemma norm_exp_inner_mul_I_sub_le (x s t : E) :
    ‖cexp (⟪x, s⟫ * I) - cexp (⟪x, t⟫ * I)‖ ≤ ‖x‖ * ‖s - t‖ := by
  have h := lipschitzWith_one_circleExp.dist_le_mul ⟪x, s⟫ ⟪x, t⟫
  rw [Circle.dist_eq_norm_coe_sub, Circle.coe_exp, Circle.coe_exp, NNReal.coe_one, one_mul,
    Real.dist_eq, ← inner_sub_right] at h
  exact h.trans (abs_real_inner_le_norm x (s - t))

/-- **Modulus of continuity of a characteristic function.** For a measure `μ`, a radius
`R ≥ 0` and frequencies `s`, `t`,
`‖charFun μ s - charFun μ t‖ ≤ R * ‖s - t‖ * μ.real univ + 2 * μ.real {x | R < ‖x‖}`: on the
ball of radius `R` the integrands differ by at most `R * ‖s - t‖`, and outside it by at most `2`.
For a measure that is not finite both characteristic functions are `0`. -/
theorem MeasureTheory.Measure.norm_charFun_sub_charFun_le (μ : Measure E) {R : ℝ}
    (hR : 0 ≤ R) (s t : E) :
    ‖charFun μ s - charFun μ t‖ ≤
      R * ‖s - t‖ * μ.real univ + 2 * μ.real {x | R < ‖x‖} := by
  by_cases hμ : ¬ IsFiniteMeasure μ
  · rw [charFun_of_not_isFiniteMeasure hμ]
    simp only [Pi.zero_apply, sub_self, norm_zero]
    positivity
  rw [not_not] at hμ
  have hA : MeasurableSet {x : E | R < ‖x‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have hbound : ∀ x : E, ‖cexp (⟪x, s⟫ * I) - cexp (⟪x, t⟫ * I)‖ ≤
      R * ‖s - t‖ + {x : E | R < ‖x‖}.indicator (fun _ ↦ (2 : ℝ)) x := by
    intro x
    by_cases hx : R < ‖x‖
    · rw [indicator_of_mem hx]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I]
      nlinarith [norm_nonneg (s - t)]
    · rw [indicator_of_notMem hx, add_zero]
      exact (norm_exp_inner_mul_I_sub_le x s t).trans
        (mul_le_mul_of_nonneg_right (not_lt.1 hx) (norm_nonneg _))
  rw [charFun_apply, charFun_apply, ← integral_sub (integrable_exp_inner_mul_I s)
    (integrable_exp_inner_mul_I t)]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
    ((integrable_const _).add ((integrable_const _).indicator hA)) (ae_of_all _ hbound)).trans_eq ?_
  rw [integral_add' (integrable_const _) ((integrable_const _).indicator hA), integral_const,
    integral_indicator_const _ hA, smul_eq_mul, smul_eq_mul]
  ring

/-- **Modulus of continuity by the truncated first moment.** For a measure `μ` and frequencies `s`,
`t`, `‖charFun μ s - charFun μ t‖ ≤ (2 + ‖s - t‖) ∫ min (‖x‖, 1) dμ`, since
`|e^{i⟪x, s⟫} - e^{i⟪x, t⟫}| ≤ min (2, ‖x‖ ‖s - t‖)`. For a measure that is not finite both
characteristic functions are `0`. -/
theorem MeasureTheory.Measure.eNorm_charFun_sub_charFun_le (μ : Measure E) (s t : E) :
    ‖charFun μ s - charFun μ t‖ₑ ≤ (2 + ‖s - t‖ₑ) * ∫⁻ x, min ‖x‖ₑ 1 ∂μ := by
  by_cases hμ : ¬ IsFiniteMeasure μ
  · simp [charFun_of_not_isFiniteMeasure hμ]
  rw [not_not] at hμ
  rw [charFun_apply, charFun_apply, ← integral_sub (integrable_exp_inner_mul_I s)
    (integrable_exp_inner_mul_I t), ← lintegral_const_mul _ (by fun_prop)]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
  rw [mul_min, mul_one]
  refine le_min ?_ ?_
  · calc ‖cexp (⟪x, s⟫ * I) - cexp (⟪x, t⟫ * I)‖ₑ ≤ ‖x‖ₑ * ‖s - t‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm x, ← ofReal_norm (s - t),
            ← ENNReal.ofReal_mul (norm_nonneg x)]
          exact ENNReal.ofReal_le_ofReal (norm_exp_inner_mul_I_sub_le x s t)
      _ ≤ (2 + ‖s - t‖ₑ) * ‖x‖ₑ := by rw [mul_comm]; gcongr; exact le_add_self
  · refine le_add_right (eNorm_sub_le.trans_eq ?_)
    rw [eNorm_exp_ofReal_mul_I, eNorm_exp_ofReal_mul_I, one_add_one_eq_two]
