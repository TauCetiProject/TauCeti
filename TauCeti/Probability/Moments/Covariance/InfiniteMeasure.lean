/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Covariance
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# Covariances over an infinite measure

Over a measure of infinite total mass, a function in `Lᵖ` with `0 < p < ∞` is small outside a
set of finite measure. Hence for such `X`, `Y` and nonzero constants `a`, `b`, the product
`(X - a) (Y - b)` is not integrable, and the covariance of `X` and `Y` vanishes as soon as both
means are nonzero.

## Main results

* `MeasureTheory.MemLp.not_integrable_sub_const_mul_sub_const`: `(X - a) (Y - b)` is not
  integrable over an infinite measure when `X ∈ Lᵖ`, `Y ∈ L^q` with `0 < p, q < ∞` and `a, b ≠ 0`.
* `ProbabilityTheory.covariance_eq_zero_of_not_isFiniteMeasure`: over an infinite measure, the
  covariance of two functions with nonzero means is `0`.
* `ProbabilityTheory.abs_covariance_le_abs_integral_mul_of_not_isFiniteMeasure`: over an infinite
  measure, the covariance of two square-integrable functions is at most `|∫ X Y|` in absolute value.
-/

public section

open MeasureTheory

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}

namespace MeasureTheory

/-- Over a measure of infinite mass, if `X ∈ Lᵖ` and `Y ∈ L^q` with `0 < p, q < ∞` and `a, b ≠ 0`,
then `(X - a) (Y - b)` is not integrable. -/
theorem MemLp.not_integrable_sub_const_mul_sub_const {p q : ℝ≥0∞} (hX : MemLp X p P)
    (hp : p ≠ 0) (hp' : p ≠ ∞) (hY : MemLp Y q P) (hq : q ≠ 0) (hq' : q ≠ ∞)
    (hP : ¬IsFiniteMeasure P) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬Integrable (fun ω ↦ (X ω - a) * (Y ω - b)) P := by
  intro hint
  have hP' : P Set.univ = ⊤ := by simpa [isFiniteMeasure_iff, lt_top_iff_ne_top] using hP
  have hεa : (‖a‖₊ / 2 : NNReal) ≠ 0 := by simpa using ha
  have hεb : (‖b‖₊ / 2 : NNReal) ≠ 0 := by simpa using hb
  -- Outside the three sets below, `|X - a| ≥ |a| / 2`, `|Y - b| ≥ |b| / 2` and
  -- `|(X - a) (Y - b)| < |a| |b| / 4`, which is impossible; so they cover the whole space.
  have h1 := (memLp_one_iff_integrable.2 hint).meas_ge_lt_top' one_ne_zero ENNReal.one_ne_top
    (ε := ((‖a‖₊ / 2) * (‖b‖₊ / 2) : NNReal)) (by simpa using mul_ne_zero hεa hεb)
  have h2 := hX.meas_ge_lt_top hp hp' hεa
  have h3 := hY.meas_ge_lt_top hq hq' hεb
  have key := ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)).trans_lt
    (ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨h1, h2⟩, h3⟩)
  refine key.ne (eq_top_mono (measure_mono fun ω _ ↦ ?_) hP')
  by_contra hω
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, ENNReal.coe_lt_coe,
    ← NNReal.coe_lt_coe] at hω
  push_cast [Real.norm_eq_abs, abs_mul] at hω
  obtain ⟨⟨hg, hs⟩, ht⟩ := hω
  have a1 : |a| / 2 ≤ |X ω - a| := by
    linarith [abs_sub_abs_le_abs_sub a (X ω), abs_sub_comm a (X ω)]
  have a2 : |b| / 2 ≤ |Y ω - b| := by
    linarith [abs_sub_abs_le_abs_sub b (Y ω), abs_sub_comm b (Y ω)]
  exact hg.not_ge (mul_le_mul a1 a2 (by positivity) (abs_nonneg _))

end MeasureTheory

namespace ProbabilityTheory

/-- Over a measure of infinite mass, the covariance of two functions with nonzero means is `0`. -/
theorem covariance_eq_zero_of_not_isFiniteMeasure (hP : ¬IsFiniteMeasure P) (hX : P[X] ≠ 0)
    (hY : P[Y] ≠ 0) : cov[X, Y; P] = 0 :=
  integral_undef <| (memLp_one_iff_integrable.2 (Integrable.of_integral_ne_zero hX))
    |>.not_integrable_sub_const_mul_sub_const one_ne_zero ENNReal.one_ne_top
      (memLp_one_iff_integrable.2 (Integrable.of_integral_ne_zero hY)) one_ne_zero
      ENNReal.one_ne_top hP hX hY

/-- Over a measure of infinite mass, the covariance of two square-integrable functions is at most
`|∫ X Y|` in absolute value. -/
theorem abs_covariance_le_abs_integral_mul_of_not_isFiniteMeasure (hP : ¬IsFiniteMeasure P)
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) : |cov[X, Y; P]| ≤ |∫ ω, X ω * Y ω ∂P| := by
  by_cases hab : P[X] ≠ 0 ∧ P[Y] ≠ 0
  · simp [covariance_eq_zero_of_not_isFiniteMeasure hP hab.1 hab.2]
  by_cases h : Integrable (fun ω ↦ (X ω - P[X]) * (Y ω - P[Y])) P
  swap
  · simp [covariance, integral_undef h]
  -- One of the means is zero, so the terms of first order integrate to zero.
  have hXY : Integrable (fun ω ↦ X ω * Y ω) P := hX.integrable_mul hY
  have h0 : ∫ ω, (X ω * Y ω - (X ω - P[X]) * (Y ω - P[Y])) ∂P = 0 := by
    rcases not_and_or.1 hab with h' | h' <;>
      simp [not_not.1 h', mul_sub, sub_mul, integral_const_mul, integral_mul_const]
  rw [integral_sub hXY h, sub_eq_zero] at h0
  rw [covariance, h0]

end ProbabilityTheory
