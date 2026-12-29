/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerBounds
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The regularized incomplete beta function

For positive shape parameters `a` and `b` the *regularized incomplete beta function* is
`I_x(a, b) = (∫ t in 0..x, t ^ (a - 1) * (1 - t) ^ (b - 1)) / Β(a, b)`, where `Β` is Euler's beta
function `ProbabilityTheory.beta`. It is the cumulative distribution function of the beta law, and
it also expresses the cumulative distribution functions of Student's `t`, Fisher's `F` and the
negative binomial law, together with the binomial tail.

`TauCeti.regularizedIncompleteBeta` clamps its argument to `[0, 1]`, so it is defined — and equal
to the cdf of the beta law — on all of `ℝ`. Outside the positive parameter range it is zero, with
one deliberate exception: `regularizedIncompleteBeta 0 b x = 1` for `0 < b` and `0 ≤ x`. This
records the cdf of the weak limit `betaMeasure a b → Measure.dirac 0` as `a → 0⁺`, and it is what
makes the binomial-tail formula `(binomial n p).real {k | m ≤ k} = I_p(m, n - m + 1)` hold at
`m = 0` without a separate case.

The real-variable theory of Euler's beta integral that the construction rests on lives in
`TauCeti/Analysis/SpecialFunctions/Beta/Basic.lean`.

## Main results

* `TauCeti.incompleteBeta` — the unnormalized incomplete beta function
  `B_x(a, b) = ∫ t in 0..x, t ^ (a - 1) * (1 - t) ^ (b - 1)`
  ([DLMF 8.17.1](https://dlmf.nist.gov/8.17.E1)), with `TauCeti.incompleteBeta_def`;
* `TauCeti.incompleteBeta_zero_left` — the totalized value `B_x(0, b) = 0`;
* `TauCeti.incompleteBeta_zero`, `TauCeti.incompleteBeta_one_right` and
  `TauCeti.incompleteBeta_one_eq_beta` — the values `B_0(a, b) = 0`, `B_x(a, 1) = x ^ a / a` for
  `0 ≤ a`, and `B_1(a, b) = Β(a, b)` for `0 ≤ a` and `0 ≤ b`;
* `TauCeti.abs_incompleteBeta_le` — the bound
  `|B_x(a, b)| ≤ max 1 ((1 - x) ^ (b - 1)) * (x ^ a / a)` for `0 ≤ a`, `0 ≤ x < 1` and every real
  `b`;
* `TauCeti.mul_incompleteBeta_eq_add_mul_add_one_left_sub_one_right` — the antidiagonal step
  `a B_x(a, b) = x ^ a (1 - x) ^ (b - 1) + (b - 1) B_x(a + 1, b - 1)` for `0 < a`, `x < 1` and
  every real `b`;
* `TauCeti.regularizedIncompleteBeta` — the definition;
* `TauCeti.regularizedIncompleteBeta_eq_incompleteBeta_div` and
  `TauCeti.regularizedIncompleteBeta_eq_incompleteBeta_div_of_mem_Icc` — the normalization
  `I_x(a, b) = B_x(a, b) / Β(a, b)` for `a, b > 0`, with the clamp displayed and with the clamp
  already discharged on `[0, 1]`;
* `TauCeti.regularizedIncompleteBeta_def_of_pos` and
  `TauCeti.regularizedIncompleteBeta_def_of_mem_Icc` — the defining normalized integral, with the
  clamp displayed and with the clamp already discharged on `[0, 1]`;
* `TauCeti.regularizedIncompleteBeta_zero_left` — the value `1` at the boundary `a = 0`;
* `TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos`,
  `TauCeti.regularizedIncompleteBeta_eq_zero_of_neg` and
  `TauCeti.regularizedIncompleteBeta_eq_one_of_one_le` — the values `0` and `1` off `(0, 1)`;
* `TauCeti.regularizedIncompleteBeta_eq_zero_of_neg_left` and
  `TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos_right` — the default value `0` outside the
  parameter range;
* `TauCeti.regularizedIncompleteBeta_monotone` — monotonicity, for every choice of parameters;
* `TauCeti.regularizedIncompleteBeta_nonneg` and `TauCeti.regularizedIncompleteBeta_le_one` —
  the range `[0, 1]`, for every choice of parameters;
* `TauCeti.continuous_regularizedIncompleteBeta` — continuity on all of `ℝ`;
* `TauCeti.hasDerivAt_regularizedIncompleteBeta` — the derivative on `(0, 1)`;
* `TauCeti.strictMonoOn_regularizedIncompleteBeta` — strict monotonicity on `[0, 1]`;
* `TauCeti.inverseRegularizedIncompleteBeta`, `TauCeti.regularizedIncompleteBeta_inverse`, and
  `TauCeti.inverseRegularizedIncompleteBeta_regularizedIncompleteBeta` — the totalized inverse and
  its two inverse identities on the valid domains;
* `TauCeti.continuousOn_inverseRegularizedIncompleteBeta` and
  `TauCeti.measurable_inverseRegularizedIncompleteBeta` — regularity of the inverse in its level;
* `TauCeti.integral_rpow_mul_one_add_sub_rpow_eq_mul_integral_Ioi` — the second-beta-integral upper
  tail beyond `v ≥ 0` as an integral over `(0, 1)`;
* `TauCeti.integral_Ioi_rpow_one_add_rpow_eq_interval_tail` and
  `TauCeti.integral_Ioi_rpow_one_add_rpow_tail_eq` — the second-beta-integral upper tail,
  rewritten through the incomplete beta function;
* `TauCeti.regularizedIncompleteBeta_symm` and
  `TauCeti.inverseRegularizedIncompleteBeta_symm` — the reflection formulas
  `I_x(a, b) = 1 - I_{1-x}(b, a)` and `I⁻¹_u(a, b) = 1 - I⁻¹_{1-u}(b, a)`;
* `TauCeti.regularizedIncompleteBeta_one_right`,
  `TauCeti.regularizedIncompleteBeta_one_left`,
  `TauCeti.inverseRegularizedIncompleteBeta_one_right`, and
  `TauCeti.inverseRegularizedIncompleteBeta_one_left` — the elementary values `x ^ a`,
  `1 - (1 - x) ^ b`, `u ^ a⁻¹`, and `1 - (1 - u) ^ b⁻¹` at a unit parameter;
* `TauCeti.regularizedIncompleteBeta_add_one_left` and
  `TauCeti.regularizedIncompleteBeta_add_one_right` — the unit-step recurrences
  `I_x(a + 1, b) = I_x(a, b) - x ^ a * (1 - x) ^ b / (a * Β(a, b))` and
  `I_x(a, b + 1) = I_x(a, b) + x ^ a * (1 - x) ^ b / (b * Β(a, b))`, for `0 ≤ x ≤ 1`;
* `TauCeti.regularizedIncompleteBeta_add_one_right_sub_add_one_left` — the step along the
  antidiagonal `a + b = const`, whose increment is a generalized binomial coefficient.

## References

* [NIST Digital Library of Mathematical Functions, §8.17](https://dlmf.nist.gov/8.17); the
  recurrence is [8.17.20](https://dlmf.nist.gov/8.17.E20).
-/

public section

namespace TauCeti

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {a b x : ℝ}

/-! ## The incomplete beta function -/

/-- The incomplete beta function `B_x(a, b) = ∫ t in 0..x, t ^ (a - 1) * (1 - t) ^ (b - 1)`
([DLMF 8.17.1](https://dlmf.nist.gov/8.17.E1)), with real powers. It is meant for `a, b > 0` and
`0 ≤ x ≤ 1`, and elsewhere takes the value of the interval integral. -/
noncomputable def incompleteBeta (a b x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1)

/-- The defining interval integral of `TauCeti.incompleteBeta`. -/
theorem incompleteBeta_def (a b x : ℝ) :
    incompleteBeta a b x = ∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1) := (rfl)

/-- The incomplete beta function vanishes at `x = 0`, for every choice of parameters: the
integral runs over a degenerate interval. -/
@[simp]
theorem incompleteBeta_zero (a b : ℝ) : incompleteBeta a b 0 = 0 := by
  rw [incompleteBeta_def, intervalIntegral.integral_same]

/-- At first parameter `0` the incomplete beta function vanishes, for all `b` and `x`: for `x ≠ 0`
the factor `t⁻¹` makes the integrand not integrable at `0`, so the totalized integral is `0`. -/
@[simp]
theorem incompleteBeta_zero_left (b x : ℝ) : incompleteBeta 0 b x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact incompleteBeta_zero 0 b
  rw [incompleteBeta_def]
  refine intervalIntegral.integral_undef (not_intervalIntegrable_of_sub_inv_isBigO_punctured
    ?_ hx.symm left_mem_uIcc)
  have h1 : (fun _ : ℝ => (1 : ℝ)) =O[𝓝 0] fun t : ℝ => (1 - t) ^ (b - 1) :=
    (ContinuousAt.isTheta (by fun_prop (disch := norm_num)) (by norm_num)).isBigO_symm
  simpa only [sub_zero, zero_sub, Real.rpow_neg_one, mul_one] using
    (isBigO_refl (fun t : ℝ => t⁻¹) (𝓝[≠] 0)).mul (h1.mono nhdsWithin_le_nhds)

/-- At second parameter `1` the integrand is a power, and `B_x(a, 1) = x ^ a / a` for `0 ≤ a`.
At `a = 0` both sides vanish: for `x ≠ 0` the reciprocal `t⁻¹` is not interval integrable on
`[0, x]`, so the totalized integral is `0`; for `x = 0` the interval is degenerate; and
`x ^ 0 / 0 = 0`. -/
@[simp]
theorem incompleteBeta_one_right (ha : 0 ≤ a) : incompleteBeta a 1 x = x ^ a / a := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [incompleteBeta_zero_left, div_zero]
  rw [incompleteBeta_def, sub_self]
  simp only [Real.rpow_zero, mul_one]
  rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow ha.ne', sub_zero]

/-- An elementary bound for the incomplete beta function: on `[0, x]` the factor
`(1 - t) ^ (b - 1)` is at most the larger of its two end values, and `∫ t in 0..x, t ^ (a - 1)` is
`x ^ a / a`. The parameter `b` may be any real number. -/
theorem abs_incompleteBeta_le (ha : 0 ≤ a) (b : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    |incompleteBeta a b x| ≤ max 1 ((1 - x) ^ (b - 1)) * (x ^ a / a) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  have h := TauCeti.intervalIntegral.norm_integral_le_of_norm_le_mul_sub_rpow_right
    (f := fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) (K := max 1 ((1 - x) ^ (b - 1)))
    (by linarith : -1 < a - 1) hx0 (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
  · simpa only [incompleteBeta_def, Real.norm_eq_abs, sub_zero, sub_add_cancel] using h
  · have hpow : (1 - t) ^ (b - 1) ≤ max 1 ((1 - x) ^ (b - 1)) := by
      simpa [max_comm] using Real.rpow_le_max_mul_rpow (a := 1 - x) (b := 1) (x := 1 - t) (y := 1)
        (sub_pos.2 hx1) zero_le_one (by linarith [ht.2]) (by linarith [ht.1]) (b - 1)
    rw [sub_zero, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [ht.2]) _), mul_comm]
    exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg ht.1.le _)

/-- At `x = 1` the incomplete beta function is Euler's beta function: `B_1(a, b) = Β(a, b)` for
`0 ≤ a` and `0 ≤ b`. When a parameter is `0` both sides vanish: the integrand is not integrable,
and `Β` takes the value `0` through `Γ(0) = 0`. -/
@[simp]
theorem incompleteBeta_one_eq_beta (ha : 0 ≤ a) (hb : 0 ≤ b) : incompleteBeta a b 1 = beta a b := by
  by_cases h : 0 < a ∧ 0 < b
  · rw [incompleteBeta_def]
    exact integral_rpow_mul_one_sub_rpow h.1 h.2
  have hbeta : beta a b = 0 := by
    have h0 : a = 0 ∨ b = 0 := by
      by_contra! hne
      exact h ⟨ha.lt_of_ne' hne.1, hb.lt_of_ne' hne.2⟩
    rcases h0 with rfl | rfl <;> simp [ProbabilityTheory.beta]
  rw [hbeta, incompleteBeta_def, intervalIntegral.integral_undef]
  rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one,
    integrableOn_rpow_mul_one_sub_rpow_iff]

/-- **The antidiagonal step of the incomplete beta function**, an integration by parts:
`a B_x(a, b) = x ^ a (1 - x) ^ (b - 1) + (b - 1) B_x(a + 1, b - 1)` for `0 < a` and `x < 1`. As the
interval of integration does not reach the singularity at `1`, the parameter `b` may be any real
number. -/
theorem mul_incompleteBeta_eq_add_mul_add_one_left_sub_one_right (ha : 0 < a) (b : ℝ)
    (hx : x < 1) :
    a * incompleteBeta a b x =
      x ^ a * (1 - x) ^ (b - 1) + (b - 1) * incompleteBeta (a + 1) (b - 1) x := by
  have hlt {t : ℝ} (ht : t ∈ uIcc 0 x) : t < 1 := ht.2.trans_lt (max_lt one_pos hx)
  have h₁ := (intervalIntegrable_rpow_mul_one_sub_rpow_of_lt_one ha b hx).const_mul a
  have h₂ := (intervalIntegrable_rpow_mul_one_sub_rpow_of_lt_one (add_pos ha one_pos) (b - 1)
    hx).const_mul (b - 1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (f := fun t : ℝ => t ^ a * (1 - t) ^ (b - 1))
    ((Real.continuous_rpow_const ha.le).continuousOn.mul
      (ContinuousOn.rpow_const (by fun_prop) fun t ht => .inl (sub_pos.2 (hlt ht)).ne'))
    (fun t ht => (hasDerivAt_rpow_mul_one_sub_rpow a (b - 1) (.inl ?_)
      (.inl (hlt (Ioo_subset_Icc_self ht)).ne)).hasDerivWithinAt)
    (by simpa only [add_sub_cancel_right] using h₁.sub h₂)
  · rw [intervalIntegral.integral_sub h₁ (by simpa only [add_sub_cancel_right] using h₂),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      Real.zero_rpow ha.ne', zero_mul, sub_zero] at hftc
    rw [incompleteBeta_def, incompleteBeta_def, add_sub_cancel_right]
    linear_combination hftc
  · rintro rfl
    exact left_notMem_uIoo ht

/-! ## The regularized incomplete beta function -/

/-- The regularized incomplete beta function `I_x(a, b)`, extended to all real arguments by
clamping `x` to `[0, 1]`. It is zero outside the positive parameter range, except that
`regularizedIncompleteBeta 0 b x = 1` for `0 < b` and `0 ≤ x`; that convention records the cdf of
the weak limit of `betaMeasure a b` as `a → 0⁺`. -/
noncomputable def regularizedIncompleteBeta (a b x : ℝ) : ℝ :=
  if a = 0 ∧ 0 < b ∧ 0 ≤ x then 1
  else if 0 < a ∧ 0 < b then incompleteBeta a b (min 1 (max x 0)) / beta a b
  else 0

/-- The clamped argument of `TauCeti.regularizedIncompleteBeta` lies in `[0, 1]`. -/
private lemma clamp_mem_Icc (x : ℝ) : min 1 (max x 0) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_right x 0), min_le_left _ _⟩

/-- On the positive parameter range the regularized incomplete beta function is the incomplete
beta function at the clamped argument, divided by Euler's beta function:
`I_x(a, b) = B_x(a, b) / Β(a, b)` ([DLMF 8.17.2](https://dlmf.nist.gov/8.17.E2)). -/
theorem regularizedIncompleteBeta_eq_incompleteBeta_div (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    regularizedIncompleteBeta a b x = incompleteBeta a b (min 1 (max x 0)) / beta a b := by
  rw [regularizedIncompleteBeta]
  split_ifs <;> simp_all

/-- On the positive parameter range the regularized incomplete beta function is the normalized
integral of the beta integrand up to the clamped argument. -/
theorem regularizedIncompleteBeta_def_of_pos (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    regularizedIncompleteBeta a b x =
      (∫ t in (0 : ℝ)..min 1 (max x 0), t ^ (a - 1) * (1 - t) ^ (b - 1)) / beta a b := by
  rw [regularizedIncompleteBeta_eq_incompleteBeta_div ha hb x, incompleteBeta_def]

/-- On the support `[0, 1]` the clamp is invisible: the regularized incomplete beta function is
the normalized integral of the beta integrand up to `x` itself. This is the form in which the
cumulative distribution functions built from `TauCeti.regularizedIncompleteBeta` are used. -/
theorem regularizedIncompleteBeta_def_of_mem_Icc (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    regularizedIncompleteBeta a b x =
      (∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1)) / beta a b := by
  rw [regularizedIncompleteBeta_def_of_pos ha hb, max_eq_left hx.1, min_eq_right hx.2]

/-- On the support `[0, 1]` the clamp is invisible: for `a, b > 0` the regularized incomplete beta
function is the incomplete beta function divided by Euler's beta function,
`I_x(a, b) = B_x(a, b) / Β(a, b)` ([DLMF 8.17.2](https://dlmf.nist.gov/8.17.E2)). -/
theorem regularizedIncompleteBeta_eq_incompleteBeta_div_of_mem_Icc (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    regularizedIncompleteBeta a b x = incompleteBeta a b x / beta a b := by
  rw [regularizedIncompleteBeta_eq_incompleteBeta_div ha hb, max_eq_left hx.1, min_eq_right hx.2]

/-- The boundary convention at `a = 0`: the regularized incomplete beta function is the cdf of
`Measure.dirac 0`, the weak limit of `betaMeasure a b` as `a → 0⁺`. -/
@[simp]
theorem regularizedIncompleteBeta_zero_left (hb : 0 < b) (hx : 0 ≤ x) :
    regularizedIncompleteBeta 0 b x = 1 := by
  simp [regularizedIncompleteBeta, hx, hb]

/-- The regularized incomplete beta function vanishes when its first parameter is negative: no
beta law is attached to such parameters, and the definition takes its default value there. -/
@[simp]
theorem regularizedIncompleteBeta_eq_zero_of_neg_left (ha : a < 0) (b x : ℝ) :
    regularizedIncompleteBeta a b x = 0 := by
  rw [regularizedIncompleteBeta]
  split_ifs <;> simp_all [not_lt.2 ha.le]

/-- The regularized incomplete beta function vanishes when its second parameter is nonpositive.
Unlike the first parameter, the second admits no exceptional value at `0`: the weak limit of
`betaMeasure a b` as `b → 0⁺` is `Measure.dirac 1`, whose cdf is not the constant `1`. -/
@[simp]
theorem regularizedIncompleteBeta_eq_zero_of_nonpos_right (hb : b ≤ 0) (a x : ℝ) :
    regularizedIncompleteBeta a b x = 0 := by
  rw [regularizedIncompleteBeta]
  split_ifs <;> simp_all [not_lt.2 hb]

/-- The regularized incomplete beta function vanishes strictly below the support of the beta law,
for every choice of parameters: the exceptional value `1` at `a = 0` is taken from `0` onwards. -/
@[simp]
theorem regularizedIncompleteBeta_eq_zero_of_neg (a b : ℝ) (hx : x < 0) :
    regularizedIncompleteBeta a b x = 0 := by
  rw [regularizedIncompleteBeta]
  split_ifs with h₁ h₂
  · exact absurd h₁.2.2 (not_le.2 hx)
  · rw [max_eq_right hx.le, min_eq_right (zero_le_one : (0 : ℝ) ≤ 1), incompleteBeta_zero,
      zero_div]
  · rfl

/-- The regularized incomplete beta function vanishes below the support of the beta law. The
hypothesis `a ≠ 0` is needed only at `x = 0`, where the boundary convention gives the value `1`;
`TauCeti.regularizedIncompleteBeta_eq_zero_of_neg` is the unconditional statement strictly below
`0`. -/
@[simp]
theorem regularizedIncompleteBeta_eq_zero_of_nonpos (ha : a ≠ 0) (b : ℝ) (hx : x ≤ 0) :
    regularizedIncompleteBeta a b x = 0 := by
  rw [regularizedIncompleteBeta]
  split_ifs with h₁ h₂
  · exact absurd h₁.1 ha
  · rw [max_eq_right hx, min_eq_right (zero_le_one : (0 : ℝ) ≤ 1), incompleteBeta_zero,
      zero_div]
  · rfl

/-- The regularized incomplete beta function is `1` above the support of the beta law, including
at the boundary parameter `a = 0`. -/
@[simp]
theorem regularizedIncompleteBeta_eq_one_of_one_le (ha : 0 ≤ a) (hb : 0 < b) (hx : 1 ≤ x) :
    regularizedIncompleteBeta a b x = 1 := by
  rcases ha.eq_or_lt with rfl | ha
  · exact regularizedIncompleteBeta_zero_left hb (by linarith)
  · rw [regularizedIncompleteBeta_def_of_pos ha hb, max_eq_left (by linarith : (0 : ℝ) ≤ x),
      min_eq_left hx, integral_rpow_mul_one_sub_rpow ha hb, div_self (beta_pos ha hb).ne']

/-- The beta integrand is nonnegative on `[0, 1]`. -/
private lemma beta_integrand_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ t ^ (a - 1) * (1 - t) ^ (b - 1) :=
  mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg (by linarith [ht.2]) _)

/-- The regularized incomplete beta function is monotone, for every choice of parameters: it is a
normalized integral of a nonnegative density when `0 < a` and `0 < b`, the unit step at `0` when
`a = 0 < b`, and the zero function for all remaining parameters. -/
theorem regularizedIncompleteBeta_monotone (a b : ℝ) :
    Monotone (regularizedIncompleteBeta a b) := by
  rcases le_or_gt b 0 with hb | hb
  · exact fun x y _ => (regularizedIncompleteBeta_eq_zero_of_nonpos_right hb a x).le.trans
      (regularizedIncompleteBeta_eq_zero_of_nonpos_right hb a y).ge
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · exact fun x y _ => (regularizedIncompleteBeta_eq_zero_of_neg_left ha b x).le.trans
      (regularizedIncompleteBeta_eq_zero_of_neg_left ha b y).ge
  -- the boundary parameter `a = 0`, where the function is the unit step at `0`
  · intro x y hxy
    rcases le_or_gt 0 x with hx | hx
    · exact ((regularizedIncompleteBeta_zero_left hb hx).trans
        (regularizedIncompleteBeta_zero_left hb (hx.trans hxy)).symm).le
    · refine (regularizedIncompleteBeta_eq_zero_of_neg 0 b hx).le.trans ?_
      rcases le_or_gt 0 y with hy | hy
      · exact zero_le_one.trans (regularizedIncompleteBeta_zero_left hb hy).ge
      · exact (regularizedIncompleteBeta_eq_zero_of_neg 0 b hy).ge
  -- the positive parameter range, where the integrand is nonnegative
  · intro x y hxy
    have hx := clamp_mem_Icc x
    have hy := clamp_mem_Icc y
    have hle : min 1 (max x 0) ≤ min 1 (max y 0) := min_le_min le_rfl (max_le_max hxy le_rfl)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (f := fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) (μ := volume)
      (intervalIntegrable_rpow_mul_one_sub_rpow ha hb (u := 0) (v := min 1 (max x 0)))
      (intervalIntegrable_rpow_mul_one_sub_rpow ha hb (u := min 1 (max x 0))
        (v := min 1 (max y 0)))
    have hnonneg : 0 ≤ ∫ t in (min 1 (max x 0))..(min 1 (max y 0)),
        t ^ (a - 1) * (1 - t) ^ (b - 1) :=
      intervalIntegral.integral_nonneg hle fun t ht =>
        beta_integrand_nonneg ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
    rw [regularizedIncompleteBeta_def_of_pos ha hb, regularizedIncompleteBeta_def_of_pos ha hb]
    gcongr
    · exact (beta_pos ha hb).le
    · linarith

/-- The regularized incomplete beta function is nonnegative. -/
theorem regularizedIncompleteBeta_nonneg (a b x : ℝ) :
    0 ≤ regularizedIncompleteBeta a b x :=
  (regularizedIncompleteBeta_eq_zero_of_neg a b
      ((min_le_right x (-1)).trans_lt (by norm_num))).symm.trans_le
    (regularizedIncompleteBeta_monotone a b (min_le_left x (-1)))

/-- The regularized incomplete beta function is at most `1`. -/
theorem regularizedIncompleteBeta_le_one (a b x : ℝ) :
    regularizedIncompleteBeta a b x ≤ 1 := by
  rcases le_or_gt b 0 with hb | hb
  · exact (regularizedIncompleteBeta_eq_zero_of_nonpos_right hb a x).trans_le zero_le_one
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · exact (regularizedIncompleteBeta_eq_zero_of_neg_left ha b x).trans_le zero_le_one
  · rcases le_or_gt 0 x with hx | hx
    · exact (regularizedIncompleteBeta_zero_left hb hx).le
    · exact (regularizedIncompleteBeta_eq_zero_of_neg 0 b hx).trans_le zero_le_one
  · exact (regularizedIncompleteBeta_monotone a b (le_max_left x 1)).trans_eq
      (regularizedIncompleteBeta_eq_one_of_one_le ha.le hb (le_max_right x 1))

/-- The regularized incomplete beta function is continuous on all of `ℝ`, including at the two
endpoints of the support, where the integrand may blow up. The hypothesis `a ≠ 0` excludes the
boundary convention `regularizedIncompleteBeta_zero_left`, under which the function jumps from `0`
to `1` at `x = 0` when `0 < b`; for `a < 0` or `b ≤ 0` the function is identically `0`. -/
theorem continuous_regularizedIncompleteBeta (ha : a ≠ 0) (b : ℝ) :
    Continuous (regularizedIncompleteBeta a b) := by
  rcases ha.lt_or_gt with ha | ha
  · exact continuous_const.congr fun x =>
      (regularizedIncompleteBeta_eq_zero_of_neg_left ha b x).symm
  rcases le_or_gt b 0 with hb | hb
  · exact continuous_const.congr fun x =>
      (regularizedIncompleteBeta_eq_zero_of_nonpos_right hb a x).symm
  have hII := intervalIntegrable_rpow_mul_one_sub_rpow ha hb
    (u := 0) (v := 1)
  have hc : Continuous fun x : ℝ =>
      ∫ t in (0 : ℝ)..min 1 (max x 0), t ^ (a - 1) * (1 - t) ^ (b - 1) :=
    (intervalIntegral.continuousOn_primitive_interval' hII left_mem_uIcc).comp_continuous
      (by fun_prop) fun x => by
        rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact clamp_mem_Icc x
  have hfun : regularizedIncompleteBeta a b =
      fun x : ℝ => (∫ t in (0 : ℝ)..min 1 (max x 0), t ^ (a - 1) * (1 - t) ^ (b - 1)) / beta a b :=
    funext (regularizedIncompleteBeta_def_of_pos ha hb)
  rw [hfun]
  exact hc.div_const (beta a b)

/-- The derivative of the regularized incomplete beta function on the open unit interval is the
normalized beta density. No differentiability is claimed at the endpoints: for `a < 1` or `b < 1`
the density is unbounded there. -/
theorem hasDerivAt_regularizedIncompleteBeta (ha : 0 < a) (hb : 0 < b)
    (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (regularizedIncompleteBeta a b)
      (x ^ (a - 1) * (1 - x) ^ (b - 1) / beta a b) x := by
  have hII := intervalIntegrable_rpow_mul_one_sub_rpow ha hb
    (u := 0) (v := x)
  have hmble : Measurable fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1) := by fun_prop
  have hcont : ContinuousAt (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) x := by
    refine ContinuousAt.mul (Real.continuousAt_rpow_const x (a - 1) (Or.inl hx0.ne')) ?_
    exact ContinuousAt.rpow_const (by fun_prop) (Or.inl (sub_ne_zero_of_ne hx1.ne'))
  have hderiv := (intervalIntegral.integral_hasDerivAt_right hII
    hmble.stronglyMeasurable.stronglyMeasurableAtFilter hcont).div_const (beta a b)
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx0 hx1] with y hy
  exact regularizedIncompleteBeta_def_of_mem_Icc ha hb ⟨hy.1.le, hy.2.le⟩

/-- For positive shape parameters, the regularized incomplete beta function is strictly
increasing on its support interval. -/
theorem strictMonoOn_regularizedIncompleteBeta (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (regularizedIncompleteBeta a b) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (continuous_regularizedIncompleteBeta ha.ne' b).continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_regularizedIncompleteBeta ha hb hx.1 hx.2).deriv]
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _))
    (beta_pos ha hb)

/-- At positive shape parameters, the regularized incomplete beta function is positive exactly
to the right of the lower support endpoint. -/
theorem regularizedIncompleteBeta_pos_iff (ha : 0 < a) (hb : 0 < b) :
    0 < regularizedIncompleteBeta a b x ↔ 0 < x := by
  constructor
  · intro h
    contrapose! h
    exact regularizedIncompleteBeta_eq_zero_of_nonpos ha.ne' b h |>.le
  · intro hx
    by_cases hx1 : x ≤ 1
    · have hmono := strictMonoOn_regularizedIncompleteBeta ha hb
          (mem_Icc.mpr ⟨le_rfl, zero_le_one⟩) (mem_Icc.mpr ⟨hx.le, hx1⟩) hx
      simpa [regularizedIncompleteBeta_eq_zero_of_nonpos ha.ne' b le_rfl] using hmono
    · rw [regularizedIncompleteBeta_eq_one_of_one_le ha.le hb (le_of_not_ge hx1)]
      exact zero_lt_one

/-! ## Tails -/

/-- The upper tail of Euler's second beta integral, rewritten through the chart
`u ↦ u / (1 - u)`, for every `u0 < 1`. -/
theorem integral_Ioi_rpow_one_add_rpow_eq_interval_tail {a b u0 : ℝ} (hu01 : u0 < 1) :
    ∫ w in Ioi (u0 / (1 - u0)), w ^ (a - 1) * (1 + w) ^ (-(a + b)) =
      ∫ u in Ioo u0 1, u ^ (a - 1) * (1 - u) ^ (b - 1) := by
  rw [integral_Ioi_eq_integral_div_one_sub _ hu01]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  exact inv_sq_smul_rpow_mul_one_add_rpow a b hu.2

/-- The upper tail of Euler's second beta integral beyond `v ≥ 0`, as an integral over `(0, 1)`,
through the substitution `w = (1 + v) / (1 + y)`. -/
theorem integral_rpow_mul_one_add_sub_rpow_eq_mul_integral_Ioi (a b : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    ∫ w in (0 : ℝ)..1, w ^ (b - 1) * (1 + v - w) ^ (a - 1) =
      (1 + v) ^ (a + b - 1) * ∫ y in Ioi v, y ^ (a - 1) * (1 + y) ^ (-(a + b)) := by
  have hc : 0 < 1 + v := by linarith
  have hu0 : 0 ≤ v / (1 + v) := by positivity
  have hu1 : v / (1 + v) < 1 := (div_lt_one hc).2 (by linarith)
  have hv' : v / (1 + v) / (1 - v / (1 + v)) = v := by field_simp; ring
  -- Both sides are integrals over `(v / (1 + v), 1)`, in the variable `u = y / (1 + y)`.
  have htail := integral_Ioi_rpow_one_add_rpow_eq_interval_tail (a := a) (b := b) hu1
  rw [hv'] at htail
  have hsub := intervalIntegral.integral_comp_sub_mul (a := v / (1 + v)) (b := 1)
    (fun w : ℝ => w ^ (b - 1) * (1 + v - w) ^ (a - 1)) hc.ne' (1 + v)
  rw [mul_one, sub_self, mul_div_cancel₀ _ hc.ne', add_sub_cancel_right, smul_eq_mul,
    eq_inv_mul_iff_mul_eq₀ hc.ne', intervalIntegral.integral_of_le hu1.le,
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul] at hsub
  rw [← hsub, htail, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  have hu' : 0 ≤ u := hu0.trans hu.1.le
  have hexp : (1 + v) ^ (a + b - 1) = (1 + v) * ((1 + v) ^ (b - 1) * (1 + v) ^ (a - 1)) := by
    rw [show a + b - 1 = 1 + ((b - 1) + (a - 1)) by ring, Real.rpow_add hc, Real.rpow_add hc,
      Real.rpow_one]
  rw [sub_sub_cancel, ← mul_one_sub, Real.mul_rpow hc.le (sub_nonneg.2 hu.2.le),
    Real.mul_rpow hc.le hu', hexp]
  ring

/-- The upper tail of the first beta-integral kernel is the total beta mass minus the normalized
lower incomplete beta mass. -/
theorem integral_Ioo_rpow_one_sub_rpow_tail_eq {a b u0 : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu00 : 0 ≤ u0) :
    ∫ u in Ioo u0 1, u ^ (a - 1) * (1 - u) ^ (b - 1) =
      beta a b * (1 - regularizedIncompleteBeta a b u0) := by
  rcases lt_or_ge u0 1 with hu01 | hu01
  swap
  · simp [Set.Ioo_eq_empty (not_lt.2 hu01),
      regularizedIncompleteBeta_eq_one_of_one_le ha.le hb hu01]
  let k : ℝ → ℝ := fun u => u ^ (a - 1) * (1 - u) ^ (b - 1)
  have hmemu0 : u0 ∈ Icc (0 : ℝ) 1 := ⟨hu00, by linarith⟩
  have hIIu : IntervalIntegrable k volume 0 u0 :=
    intervalIntegrable_rpow_mul_one_sub_rpow ha hb
  have hII1 : IntervalIntegrable k volume u0 1 :=
    intervalIntegrable_rpow_mul_one_sub_rpow ha hb
  have h41 : Ioo u0 1 =ᵐ[volume] Ioc u0 1 :=
    Ioo_ae_eq_Ioc' Real.volume_singleton
  have h4 : ∫ u in Ioo u0 1, k u = ∫ u in u0..(1 : ℝ), k u := by
    rw [setIntegral_congr_set h41, intervalIntegral.integral_of_le (by linarith : u0 ≤ 1)]
  have h5 := intervalIntegral.integral_add_adjacent_intervals hIIu hII1
  have h6 : ∫ t in (0 : ℝ)..(1 : ℝ), k t = beta a b :=
    integral_rpow_mul_one_sub_rpow ha hb
  have h3 : ∫ u in Ioo u0 1, k u = beta a b - ∫ u in (0 : ℝ)..u0, k u := by
    rw [h4]
    linarith [h5, h6]
  have h71 : regularizedIncompleteBeta a b u0 =
      (∫ t in (0 : ℝ)..u0, k t) / beta a b :=
    regularizedIncompleteBeta_def_of_mem_Icc ha hb hmemu0
  have hbetane : beta a b ≠ 0 := (beta_pos ha hb).ne'
  have h7 : ∫ t in (0 : ℝ)..u0, k t = beta a b * regularizedIncompleteBeta a b u0 := by
    have : regularizedIncompleteBeta a b u0 =
        (∫ t in (0 : ℝ)..u0, k t) / beta a b := h71
    rw [this]
    field_simp [hbetane]
  have htailval : beta a b - beta a b * regularizedIncompleteBeta a b u0 =
      beta a b * (1 - regularizedIncompleteBeta a b u0) := by ring
  rw [h3, h7, htailval]

/-- The upper tail of Euler's second beta integral, expressed by the regularized incomplete beta
function. -/
theorem integral_Ioi_rpow_one_add_rpow_tail_eq {a b u0 : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu00 : 0 ≤ u0) (hu01 : u0 < 1) :
    ∫ w in Ioi (u0 / (1 - u0)), w ^ (a - 1) * (1 + w) ^ (-(a + b)) =
      beta a b * (1 - regularizedIncompleteBeta a b u0) := by
  rw [integral_Ioi_rpow_one_add_rpow_eq_interval_tail hu01,
    integral_Ioo_rpow_one_sub_rpow_tail_eq ha hb hu00]

/-- The reflection formula `I_x(a, b) = 1 - I_{1-x}(b, a)`, valid at every real argument: the
clamping convention makes both sides constant outside `[0, 1]`, so no restriction on `x` is
needed. Positivity of both parameters is needed, however: at `a = 0 < b` and `x < 0` the left
side is `0` while the right side is `1`, because `regularizedIncompleteBeta b 0` vanishes
identically. -/
theorem regularizedIncompleteBeta_symm (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    regularizedIncompleteBeta a b x = 1 - regularizedIncompleteBeta b a (1 - x) := by
  rcases lt_or_ge x 0 with hx0 | hx0
  · rw [regularizedIncompleteBeta_eq_zero_of_neg a b hx0,
      regularizedIncompleteBeta_eq_one_of_one_le hb.le ha (by linarith), sub_self]
  rcases lt_or_ge 1 x with hx1 | hx1
  · rw [regularizedIncompleteBeta_eq_one_of_one_le ha.le hb hx1.le,
      regularizedIncompleteBeta_eq_zero_of_neg b a (by linarith), sub_zero]
  have hmem : x ∈ Icc (0 : ℝ) 1 := ⟨hx0, hx1⟩
  have hmem' : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hflip : (fun t : ℝ => t ^ (b - 1) * (1 - t) ^ (a - 1)) =
      fun t : ℝ => (fun s : ℝ => s ^ (a - 1) * (1 - s) ^ (b - 1)) (1 - t) := by
    funext t
    simp only [sub_sub_cancel]
    rw [mul_comm]
  have hsub : ∫ t in (0 : ℝ)..(1 - x), t ^ (b - 1) * (1 - t) ^ (a - 1) =
      ∫ t in x..1, t ^ (a - 1) * (1 - t) ^ (b - 1) := by
    rw [hflip, intervalIntegral.integral_comp_sub_left
      (fun s : ℝ => s ^ (a - 1) * (1 - s) ^ (b - 1)) 1]
    norm_num
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (f := fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) (μ := volume)
    (intervalIntegrable_rpow_mul_one_sub_rpow ha hb (u := 0) (v := x))
    (intervalIntegrable_rpow_mul_one_sub_rpow ha hb (u := x) (v := 1))
  rw [integral_rpow_mul_one_sub_rpow ha hb] at hadd
  rw [regularizedIncompleteBeta_def_of_mem_Icc ha hb hmem,
    regularizedIncompleteBeta_def_of_mem_Icc hb ha hmem', hsub, beta_comm b a,
    eq_sub_iff_add_eq, ← add_div, hadd, div_self (beta_pos ha hb).ne']

/-- At positive shape parameters, the regularized incomplete beta function is strictly below one
exactly to the left of the upper support endpoint. -/
theorem regularizedIncompleteBeta_lt_one_iff (ha : 0 < a) (hb : 0 < b) :
    regularizedIncompleteBeta a b x < 1 ↔ x < 1 := by
  rw [regularizedIncompleteBeta_symm ha hb]
  simpa [sub_pos] using regularizedIncompleteBeta_pos_iff hb ha (x := 1 - x)

/-! ## Inverse -/

/-- For positive shape parameters, every value strictly between zero and one is attained at a
unique point of the open unit interval. -/
theorem exists_unique_regularizedIncompleteBeta_eq (ha : 0 < a) (hb : 0 < b)
    (hu0 : 0 < u) (hu1 : u < 1) :
    ∃! x : ℝ, x ∈ Ioo 0 1 ∧ regularizedIncompleteBeta a b x = u := by
  have hu : u ∈ Ioo (regularizedIncompleteBeta a b 0)
      (regularizedIncompleteBeta a b 1) := by
    rw [regularizedIncompleteBeta_eq_zero_of_nonpos ha.ne' b le_rfl,
      regularizedIncompleteBeta_eq_one_of_one_le ha.le hb le_rfl]
    exact ⟨hu0, hu1⟩
  rcases intermediate_value_Ioo (zero_le_one : (0 : ℝ) ≤ 1)
      (continuous_regularizedIncompleteBeta ha.ne' b).continuousOn hu with ⟨x, hx, hxu⟩
  refine ⟨x, ⟨hx, hxu⟩, fun y hy => ?_⟩
  exact ((strictMonoOn_regularizedIncompleteBeta ha hb).injOn
    ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.1.le, hy.1.2.le⟩ (hxu.trans hy.2.symm)).symm

/-- The inverse of the regularized incomplete beta function. It is the unique root in `(0, 1)`
when both shape parameters and the level are in their valid domains, and is zero otherwise. -/
noncomputable def inverseRegularizedIncompleteBeta (a b u : ℝ) : ℝ :=
  if h : 0 < a ∧ 0 < b ∧ 0 < u ∧ u < 1 then
    Classical.choose (exists_unique_regularizedIncompleteBeta_eq h.1 h.2.1 h.2.2.1 h.2.2.2)
  else 0

/-- Outside its parameter domain, the inverse regularized incomplete beta function is zero. -/
@[simp]
theorem inverseRegularizedIncompleteBeta_eq_zero
    (h : ¬(0 < a ∧ 0 < b ∧ 0 < u ∧ u < 1)) :
    inverseRegularizedIncompleteBeta a b u = 0 := by
  simp [inverseRegularizedIncompleteBeta, h]

/-- Outside the positive shape parameters, the inverse regularized incomplete beta function is
identically zero. -/
@[simp]
theorem inverseRegularizedIncompleteBeta_eq_zero_of_not_pos (h : ¬(0 < a ∧ 0 < b)) :
    inverseRegularizedIncompleteBeta a b = 0 :=
  funext fun _ => inverseRegularizedIncompleteBeta_eq_zero fun h' => h ⟨h'.1, h'.2.1⟩

/-- At valid parameters, the inverse regularized incomplete beta function lies in `(0, 1)`. -/
theorem inverseRegularizedIncompleteBeta_mem_Ioo (ha : 0 < a) (hb : 0 < b)
    (hu0 : 0 < u) (hu1 : u < 1) : inverseRegularizedIncompleteBeta a b u ∈ Ioo 0 1 := by
  have hvalid : 0 < a ∧ 0 < b ∧ 0 < u ∧ u < 1 := ⟨ha, hb, hu0, hu1⟩
  rw [inverseRegularizedIncompleteBeta, dite_eq_left hvalid]
  exact (Classical.choose_spec
    (exists_unique_regularizedIncompleteBeta_eq ha hb hu0 hu1)).1.1

/-- The regularized incomplete beta function is a left inverse of its inverse on `(0, 1)`. -/
@[simp]
theorem regularizedIncompleteBeta_inverse (ha : 0 < a) (hb : 0 < b)
    (hu0 : 0 < u) (hu1 : u < 1) :
    regularizedIncompleteBeta a b (inverseRegularizedIncompleteBeta a b u) = u := by
  have hvalid : 0 < a ∧ 0 < b ∧ 0 < u ∧ u < 1 := ⟨ha, hb, hu0, hu1⟩
  rw [inverseRegularizedIncompleteBeta, dite_eq_left hvalid]
  exact (Classical.choose_spec
    (exists_unique_regularizedIncompleteBeta_eq ha hb hu0 hu1)).1.2

/-- Comparison with the inverse is equivalent to comparison after applying the regularized
incomplete beta function. -/
theorem inverseRegularizedIncompleteBeta_le_iff (ha : 0 < a) (hb : 0 < b)
    (hu0 : 0 < u) (hu1 : u < 1) :
    inverseRegularizedIncompleteBeta a b u ≤ x ↔ u ≤ regularizedIncompleteBeta a b x := by
  have hi := inverseRegularizedIncompleteBeta_mem_Ioo ha hb hu0 hu1
  constructor
  · intro h
    rw [← regularizedIncompleteBeta_inverse ha hb hu0 hu1]
    exact regularizedIncompleteBeta_monotone a b h
  · intro h
    by_contra hn
    have hlt : x < inverseRegularizedIncompleteBeta a b u := lt_of_not_ge hn
    have hx0 : 0 < x := (regularizedIncompleteBeta_pos_iff ha hb).1 (hu0.trans_le h)
    have hx1 : x < 1 := hlt.trans hi.2
    have := strictMonoOn_regularizedIncompleteBeta ha hb ⟨hx0.le, hx1.le⟩
      ⟨hi.1.le, hi.2.le⟩ hlt
    rw [regularizedIncompleteBeta_inverse ha hb hu0 hu1] at this
    exact (not_lt_of_ge h) this

/-- The inverse regularized incomplete beta function is a left inverse of the regularized
incomplete beta function on `(0, 1)`. -/
@[simp]
theorem inverseRegularizedIncompleteBeta_regularizedIncompleteBeta (ha : 0 < a) (hb : 0 < b)
    (hx0 : 0 < x) (hx1 : x < 1) :
    inverseRegularizedIncompleteBeta a b (regularizedIncompleteBeta a b x) = x := by
  have hu0 := (regularizedIncompleteBeta_pos_iff ha hb).2 hx0
  have hu1 := (regularizedIncompleteBeta_lt_one_iff ha hb).2 hx1
  exact (exists_unique_regularizedIncompleteBeta_eq ha hb hu0 hu1).unique
    ⟨inverseRegularizedIncompleteBeta_mem_Ioo ha hb hu0 hu1,
      regularizedIncompleteBeta_inverse ha hb hu0 hu1⟩
    ⟨⟨hx0, hx1⟩, rfl⟩

/-- At positive shape parameters, the inverse regularized incomplete beta function is strictly
increasing in its level on `(0, 1)`. -/
theorem strictMonoOn_inverseRegularizedIncompleteBeta (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (inverseRegularizedIncompleteBeta a b) (Ioo 0 1) := by
  intro u hu v hv huv
  have hiu := inverseRegularizedIncompleteBeta_mem_Ioo ha hb hu.1 hu.2
  have hiv := inverseRegularizedIncompleteBeta_mem_Ioo ha hb hv.1 hv.2
  apply lt_of_not_ge
  intro h
  have hle := (strictMonoOn_regularizedIncompleteBeta ha hb).monotoneOn
    ⟨hiv.1.le, hiv.2.le⟩ ⟨hiu.1.le, hiu.2.le⟩ h
  rw [regularizedIncompleteBeta_inverse ha hb hv.1 hv.2,
    regularizedIncompleteBeta_inverse ha hb hu.1 hu.2] at hle
  exact (not_le_of_gt huv) hle

/-- At positive shape parameters, the inverse regularized incomplete beta function maps the open
unit interval onto itself. -/
theorem image_inverseRegularizedIncompleteBeta_Ioo (ha : 0 < a) (hb : 0 < b) :
    inverseRegularizedIncompleteBeta a b '' Ioo 0 1 = Ioo 0 1 := by
  apply Subset.antisymm
  · rintro x ⟨u, hu, rfl⟩
    exact inverseRegularizedIncompleteBeta_mem_Ioo ha hb hu.1 hu.2
  · intro x hx
    have hu0 := (regularizedIncompleteBeta_pos_iff ha hb).2 hx.1
    have hu1 := (regularizedIncompleteBeta_lt_one_iff ha hb).2 hx.2
    exact ⟨regularizedIncompleteBeta a b x, ⟨hu0, hu1⟩,
      inverseRegularizedIncompleteBeta_regularizedIncompleteBeta ha hb hx.1 hx.2⟩

/-- The inverse regularized incomplete beta function is continuous at every level in `(0, 1)`
(outside the positive shape parameters it is identically `0`). -/
theorem continuousAt_inverseRegularizedIncompleteBeta (a b : ℝ)
    (hu : u ∈ Ioo (0 : ℝ) 1) : ContinuousAt (inverseRegularizedIncompleteBeta a b) u := by
  by_cases hab : 0 < a ∧ 0 < b
  swap
  · rw [inverseRegularizedIncompleteBeta_eq_zero_of_not_pos hab]
    exact continuousAt_const
  obtain ⟨ha, hb⟩ := hab
  refine (strictMonoOn_inverseRegularizedIncompleteBeta ha hb).continuousAt_of_image_mem_nhds
    (Ioo_mem_nhds hu.1 hu.2) ?_
  rw [image_inverseRegularizedIncompleteBeta_Ioo ha hb]
  exact Ioo_mem_nhds
    (inverseRegularizedIncompleteBeta_mem_Ioo ha hb hu.1 hu.2).1
    (inverseRegularizedIncompleteBeta_mem_Ioo ha hb hu.1 hu.2).2

/-- The inverse regularized incomplete beta function is continuous on the open unit interval
(outside the positive shape parameters it is identically `0`). -/
theorem continuousOn_inverseRegularizedIncompleteBeta (a b : ℝ) :
    ContinuousOn (inverseRegularizedIncompleteBeta a b) (Ioo 0 1) :=
  fun _ hu => (continuousAt_inverseRegularizedIncompleteBeta a b hu).continuousWithinAt

/-- For fixed shape parameters, the totalized inverse regularized incomplete beta function is
measurable. -/
@[fun_prop]
theorem measurable_inverseRegularizedIncompleteBeta (a b : ℝ) :
    Measurable (inverseRegularizedIncompleteBeta a b) := by
  have hp := (continuousOn_inverseRegularizedIncompleteBeta a b).measurable_piecewise
    (g := fun _ : ℝ => 0) continuousOn_const measurableSet_Ioo
  convert hp using 1
  funext u
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · simp [hu]
  · simp only [Set.piecewise, hu, ↓reduceIte]
    exact inverseRegularizedIncompleteBeta_eq_zero (fun h => hu ⟨h.2.2.1, h.2.2.2⟩)

/-- The inverse regularized incomplete beta function tends to the lower support endpoint as its
level tends to zero from the right (outside the positive shape parameters it is identically
`0`). -/
theorem tendsto_inverseRegularizedIncompleteBeta_zero (a b : ℝ) :
    Tendsto (inverseRegularizedIncompleteBeta a b) (𝓝[>] 0) (𝓝 0) := by
  by_cases hab : 0 < a ∧ 0 < b
  swap
  · rw [inverseRegularizedIncompleteBeta_eq_zero_of_not_pos hab]
    exact tendsto_const_nhds
  obtain ⟨ha, hb⟩ := hab
  rw [Metric.tendsto_nhds]
  intro ε hε
  let x : ℝ := min (ε / 2) (1 / 2)
  have hx0 : 0 < x := by simp [x, hε]
  have hxε : x < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let δ := regularizedIncompleteBeta a b x
  have hδ0 : 0 < δ := (regularizedIncompleteBeta_pos_iff ha hb).2 hx0
  filter_upwards [Ioo_mem_nhdsGT hδ0] with u hu
  have hu1 : u < 1 := hu.2.trans_le
    ((regularizedIncompleteBeta_le_one (a := a) (b := b) (x := x)))
  have hi := inverseRegularizedIncompleteBeta_mem_Ioo ha hb hu.1 hu1
  have hix : inverseRegularizedIncompleteBeta a b u ≤ x :=
    (inverseRegularizedIncompleteBeta_le_iff ha hb hu.1 hu1).2 hu.2.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hi.1.le]
  exact hix.trans_lt hxε

/-- At positive shape parameters, the inverse regularized incomplete beta function tends to the
upper support endpoint as its level tends to one from the left. -/
theorem tendsto_inverseRegularizedIncompleteBeta_one (ha : 0 < a) (hb : 0 < b) :
    Tendsto (inverseRegularizedIncompleteBeta a b) (𝓝[<] 1) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let x : ℝ := max (1 - ε / 2) (1 / 2)
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hx1 : x < 1 := by
    dsimp [x]
    exact max_lt (by linarith) (by norm_num)
  have hεx : 1 - x < ε := by
    have := le_max_left (1 - ε / 2) (1 / 2)
    dsimp [x]
    linarith
  let δ := regularizedIncompleteBeta a b x
  have hδ0 : 0 < δ := (regularizedIncompleteBeta_pos_iff ha hb).2 hx0
  have hδ1 : δ < 1 := (regularizedIncompleteBeta_lt_one_iff ha hb).2 hx1
  filter_upwards [Ioo_mem_nhdsLT hδ1] with u hu
  have hu0 : 0 < u := (regularizedIncompleteBeta_nonneg (a := a) (b := b) (x := x)).trans_lt hu.1
  have hi := inverseRegularizedIncompleteBeta_mem_Ioo ha hb hu0 hu.2
  have hxi : x < inverseRegularizedIncompleteBeta a b u := by
    rw [← inverseRegularizedIncompleteBeta_regularizedIncompleteBeta ha hb hx0 hx1]
    exact strictMonoOn_inverseRegularizedIncompleteBeta ha hb ⟨hδ0, hδ1⟩ ⟨hu0, hu.2⟩ hu.1
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hi.2.le)]
  linarith

/-! ## Boundary parameter values -/

/-- At second parameter `1` the beta integrand loses its second factor, and the regularized
incomplete beta function is the power `x ^ a`. -/
@[simp]
theorem regularizedIncompleteBeta_one_right (ha : 0 < a) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    regularizedIncompleteBeta a 1 x = x ^ a := by
  rw [regularizedIncompleteBeta_eq_incompleteBeta_div_of_mem_Icc ha one_pos ⟨hx0, hx1⟩,
    incompleteBeta_one_right ha.le, beta_one_right ha.le]
  field_simp

/-- At first parameter `1` the reflection formula turns
`TauCeti.regularizedIncompleteBeta_one_right` into the complementary power `1 - (1 - x) ^ b`. -/
@[simp]
theorem regularizedIncompleteBeta_one_left (hb : 0 < b) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    regularizedIncompleteBeta 1 b x = 1 - (1 - x) ^ b := by
  rw [regularizedIncompleteBeta_symm one_pos hb x,
    regularizedIncompleteBeta_one_right hb (by linarith) (by linarith)]

/-- If `y ∈ (0, 1)` satisfies `regularizedIncompleteBeta a b y = u` for positive shape parameters
`a` and `b`, then the inverse regularized incomplete beta function at `u` equals `y`. -/
theorem inverseRegularizedIncompleteBeta_eq_of_regularizedIncompleteBeta_eq {y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hy0 : 0 < y) (hy1 : y < 1)
    (h : regularizedIncompleteBeta a b y = u) :
    inverseRegularizedIncompleteBeta a b u = y := by
  rw [← h]
  exact inverseRegularizedIncompleteBeta_regularizedIncompleteBeta ha hb hy0 hy1

/-- **Reflection of the inverse regularized incomplete beta function.** On the interior domain
`0 < a`, `0 < b`, and `0 < u < 1`, swapping the shape parameters reflects both the probability
level and the output across `1 / 2`. Outside `(0, 1)` the zero junk value breaks the outer
`1 - ·` reflection. -/
theorem inverseRegularizedIncompleteBeta_symm (ha : 0 < a) (hb : 0 < b)
    (hu0 : 0 < u) (hu1 : u < 1) :
    inverseRegularizedIncompleteBeta a b u =
      1 - inverseRegularizedIncompleteBeta b a (1 - u) := by
  have hu'0 : 0 < 1 - u := sub_pos.mpr hu1
  have hu'1 : 1 - u < 1 := sub_lt_self 1 hu0
  have hmem := inverseRegularizedIncompleteBeta_mem_Ioo hb ha hu'0 hu'1
  refine inverseRegularizedIncompleteBeta_eq_of_regularizedIncompleteBeta_eq ha hb
    (sub_pos.mpr hmem.2) (sub_lt_self 1 hmem.1) ?_
  rw [regularizedIncompleteBeta_symm ha hb, sub_sub_cancel,
    regularizedIncompleteBeta_inverse hb ha hu'0 hu'1, sub_sub_cancel]

/-- At second shape parameter `1`, the inverse regularized incomplete beta function on `(0, 1)` is
the power `u ^ a⁻¹`. -/
@[simp]
theorem inverseRegularizedIncompleteBeta_one_right (ha : 0 < a) (hu0 : 0 < u) (hu1 : u < 1) :
    inverseRegularizedIncompleteBeta a 1 u = u ^ a⁻¹ := by
  have hq : u ^ a⁻¹ ∈ Ioo 0 1 :=
    ⟨Real.rpow_pos_of_pos hu0 _, Real.rpow_lt_one hu0.le hu1 (inv_pos.2 ha)⟩
  refine inverseRegularizedIncompleteBeta_eq_of_regularizedIncompleteBeta_eq ha one_pos hq.1 hq.2 ?_
  rw [regularizedIncompleteBeta_one_right ha hq.1.le hq.2.le, ← Real.rpow_mul hu0.le,
    inv_mul_cancel₀ ha.ne', Real.rpow_one]

/-- At first shape parameter `1`, the inverse regularized incomplete beta function on `(0, 1)` is
the complementary power `1 - (1 - u) ^ b⁻¹`. -/
@[simp]
theorem inverseRegularizedIncompleteBeta_one_left (hb : 0 < b) (hu0 : 0 < u) (hu1 : u < 1) :
    inverseRegularizedIncompleteBeta 1 b u = 1 - (1 - u) ^ b⁻¹ := by
  rw [inverseRegularizedIncompleteBeta_symm one_pos hb hu0 hu1,
    inverseRegularizedIncompleteBeta_one_right hb (sub_pos.mpr hu1) (sub_lt_self 1 hu0)]

/-! ## The unit-step recurrence -/

/-- The unit-step recurrence in the first parameter,
`I_x(a + 1, b) = I_x(a, b) - x ^ a * (1 - x) ^ b / (a * Β(a, b))`, in the form of
[DLMF 8.17.20](https://dlmf.nist.gov/8.17.E20).

The argument is restricted to `0 ≤ x ≤ 1`: outside `[0, 1]` the clamping freezes both regularized
values at `0` or at `1` while the subtracted term keeps varying with `x`, so the displayed formula
fails there. -/
theorem regularizedIncompleteBeta_add_one_left (ha : 0 < a) (hb : 0 < b)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    regularizedIncompleteBeta (a + 1) b x = regularizedIncompleteBeta a b x -
      x ^ a * (1 - x) ^ b / (a * beta a b) := by
  have ha1 : 0 < a + 1 := by linarith
  rcases hx1.eq_or_lt with rfl | hx1
  · simp [ha.le, ha1.le, hb, hb.ne']
  -- the antidiagonal step at `(a, b + 1)`, with `B_x(a, b + 1) = B_x(a, b) - B_x(a + 1, b)`
  have hstep := mul_incompleteBeta_eq_add_mul_add_one_left_sub_one_right ha (b + 1) hx1
  have hsplit : incompleteBeta a (b + 1) x = incompleteBeta a b x - incompleteBeta (a + 1) b x := by
    simpa only [incompleteBeta_def, add_sub_cancel_right] using
      integral_rpow_mul_one_sub_rpow_add_one_right ha hb
  rw [add_sub_cancel_right, hsplit] at hstep
  have hmem : x ∈ Icc (0 : ℝ) 1 := ⟨hx0, hx1.le⟩
  have hab := (add_pos ha hb).ne'
  rw [regularizedIncompleteBeta_eq_incompleteBeta_div_of_mem_Icc ha1 hb hmem,
    regularizedIncompleteBeta_eq_incompleteBeta_div_of_mem_Icc ha hb hmem,
    beta_add_one_left ha.ne' hab]
  have hbeta := (beta_pos ha hb).ne'
  field_simp
  linear_combination -hstep

/-- The unit-step recurrence in the second parameter,
`I_x(a, b + 1) = I_x(a, b) + x ^ a * (1 - x) ^ b / (b * Β(a, b))`.

It is the reflection of `TauCeti.regularizedIncompleteBeta_add_one_left`, and carries the same
restriction `0 ≤ x ≤ 1` for the same reason. -/
theorem regularizedIncompleteBeta_add_one_right (ha : 0 < a) (hb : 0 < b)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    regularizedIncompleteBeta a (b + 1) x = regularizedIncompleteBeta a b x +
      x ^ a * (1 - x) ^ b / (b * beta a b) := by
  have hstep := regularizedIncompleteBeta_add_one_left hb ha (by linarith : (0 : ℝ) ≤ 1 - x)
    (by linarith : (1 : ℝ) - x ≤ 1)
  rw [sub_sub_cancel, beta_comm b a] at hstep
  rw [regularizedIncompleteBeta_symm ha (by linarith : (0 : ℝ) < b + 1) x, hstep,
    regularizedIncompleteBeta_symm ha hb x]
  ring

/-- The step along the antidiagonal `a + b = const`, which is the recurrence the binomial tail
runs on:
`I_x(a, b + 1) - I_x(a + 1, b) = Γ(a + b + 1) / (Γ(a + 1) * Γ(b + 1)) * (x ^ a * (1 - x) ^ b)`.

The coefficient is the generalized binomial coefficient `(a + b).choose a`, so at natural
parameters `a = m` and `b = n - m` the right-hand side is the `m`-th binomial weight
`(n.choose m) * x ^ m * (1 - x) ^ (n - m)`.

The first parameter is only assumed nonnegative. At `a = 0` the identity reads
`1 - I_x(1, b) = (1 - x) ^ b`, which holds precisely because
`TauCeti.regularizedIncompleteBeta` takes the value `1` at first parameter `0`: the boundary
convention is what makes the antidiagonal recurrence start at `a = 0`. -/
theorem regularizedIncompleteBeta_add_one_right_sub_add_one_left (ha : 0 ≤ a) (hb : 0 < b)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    regularizedIncompleteBeta a (b + 1) x - regularizedIncompleteBeta (a + 1) b x =
      Real.Gamma (a + b + 1) / (Real.Gamma (a + 1) * Real.Gamma (b + 1)) *
        (x ^ a * (1 - x) ^ b) := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [regularizedIncompleteBeta_zero_left (by linarith) hx0, zero_add,
      regularizedIncompleteBeta_one_left hb hx0 hx1, Real.rpow_zero, Real.Gamma_one, one_mul,
      zero_add, one_mul]
    field_simp
    ring
  have hGa := (Real.Gamma_pos_of_pos ha).ne'
  have hGb := (Real.Gamma_pos_of_pos hb).ne'
  have hGab := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  have hkey : 1 / (b * beta a b) + 1 / (a * beta a b) =
      Real.Gamma (a + b + 1) / (Real.Gamma (a + 1) * Real.Gamma (b + 1)) := by
    rw [ProbabilityTheory.beta, Real.Gamma_add_one ha.ne', Real.Gamma_add_one hb.ne',
      Real.Gamma_add_one (add_pos ha hb).ne']
    field_simp
  rw [regularizedIncompleteBeta_add_one_right ha hb hx0 hx1,
    regularizedIncompleteBeta_add_one_left ha hb hx0 hx1]
  linear_combination (x ^ a * (1 - x) ^ b) * hkey

end TauCeti
