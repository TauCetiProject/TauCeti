/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Bennett's rate function

Bennett's rate function `Real.bennettH u = (1 + u) * log (1 + u) - u` is the Legendre transform of
`exp λ - λ - 1` on `[-1, ∞)`. This file defines `Real.bennettH` and establishes its values at `0`
and `-1`, nonnegativity on `[-1, ∞)`, its Legendre-transform characterisation, and the Bernstein
comparison `u ^ 2 / (2 * (1 + u / 3)) ≤ u.bennettH` for `u ≥ -1`.

## Main results

* `Real.bennettH` and `Real.bennettH_def`: Bennett's rate function
  `h (u) = (1 + u) * log (1 + u) - u`;
* `Real.bennettH_zero`, `Real.bennettH_neg_one`, and `Real.bennettH_nonneg`: boundary values and
  nonnegativity on `[-1, ∞)`;
* `Real.bennettH_eq_klFun`: `h (u)` is the Kullback–Leibler integrand
  `InformationTheory.klFun` at `1 + u`;
* `Real.mul_sub_le_bennettH` and `Real.isGreatest_bennettH`: the Fenchel–Young inequality
  `t u - (exp t - t - 1) ≤ h (u)` for `u ≥ -1`, and for `u > -1` the identification of `h (u)` as
  the largest value of `t u - (exp t - t - 1)`, attained at `t = log (1 + u)`;
* `Real.rpow_mul_exp_le_exp_neg_mul_mul_exp`: the optimized Chernoff expression
  `(m / t)^t e^(t - m)` is at most `e^(-s t) exp (m (e^s - 1))` at any `s`;
* `Real.sq_div_le_bennettH`: Bernstein comparison `u² / (2 * (1 + u / 3)) ≤ u.bennettH` for
  `u ≥ -1`.

## References

* G. Bennett, *Probability inequalities for the sum of independent random variables*,
  J. Amer. Statist. Assoc. 57 (1962), 33–45.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press (2013), §2.7.
-/

public section

noncomputable section

open Set

namespace Real

/-- Bennett's function `h (u) = (1 + u) * log (1 + u) - u`, the Legendre transform of
`φ (λ) = exp λ - λ - 1` on `[-1, ∞)`. -/
def bennettH (u : ℝ) : ℝ := (1 + u) * log (1 + u) - u

/-- Characteristic formula for Bennett's rate function `Real.bennettH`. -/
theorem bennettH_def (u : ℝ) : u.bennettH = (1 + u) * log (1 + u) - u := (rfl)

/-- `bennettH` vanishes at `0`. -/
@[simp]
theorem bennettH_zero : (0 : ℝ).bennettH = 0 := by simp [bennettH_def]

/-- `bennettH` takes the value `1` at `-1`. -/
@[simp]
theorem bennettH_neg_one : (-1 : ℝ).bennettH = 1 := by simp [bennettH_def]

/-- Bennett's function is nonnegative on `[-1, ∞)`. -/
theorem bennettH_nonneg {u : ℝ} (hu : -1 ≤ u) : 0 ≤ u.bennettH := by
  rw [bennettH_def]
  linarith [self_sub_one_le_mul_log (by linarith : 0 ≤ 1 + u)]

/-- Bennett's function is the Kullback–Leibler integrand `x log x + 1 - x` at `x = 1 + u`. -/
theorem bennettH_eq_klFun (u : ℝ) : u.bennettH = InformationTheory.klFun (1 + u) := by
  rw [bennettH_def, InformationTheory.klFun_apply]
  ring

/-- The Poisson Chernoff expression is the exponential of a scaled Bennett rate function.
This includes the endpoint `t = 0`, where both sides equal `exp (-m)`. -/
theorem rpow_mul_exp_eq_exp_neg_mul_bennettH {m t : ℝ} (hm : 0 < m) (ht : 0 ≤ t) :
    (m / t) ^ t * exp (t - m) = exp (-(m * bennettH ((t - m) / m))) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [bennettH_def, hm.ne']
  have hratio : 1 + (t - m) / m = t / m := by field_simp; ring
  rw [rpow_def_of_pos (div_pos hm ht), ← exp_add, bennettH_def, hratio,
    log_div hm.ne' ht.ne', log_div ht.ne' hm.ne']
  congr 1
  field_simp
  ring

/-- **Fenchel–Young inequality for Bennett's function.** For `u ≥ -1` and every real `t`,
`t u - (exp t - t - 1) ≤ h (u)`. At `u = -1` the bound is not attained. -/
theorem mul_sub_le_bennettH {u : ℝ} (hu : -1 ≤ u) (t : ℝ) :
    t * u - (exp t - t - 1) ≤ u.bennettH := by
  rw [bennettH_def]
  rcases hu.eq_or_lt with rfl | hu
  · simp only [add_neg_cancel, log_zero, mul_zero, zero_sub, neg_neg]
    linarith [exp_pos t]
  -- With `y = 1 + u > 0` and `s = t - log y`, the gap is `y (exp s - 1 - s) ≥ 0`.
  have hy : 0 < 1 + u := by linarith
  have hexp : exp t = (1 + u) * exp (t - log (1 + u)) := by
    rw [exp_sub, exp_log hy, mul_div_cancel₀ _ hy.ne']
  have hs := add_one_le_exp (t - log (1 + u))
  rw [hexp]
  nlinarith [mul_le_mul_of_nonneg_left hs hy.le]

/-- **Optimality of the Chernoff parameter.** The optimized Poisson Chernoff expression
`(m / t)^t e^(t - m)` is at most the expression `e^(-s t) exp (m (e^s - 1))` at any real
parameter `s`. -/
theorem rpow_mul_exp_le_exp_neg_mul_mul_exp {m t : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t) (s : ℝ) :
    (m / t) ^ t * exp (t - m) ≤ exp (-s * t) * exp (m * (exp s - 1)) := by
  rcases hm.eq_or_lt with rfl | hm
  · rcases ht.eq_or_lt with rfl | ht
    · simp
    · rw [zero_div, zero_rpow ht.ne', zero_mul]
      positivity
  rw [rpow_mul_exp_eq_exp_neg_mul_bennettH hm ht, ← exp_add, exp_le_exp]
  have hu : -1 ≤ (t - m) / m := by
    rw [le_div_iff₀ hm]
    linarith
  have h := mul_le_mul_of_nonneg_left (mul_sub_le_bennettH hu s) hm.le
  rw [mul_sub, mul_left_comm, mul_div_cancel₀ _ hm.ne'] at h
  linarith

/-- **Bennett's function is the Legendre transform of `exp t - t - 1`.** For `u > -1`, `h (u)` is
the greatest value of `t u - (exp t - t - 1)` over real `t`, attained at `t = log (1 + u)`. -/
theorem isGreatest_bennettH {u : ℝ} (hu : -1 < u) :
    IsGreatest (range fun t ↦ t * u - (exp t - t - 1)) u.bennettH := by
  refine ⟨⟨log (1 + u), ?_⟩, ?_⟩
  · dsimp only
    rw [exp_log (by linarith), bennettH_def]
    ring
  · rintro _ ⟨t, rfl⟩
    exact mul_sub_le_bennettH hu.le t

private theorem hasDerivAt_bennettGap {u : ℝ} (hu : -1 < u) :
    HasDerivAt (fun x ↦ x.bennettH - x ^ 2 / (2 * (1 + x / 3)))
      (log (1 + u) - (3 * u ^ 2 + 18 * u) / (2 * (u + 3) ^ 2)) u := by
  have h1u : 1 + u ≠ 0 := by linarith
  have hu3pos : 0 < u + 3 := by linarith
  have hu3 : u + 3 ≠ 0 := hu3pos.ne'
  have h1 : HasDerivAt (fun x ↦ (1 + x) * log (1 + x) - x) (log (1 + u)) u := by
    have hcomp := (hasDerivAt_mul_log h1u).comp u ((hasDerivAt_id u).const_add 1)
    simpa [Function.comp_def, Pi.sub_def] using hcomp.sub (hasDerivAt_id u)
  have h2 : HasDerivAt (fun x ↦ x ^ 2 / (2 * (1 + x / 3)))
      ((3 * u ^ 2 + 18 * u) / (2 * (u + 3) ^ 2)) u := by
    have hnum : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2) (6 * u) u := by
      convert (hasDerivAt_pow 2 u).const_mul 3 using 1; ring
    have hden : HasDerivAt (fun x : ℝ ↦ 2 * (x + 3)) 2 u := by
      simpa using ((hasDerivAt_id u).add_const 3).const_mul 2
    have hq := hnum.div hden (by positivity)
    have heq : (fun x : ℝ ↦ x ^ 2 / (2 * (1 + x / 3))) = fun x : ℝ ↦ 3 * x ^ 2 / (2 * (x + 3)) := by
      ext x; field_simp; ring
    rw [heq]
    convert hq using 1
    field_simp
    ring
  convert h1.sub h2 using 1
  ext x
  simp [bennettH_def]

private theorem hasDerivAt_bennettGapDeriv {u : ℝ} (hu : -1 < u) :
    HasDerivAt (fun x ↦ log (1 + x) - (3 * x ^ 2 + 18 * x) / (2 * (x + 3) ^ 2))
      ((u ^ 3 + 9 * u ^ 2) / ((1 + u) * (u + 3) ^ 3)) u := by
  have h1u : 1 + u ≠ 0 := by linarith
  have hu3pos : 0 < u + 3 := by linarith
  have hu3 : u + 3 ≠ 0 := hu3pos.ne'
  have h1 : HasDerivAt (fun x ↦ log (1 + x)) (1 + u)⁻¹ u := by
    simpa using ((hasDerivAt_id u).const_add 1).log h1u
  have h2 : HasDerivAt (fun x ↦ (3 * x ^ 2 + 18 * x) / (2 * (x + 3) ^ 2))
      (27 / (u + 3) ^ 3) u := by
    have hnum : HasDerivAt (fun x ↦ 3 * x ^ 2 + 18 * x) (6 * u + 18) u := by
      have ha : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2) (6 * u) u := by
        convert (hasDerivAt_pow 2 u).const_mul 3 using 1; ring
      have hb : HasDerivAt (fun x : ℝ ↦ 18 * x) 18 u := by
        simpa using (hasDerivAt_id u).const_mul 18
      exact ha.add hb
    have hden : HasDerivAt (fun x : ℝ ↦ 2 * (x + 3) ^ 2) (4 * (u + 3)) u := by
      have hlin : HasDerivAt (fun x : ℝ ↦ x + 3) 1 u := by simpa using (hasDerivAt_id u).add_const 3
      have hsq : HasDerivAt (fun x : ℝ ↦ (x + 3) ^ 2) (2 * (u + 3)) u := by
        convert (hasDerivAt_pow 2 (u + 3)).comp u hlin using 1
        · ext x; simp
        · norm_num
      convert hsq.const_mul 2 using 1
      ring
    convert hnum.div hden (by positivity) using 1
    field_simp
    ring
  convert h1.sub h2 using 1
  field_simp
  ring

/-- The Bernstein comparison `u² / (2 * (1 + u / 3)) ≤ u.bennettH` for `-1 ≤ u`. -/
theorem sq_div_le_bennettH {u : ℝ} (hu : -1 ≤ u) :
    u ^ 2 / (2 * (1 + u / 3)) ≤ u.bennettH := by
  rcases hu.eq_or_lt with rfl | hu
  · norm_num [bennettH_neg_one]
  let f : ℝ → ℝ := fun x ↦ x.bennettH - x ^ 2 / (2 * (1 + x / 3))
  let g : ℝ → ℝ := fun x ↦ log (1 + x) - (3 * x ^ 2 + 18 * x) / (2 * (x + 3) ^ 2)
  have hg_mono : MonotoneOn g (Ioi (-1)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi (-1))
      (fun x hx ↦ (hasDerivAt_bennettGapDeriv hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_bennettGapDeriv (interior_subset hx)).hasDerivWithinAt)
      fun x hx ↦ ?_
    have h1x : 0 < 1 + x := by linarith [mem_Ioi.1 (interior_subset hx)]
    have hx3 : 0 < x + 3 := by linarith
    have hx9 : 0 ≤ x + 9 := by linarith
    have hnum : 0 ≤ x ^ 3 + 9 * x ^ 2 := by
      have : x ^ 3 + 9 * x ^ 2 = x ^ 2 * (x + 9) := by ring
      rw [this]
      exact mul_nonneg (sq_nonneg x) hx9
    exact div_nonneg hnum (by positivity)
  rcases le_or_gt u 0 with hu0 | hu0
  · have hg_nonpos (x : ℝ) (hx : x ∈ Ioc (-1) 0) : g x ≤ 0 := by
      simpa [g] using hg_mono hx.1 (by norm_num : (0 : ℝ) ∈ Ioi (-1)) hx.2
    have hf_anti : AntitoneOn f (Ioc (-1) 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc (-1) 0)
        (fun x hx ↦ (hasDerivAt_bennettGap hx.1).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hasDerivAt_bennettGap (interior_subset hx).1).hasDerivWithinAt)
        (fun x hx ↦ hg_nonpos x (interior_subset hx))
    have hf0 : 0 ≤ f u := by
      simpa [f] using hf_anti ⟨hu, hu0⟩ ⟨by norm_num, le_rfl⟩ hu0
    linarith
  · have hg_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ g x := by
      simpa [g] using
        hg_mono (by norm_num : (0 : ℝ) ∈ Ioi (-1)) (mem_Ioi.2 (by linarith)) hx
    have hf_mono : MonotoneOn f (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun x hx ↦ (hasDerivAt_bennettGap
          (by linarith [mem_Ici.1 hx])).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hasDerivAt_bennettGap
          (by linarith [mem_Ici.1 (interior_subset hx)])).hasDerivWithinAt)
        (fun x hx ↦ hg_nonneg x (interior_subset hx))
    have hf0 : 0 ≤ f u := by
      simpa [f] using hf_mono (by simp : (0 : ℝ) ∈ Ici 0) hu0.le hu0.le
    linarith

end Real
