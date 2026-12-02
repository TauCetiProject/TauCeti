/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Bennett's rate function

Bennett's rate function `Real.bennettH u = (1 + u) * log (1 + u) - u` is the Legendre transform of
`exp λ - λ - 1` on `[-1, ∞)`. This file defines `Real.bennettH` and establishes its values at `0`
and `-1`, nonnegativity on `[-1, ∞)`, and the Bernstein comparison
`u ^ 2 / (2 * (1 + u / 3)) ≤ u.bennettH` for `u ≥ -1`.

## Main results

* `Real.bennettH` and `Real.bennettH_def`: Bennett's rate function
  `h (u) = (1 + u) * log (1 + u) - u`;
* `Real.bennettH_zero`, `Real.bennettH_neg_one`, and `Real.bennettH_nonneg`: boundary values and
  nonnegativity on `[-1, ∞)`;
* `Real.sq_div_le_bennettH`: Bernstein comparison `u² / (2 * (1 + u / 3)) ≤ u.bennettH` for
  `u ≥ -1`;
* `Real.log_one_add_mul_div_nonneg` and `Real.neg_log_mul_add_eq_neg_mul_bennettH`:
  nonnegativity and Legendre evaluation of the optimizer `log (1 + b * ε / v) / b`.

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

/-- Nonnegativity of the Bennett Chernoff optimizer `log (1 + b * ε / v) / b`. -/
theorem log_one_add_mul_div_nonneg {b v ε : ℝ} (hε : 0 ≤ ε) (hv : 0 ≤ v)
    (h1u : 0 < 1 + b * ε / v) : 0 ≤ log (1 + b * ε / v) / b := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  rcases hε.eq_or_lt with rfl | hεpos
  · simp
  rcases hv.eq_or_lt with rfl | hvpos
  · simp
  rcases hb.lt_or_gt with hbneg | hbpos
  · have hle1 : 1 + b * ε / v ≤ 1 := by
      have hbn : b * ε ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hbneg.le hεpos.le
      have hdn : b * ε / v ≤ 0 := div_nonpos_of_nonpos_of_nonneg hbn hvpos.le
      linarith
    exact div_nonneg_of_nonpos (log_nonpos h1u.le hle1) hbneg.le
  · have hlog : 0 ≤ log (1 + b * ε / v) := log_nonneg (by
      have : 0 ≤ b * ε / v := by positivity
      linarith)
    exact div_nonneg hlog hbpos.le

/-- Legendre evaluation of `exp (b * t) - b * t - 1` at `t = log (1 + b * ε / v) / b`. -/
theorem neg_log_mul_add_eq_neg_mul_bennettH {b v ε : ℝ} (h1u : 0 < 1 + b * ε / v) :
    -(log (1 + b * ε / v) / b * ε) +
        v / b ^ 2 * (exp (b * (log (1 + b * ε / v) / b)) -
          b * (log (1 + b * ε / v) / b) - 1) =
      -(v / b ^ 2 * (b * ε / v).bennettH) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hbt : b * (log (1 + b * ε / v) / b) = log (1 + b * ε / v) := mul_div_cancel₀ _ hb
  rw [hbt, exp_log h1u, bennettH_def]
  field_simp
  ring

end Real
