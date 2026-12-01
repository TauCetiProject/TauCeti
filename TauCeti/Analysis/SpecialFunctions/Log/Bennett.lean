/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Bennett's rate function

Bennett's rate function `Real.bennettH u = (1 + u) * log (1 + u) - u` is the Legendre transform of
`exp λ - λ - 1` on `[-1, ∞)`. This file defines `Real.bennettH` and establishes its values at `0`
and `-1`, nonnegativity on `[-1, ∞)`, and the Bernstein comparison
`u ^ 2 / (2 * (1 + u / 3)) ≤ u.bennettH` for `u ≥ 0`.

## Main results

* `Real.bennettH` and `Real.bennettH_def`: Bennett's rate function
  `h (u) = (1 + u) * log (1 + u) - u`;
* `Real.bennettH_zero`, `Real.bennettH_neg_one`, and `Real.bennettH_nonneg`: boundary values and
  nonnegativity on `[-1, ∞)`;
* `Real.sq_div_le_bennettH`: Bernstein comparison `u² / (2 * (1 + u / 3)) ≤ u.bennettH` for
  `u ≥ 0`.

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
  rcases hu.eq_or_lt with rfl | hu
  · simp
  have h1u : 0 < 1 + u := by linarith
  have h := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos h1u) h1u.le
  rw [mul_sub, mul_one, mul_inv_cancel₀ h1u.ne'] at h
  rw [bennettH_def]
  linarith

private theorem hasDerivAt_bennettGap {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun x ↦ x.bennettH - x ^ 2 / (2 * (1 + x / 3)))
      (log (1 + u) - (3 * u ^ 2 + 18 * u) / (2 * (u + 3) ^ 2)) u := by
  have h1u : 1 + u ≠ 0 := by linarith
  have hu3 : u + 3 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x ↦ (1 + x) * log (1 + x) - x) (log (1 + u)) u := by
    have ha : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := by simpa using (hasDerivAt_id u).const_add 1
    have hb : HasDerivAt (fun x : ℝ ↦ log (1 + x)) (1 * (1 + u)⁻¹) u := ha.log h1u
    have hmul := (ha.mul hb).sub (hasDerivAt_id u)
    convert hmul using 1
    · ext x; simp
    · field_simp; ring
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

private theorem hasDerivAt_bennettGapDeriv {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun x ↦ log (1 + x) - (3 * x ^ 2 + 18 * x) / (2 * (x + 3) ^ 2))
      ((u ^ 3 + 9 * u ^ 2) / ((1 + u) * (u + 3) ^ 3)) u := by
  have h1u : 1 + u ≠ 0 := by linarith
  have hu3 : u + 3 ≠ 0 := by linarith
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

/-- The Bernstein comparison `u² / (2 * (1 + u / 3)) ≤ u.bennettH` for `0 ≤ u`. -/
theorem sq_div_le_bennettH {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / (2 * (1 + u / 3)) ≤ u.bennettH := by
  let f : ℝ → ℝ := fun x ↦ x.bennettH - x ^ 2 / (2 * (1 + x / 3))
  let g : ℝ → ℝ := fun x ↦ log (1 + x) - (3 * x ^ 2 + 18 * x) / (2 * (x + 3) ^ 2)
  have hg_mono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x hx ↦ (hasDerivAt_bennettGapDeriv hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_bennettGapDeriv (interior_subset hx)).hasDerivWithinAt)
      fun x hx ↦ ?_
    have hx0 : 0 ≤ x := interior_subset hx
    positivity
  have hg_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ g x := by
    simpa [g] using hg_mono (by simp : (0 : ℝ) ∈ Ici 0) hx hx
  have hf_mono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x hx ↦ (hasDerivAt_bennettGap hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_bennettGap (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦ hg_nonneg x (interior_subset hx))
  have hf0 : 0 ≤ f u := by
    simpa [f] using hf_mono (by simp : (0 : ℝ) ∈ Ici 0) hu hu
  linarith

end Real
