/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# The function `log (u / (1 - exp (-u)))`

On `[0, ∞)` the function `q(u) = log (u / (1 - e^{-u}))`, with the value `q(0) = 0` that Lean's
conventions give it, is continuous and strictly concave: `q(u) = u/2 - log (sinh (u/2) / (u/2))`,
and `q'(u) = 1/u - 1/(e^u - 1)` is strictly decreasing. So `q(u) / u` is strictly decreasing and,
since `q' > 0`, `q` is strictly increasing. These two monotonicity statements compare
`(1 - e^{-cx})^a` with the regularized incomplete Gamma function `P(a, x)`.

## Main results

* `Real.hasDerivAt_log_div_one_sub_exp_neg`: `q'(u) = 1/u - 1/(e^u - 1)` for `u > 0`;
* `Real.continuousOn_log_div_one_sub_exp_neg`: `q` is continuous on `[0, ∞)`;
* `Real.strictConcaveOn_log_div_one_sub_exp_neg`: `q` is strictly concave on `[0, ∞)`;
* `Real.strictMonoOn_log_div_one_sub_exp_neg`: `q` is strictly increasing on `(0, ∞)`;
* `Real.strictAntiOn_log_div_one_sub_exp_neg_div`: `q(u) / u` is strictly decreasing on `(0, ∞)`.
-/

public section

open Filter Set
open scoped Topology

namespace Real

/-- The derivative of `log (u / (1 - e^{-u}))` at `u > 0` is `1/u - 1/(e^u - 1)`. -/
theorem hasDerivAt_log_div_one_sub_exp_neg {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun u => log (u / (1 - exp (-u)))) (1 / u - 1 / (exp u - 1)) u := by
  have h1 := one_sub_exp_neg_pos hu
  have _ : 0 < exp u - 1 := sub_pos.2 (one_lt_exp_iff.2 hu)
  have h3 : exp u * (1 - exp (-u)) = exp u - 1 := by
    rw [mul_sub, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  refine (((hasDerivAt_id' u).fun_div ((hasDerivAt_neg u).exp.const_sub 1) h1.ne').log
    (div_pos hu h1).ne').congr_deriv ?_
  rw [← h3]
  field_simp
  rw [exp_neg]
  field_simp

/-- `log (u / (1 - e^{-u}))` is continuous on `[0, ∞)`, with value `0` at `u = 0`. -/
theorem continuousOn_log_div_one_sub_exp_neg :
    ContinuousOn (fun u => log (u / (1 - exp (-u)))) (Ici 0) := by
  intro u hu
  rcases (mem_Ici.1 hu).eq_or_lt with rfl | hu
  · -- `(1 - e^{-u}) / u → 1` as `u → 0`, a derivative
    have h : Tendsto (fun u => (1 - exp (-u)) / u) (𝓝[≠] 0) (𝓝 1) := by
      have := hasDerivAt_iff_tendsto_slope_zero.1 ((hasDerivAt_neg (0 : ℝ)).exp.const_sub 1)
      simpa [div_eq_inv_mul] using this
    have h2 := (h.inv₀ one_ne_zero).log (by simp)
    simp only [inv_div, inv_one, log_one] at h2
    have h3 : ContinuousAt (fun u => log (u / (1 - exp (-u)))) 0 :=
      continuousAt_iff_punctured_nhds.2 (by simpa using h2)
    exact h3.continuousWithinAt
  · exact (hasDerivAt_log_div_one_sub_exp_neg hu).continuousAt.continuousWithinAt

/-- `1/u - 1/(e^u - 1)` is strictly decreasing in `u > 0`. -/
private theorem strictAntiOn_one_div_sub_one_div_exp_sub_one :
    StrictAntiOn (fun u => 1 / u - 1 / (exp u - 1)) (Ioi 0) := by
  have hE {u : ℝ} (hu : 0 < u) : 0 < exp u - 1 := sub_pos.2 (one_lt_exp_iff.2 hu)
  have hd {u : ℝ} (hu : 0 < u) : HasDerivAt (fun u => 1 / u - 1 / (exp u - 1))
      (-1 / u ^ 2 - -exp u / (exp u - 1) ^ 2) u := by
    simp only [one_div]
    exact ((hasDerivAt_id u).fun_inv hu.ne').fun_sub
      (((hasDerivAt_exp u).sub_const 1).fun_inv (hE hu).ne')
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0)
    (fun u hu => (hd hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd (by simpa using hu)).hasDerivWithinAt) fun u hu => ?_
  have hu : 0 < u := by simpa using hu
  -- `u < 2 sinh (u / 2)`, that is `u² e^u < (e^u - 1)²`
  have hs := self_lt_sinh_iff.2 (half_pos hu)
  have h1 : exp u - 1 = 2 * sinh (u / 2) * exp (u / 2) := by
    rw [sinh_eq, mul_div_cancel₀ _ two_ne_zero, sub_mul, ← exp_add, ← exp_add]
    simp
  have h2 : exp u = exp (u / 2) ^ 2 := by rw [← exp_natCast_mul]; congr 1; push_cast; ring
  have h3 : u ^ 2 < (2 * sinh (u / 2)) ^ 2 := by gcongr; linarith
  have _ : 0 < sinh (u / 2) := by linarith
  rw [h1, h2, neg_div, neg_div, sub_neg_eq_add, neg_add_lt_iff_lt_add, add_zero, mul_pow,
    div_mul_cancel_right₀ (by positivity), ← one_div]
  exact one_div_lt_one_div_of_lt (by positivity) h3

/-- `log (u / (1 - e^{-u}))` is strictly concave on `[0, ∞)`. -/
theorem strictConcaveOn_log_div_one_sub_exp_neg :
    StrictConcaveOn ℝ (Ici 0) fun u => log (u / (1 - exp (-u))) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0)
    continuousOn_log_div_one_sub_exp_neg ?_
  rw [interior_Ici]
  exact strictAntiOn_one_div_sub_one_div_exp_sub_one.congr
    fun u hu => (hasDerivAt_log_div_one_sub_exp_neg hu).deriv.symm

/-- `log (u / (1 - e^{-u}))` is strictly increasing in `u > 0`. -/
theorem strictMonoOn_log_div_one_sub_exp_neg :
    StrictMonoOn (fun u => log (u / (1 - exp (-u)))) (Ioi 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0)
    (continuousOn_log_div_one_sub_exp_neg.mono Ioi_subset_Ici_self)
    (fun u hu => (hasDerivAt_log_div_one_sub_exp_neg (by simpa using hu)).hasDerivWithinAt)
    fun u hu => ?_
  have hu : 0 < u := by simpa using hu
  exact sub_pos.2 (one_div_lt_one_div_of_lt hu (by linarith [add_one_lt_exp hu.ne']))

/-- `log (u / (1 - e^{-u})) / u` is strictly decreasing in `u > 0`. -/
theorem strictAntiOn_log_div_one_sub_exp_neg_div :
    StrictAntiOn (fun u => log (u / (1 - exp (-u))) / u) (Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  simpa using strictConcaveOn_log_div_one_sub_exp_neg.secant_strict_mono (a := 0)
    self_mem_Ici hx.le hy.le hx.ne' hy.ne' hxy

end Real
