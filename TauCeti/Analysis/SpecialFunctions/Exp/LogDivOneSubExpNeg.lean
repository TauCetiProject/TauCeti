/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.InvSubOne
import TauCeti.Analysis.SpecialFunctions.Exp.Limits

/-!
# The quotient `(1 - exp (-u)) / u` and the function `log (u / (1 - exp (-u)))`

For `t > 0` the quotient `(1 - e^{-t}) / t`, the mean of `e^{-s}` over `0 ≤ s ≤ t`, is smaller than
both `1` and `1 / t`.

The function `q(u) = log (u / (1 - e^{-u}))`, with the value `q(0) = 0` that Lean's conventions give
it, is differentiable on `ℝ`, with `q'(u) = 1/u - 1/(e^u - 1)` for `u ≠ 0` and `q'(0) = 1/2`. It is
strictly increasing since `q' > 0`, and strictly concave since `q'` is strictly decreasing
(`Real.strictAnti_update_one_div_sub_one_div_exp_sub_one`), so `q(u) / u` is strictly decreasing in
`u ≠ 0`. These two monotonicity statements compare `(1 - e^{-cx})^a` with the regularized incomplete
Gamma function `P(a, x)`.

## Main results

* `Real.one_sub_exp_neg_div_lt_min`: `(1 - e^{-t}) / t < min 1 (1 / t)` for `0 < t`;
* `Real.hasDerivAt_log_div_one_sub_exp_neg`: `q'(u) = 1/u - 1/(e^u - 1)` for `u ≠ 0`, and
  `Real.hasDerivAt_log_div_one_sub_exp_neg_zero`: `q'(0) = 1/2`;
* `Real.continuous_log_div_one_sub_exp_neg`: `q` is continuous on `ℝ`;
* `Real.strictConcaveOn_log_div_one_sub_exp_neg`: `q` is strictly concave on `ℝ`;
* `Real.strictMono_log_div_one_sub_exp_neg`: `q` is strictly increasing on `ℝ`;
* `Real.strictAntiOn_log_div_one_sub_exp_neg_div`: `q(u) / u` is strictly decreasing on `{0}ᶜ`.
-/

public section

open Filter Set
open scoped Topology

namespace Real

/-- `(1 - e^{-t}) / t` is strictly smaller than `min 1 (1 / t)` for `0 < t`. -/
theorem one_sub_exp_neg_div_lt_min {t : ℝ} (ht : 0 < t) :
    (1 - exp (-t)) / t < min 1 (1 / t) := by
  rw [lt_min_iff, div_lt_one ht, div_lt_div_iff_of_pos_right ht]
  exact ⟨by linarith [one_sub_lt_exp_neg ht.ne'], by linarith [exp_pos (-t)]⟩

/-- The derivative of `log (u / (1 - e^{-u}))` at `u ≠ 0` is `1/u - 1/(e^u - 1)`. -/
theorem hasDerivAt_log_div_one_sub_exp_neg {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun u => log (u / (1 - exp (-u)))) (1 / u - 1 / (exp u - 1)) u := by
  have h1 : 1 - exp (-u) ≠ 0 := one_sub_exp_neg_ne_zero hu
  have h3 : exp u * (1 - exp (-u)) = exp u - 1 := by
    rw [exp_sub_one_eq_one_sub_exp_neg_mul, mul_comm]
  refine (((hasDerivAt_id' u).fun_div ((hasDerivAt_neg u).exp.const_sub 1) h1).log
    (div_ne_zero hu h1)).congr_deriv ?_
  rw [← h3]
  field_simp
  rw [exp_neg]
  field_simp

/-- `log (u / (1 - e^{-u}))` is continuous on `ℝ`, with value `0` at `u = 0`. -/
theorem continuous_log_div_one_sub_exp_neg : Continuous fun u => log (u / (1 - exp (-u))) := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  rcases eq_or_ne u 0 with rfl | hu
  · -- `(1 - e^{-u}) / u → 1` as `u → 0`
    have h : Tendsto (fun u => (1 - exp (-u)) / u) (𝓝[≠] 0) (𝓝 1) := by
      simpa [← neg_div, neg_sub] using (tendsto_exp_mul_sub_one_div (-1)).neg
    have h2 := (h.inv₀ one_ne_zero).log (by simp)
    simp only [inv_div, inv_one, log_one] at h2
    exact continuousAt_iff_punctured_nhds.2 (by simpa using h2)
  · exact (hasDerivAt_log_div_one_sub_exp_neg hu).continuousAt

/-- The derivative of `log (u / (1 - e^{-u}))` on `ℝ` is `1/u - 1/(e^u - 1)`, extended by its limit
`1/2` at `u = 0`. -/
private theorem hasDerivAt_log_div_one_sub_exp_neg_update (u : ℝ) :
    HasDerivAt (fun u => log (u / (1 - exp (-u))))
      (Function.update (fun u => 1 / u - 1 / (exp u - 1)) 0 (1 / 2) u) u :=
  hasDerivAt_of_hasDerivAt_of_ne'
    (fun _ hy => (hasDerivAt_log_div_one_sub_exp_neg hy).congr_deriv
      (by rw [Function.update_of_ne hy]))
    continuous_log_div_one_sub_exp_neg.continuousAt
    (continuousAt_update_same.2 tendsto_one_div_sub_one_div_exp_sub_one_nhdsNE_zero) u

/-- The derivative of `log (u / (1 - e^{-u}))` at `u = 0` is `1/2`. -/
theorem hasDerivAt_log_div_one_sub_exp_neg_zero :
    HasDerivAt (fun u => log (u / (1 - exp (-u)))) (1 / 2) 0 := by
  simpa only [Function.update_self] using hasDerivAt_log_div_one_sub_exp_neg_update 0

/-- `log (u / (1 - e^{-u}))` is strictly concave on `ℝ`. -/
theorem strictConcaveOn_log_div_one_sub_exp_neg :
    StrictConcaveOn ℝ univ fun u => log (u / (1 - exp (-u))) := by
  refine StrictAnti.strictConcaveOn_univ_of_deriv continuous_log_div_one_sub_exp_neg ?_
  rw [funext fun u => (hasDerivAt_log_div_one_sub_exp_neg_update u).deriv]
  exact strictAnti_update_one_div_sub_one_div_exp_sub_one

/-- `log (u / (1 - e^{-u}))` is strictly increasing on `ℝ`. -/
theorem strictMono_log_div_one_sub_exp_neg :
    StrictMono fun u => log (u / (1 - exp (-u))) := by
  refine strictMono_of_hasDerivAt_pos hasDerivAt_log_div_one_sub_exp_neg_update fun u => ?_
  rcases eq_or_ne u 0 with rfl | hu
  · rw [Function.update_self]
    exact one_half_pos
  rw [Function.update_of_ne hu, sub_pos]
  have h := add_one_lt_exp hu
  rcases hu.lt_or_gt with hu | hu
  · exact one_div_lt_one_div_of_neg_of_lt (by simpa using hu) (by linarith)
  · exact one_div_lt_one_div_of_lt hu (by linarith)

/-- `log (u / (1 - e^{-u})) / u` is strictly decreasing in `u ≠ 0`. -/
theorem strictAntiOn_log_div_one_sub_exp_neg_div :
    StrictAntiOn (fun u => log (u / (1 - exp (-u))) / u) {0}ᶜ := by
  intro x hx y hy hxy
  simpa using strictConcaveOn_log_div_one_sub_exp_neg.secant_strict_mono (a := 0)
    (mem_univ _) (mem_univ _) (mem_univ _) hx hy hxy

end Real
