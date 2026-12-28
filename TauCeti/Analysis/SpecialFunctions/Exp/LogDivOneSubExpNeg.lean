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
import Mathlib.Order.Monotone.Union
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# The function `log (u / (1 - exp (-u)))`

The function `q(u) = log (u / (1 - e^{-u}))`, with the value `q(0) = 0` that Lean's conventions give
it, is continuous on `ℝ`, and strictly increasing since `q'(u) = 1/u - 1/(e^u - 1) > 0` for `u ≠ 0`.
On `[0, ∞)` it is strictly concave, because `q'` is strictly decreasing on `(0, ∞)`
(`Real.strictAntiOn_one_div_sub_one_div_exp_sub_one`), so `q(u) / u` is strictly decreasing there.
These two monotonicity statements compare `(1 - e^{-cx})^a` with the regularized incomplete Gamma
function `P(a, x)`.

## Main results

* `Real.hasDerivAt_log_div_one_sub_exp_neg`: `q'(u) = 1/u - 1/(e^u - 1)` for `u ≠ 0`;
* `Real.continuous_log_div_one_sub_exp_neg`: `q` is continuous on `ℝ`;
* `Real.strictConcaveOn_log_div_one_sub_exp_neg`: `q` is strictly concave on `[0, ∞)`;
* `Real.strictMono_log_div_one_sub_exp_neg`: `q` is strictly increasing on `ℝ`;
* `Real.strictAntiOn_log_div_one_sub_exp_neg_div`: `q(u) / u` is strictly decreasing on `(0, ∞)`.
-/

public section

open Filter Set
open scoped Topology

namespace Real

/-- The derivative of `log (u / (1 - e^{-u}))` at `u ≠ 0` is `1/u - 1/(e^u - 1)`. -/
theorem hasDerivAt_log_div_one_sub_exp_neg {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun u => log (u / (1 - exp (-u)))) (1 / u - 1 / (exp u - 1)) u := by
  have h1 : 1 - exp (-u) ≠ 0 :=
    sub_ne_zero.2 fun h => hu (by simpa using (exp_eq_one_iff (-u)).1 h.symm)
  have h3 : exp u * (1 - exp (-u)) = exp u - 1 := by
    rw [mul_sub, ← exp_add, add_neg_cancel, exp_zero, mul_one]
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
  · -- `(1 - e^{-u}) / u → 1` as `u → 0`, a derivative
    have h : Tendsto (fun u => (1 - exp (-u)) / u) (𝓝[≠] 0) (𝓝 1) := by
      have := hasDerivAt_iff_tendsto_slope_zero.1 ((hasDerivAt_neg (0 : ℝ)).exp.const_sub 1)
      simpa [div_eq_inv_mul] using this
    have h2 := (h.inv₀ one_ne_zero).log (by simp)
    simp only [inv_div, inv_one, log_one] at h2
    exact continuousAt_iff_punctured_nhds.2 (by simpa using h2)
  · exact (hasDerivAt_log_div_one_sub_exp_neg hu).continuousAt

/-- `log (u / (1 - e^{-u}))` is strictly concave on `[0, ∞)`. -/
theorem strictConcaveOn_log_div_one_sub_exp_neg :
    StrictConcaveOn ℝ (Ici 0) fun u => log (u / (1 - exp (-u))) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0)
    continuous_log_div_one_sub_exp_neg.continuousOn ?_
  rw [interior_Ici]
  exact strictAntiOn_one_div_sub_one_div_exp_sub_one.congr
    fun u hu => (hasDerivAt_log_div_one_sub_exp_neg (ne_of_gt hu)).deriv.symm

/-- `log (u / (1 - e^{-u}))` is strictly increasing on `ℝ`. -/
theorem strictMono_log_div_one_sub_exp_neg :
    StrictMono fun u => log (u / (1 - exp (-u))) := by
  have hc := continuous_log_div_one_sub_exp_neg
  refine StrictMonoOn.Iic_union_Ici (a := 0)
    (strictMonoOn_of_hasDerivWithinAt_pos (convex_Iic 0) hc.continuousOn
      (fun u hu => (hasDerivAt_log_div_one_sub_exp_neg ?_).hasDerivWithinAt) fun u hu => ?_)
    (strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) hc.continuousOn
      (fun u hu => (hasDerivAt_log_div_one_sub_exp_neg ?_).hasDerivWithinAt) fun u hu => ?_)
  · exact ne_of_lt (by simpa using hu)
  · have hu : u < 0 := by simpa using hu
    exact sub_pos.2 (one_div_lt_one_div_of_neg_of_lt (by simpa using hu)
      (by linarith [add_one_lt_exp hu.ne]))
  · exact ne_of_gt (by simpa using hu)
  · have hu : 0 < u := by simpa using hu
    exact sub_pos.2 (one_div_lt_one_div_of_lt hu (by linarith [add_one_lt_exp hu.ne']))

/-- `log (u / (1 - e^{-u})) / u` is strictly decreasing in `u > 0`. -/
theorem strictAntiOn_log_div_one_sub_exp_neg_div :
    StrictAntiOn (fun u => log (u / (1 - exp (-u))) / u) (Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  simpa using strictConcaveOn_log_div_one_sub_exp_neg.secant_strict_mono (a := 0)
    self_mem_Ici hx.le hy.le hx.ne' hy.ne' hxy

end Real
