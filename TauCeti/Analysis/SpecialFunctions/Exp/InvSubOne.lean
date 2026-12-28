/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Monotone.Union
import TauCeti.Analysis.SpecialFunctions.Log.InvLog

/-!
# The function `(exp t - 1)⁻¹`

The function `g(t) = (exp t - 1)⁻¹` is the factor of the Bernoulli kernel `t / (exp t - 1)` that
carries its behaviour away from `0`. It satisfies the Riccati-type equation `g' = -(g + g²)`, it
decays like `exp (-t)` at `+∞`, and for `t > 0` it is the geometric series
`∑_{k ≥ 0} exp (-((k + 1) t))`. Its pole at `0` is that of `1 / t`: the difference `1 / t - g(t)`
extends continuously to `ℝ`, and the extension is strictly decreasing.

## Main results

* `Real.exp_sub_one_ne_zero`: `exp t - 1 ≠ 0` for `t ≠ 0`, so `g` is defined away from `0`.
* `Real.exp_sub_one_eq_one_sub_exp_neg_mul`: `exp t - 1 = (1 - exp (-t)) * exp t`.
* `Real.one_sub_exp_neg_mul_exp_le_exp_sub_one`: `(1 - exp (-s)) * exp t ≤ exp t - 1` for `s ≤ t`.
* `Real.hasDerivAt_inv_exp_sub_one`: `g' = -(g + g²)` away from `0`.
* `Real.isBigO_inv_exp_sub_one`: `g(t) = O(exp (-t))` as `t → ∞`.
* `Real.hasSum_exp_neg_nat_succ_mul`: `g(t) = ∑_{k ≥ 0} exp (-((k + 1) t))` for `t > 0`.
* `Real.hasSum_mul_exp_neg_nat_succ_mul`: `a / (exp t - 1) = ∑_{k ≥ 0} a * exp (-((k + 1) t))`
  for `t > 0`.
* `Real.tendsto_one_div_sub_one_div_exp_sub_one_nhdsNE_zero`: `1 / t - g(t) → 1 / 2` as `t → 0`.
* `Real.strictAnti_update_one_div_sub_one_div_exp_sub_one`: extended by `1 / 2` at `t = 0`, the
  function `1 / t - g(t)` is strictly decreasing on `ℝ`, and
  `Real.strictAntiOn_one_div_sub_one_div_exp_sub_one`: it is strictly decreasing on `{0}ᶜ`.
-/

public section

open Filter Asymptotics Set
open scoped Topology

namespace Real

/-- `exp t - 1` vanishes only at `t = 0`. -/
theorem exp_sub_one_ne_zero {t : ℝ} (ht : t ≠ 0) : exp t - 1 ≠ 0 :=
  sub_ne_zero.2 ((exp_eq_one_iff t).not.2 ht)

/-- Factorization `exp t - 1 = (1 - exp (-t)) * exp t`. -/
theorem exp_sub_one_eq_one_sub_exp_neg_mul (t : ℝ) :
    exp t - 1 = (1 - exp (-t)) * exp t := by
  rw [sub_mul, one_mul, ← exp_add, neg_add_cancel, exp_zero]

/-- For `s ≤ t`, `(1 - exp (-s)) * exp t ≤ exp t - 1`. -/
theorem one_sub_exp_neg_mul_exp_le_exp_sub_one {s t : ℝ} (hst : s ≤ t) :
    (1 - exp (-s)) * exp t ≤ exp t - 1 := by
  rw [exp_sub_one_eq_one_sub_exp_neg_mul t]
  gcongr

/-- The derivative of `g = (exp t - 1)⁻¹` is `-(g + g²)`. -/
theorem hasDerivAt_inv_exp_sub_one {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s ↦ (exp s - 1)⁻¹) (-((exp t - 1)⁻¹ + (exp t - 1)⁻¹ ^ 2)) t := by
  convert ((hasDerivAt_exp t).sub_const 1).inv (exp_sub_one_ne_zero ht) using 1
  field_simp
  ring

/-- `(exp t - 1)⁻¹ = O(exp (-t))` as `t → ∞`. -/
theorem isBigO_inv_exp_sub_one : (fun t ↦ (exp t - 1)⁻¹) =O[atTop] fun t ↦ exp (-t) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop (log 2)] with t ht
  have h2 : 2 ≤ exp t := (exp_log two_pos).symm.le.trans (exp_le_exp.2 ht)
  have hpos : 0 < exp t - 1 := by linarith
  rw [norm_of_nonneg (inv_pos.2 hpos).le, norm_of_nonneg (exp_pos _).le, exp_neg]
  calc (exp t - 1)⁻¹ ≤ (exp t / 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    _ = 2 * (exp t)⁻¹ := by rw [inv_div, div_eq_mul_inv]

/-- For `t > 0`, the geometric expansion `(exp t - 1)⁻¹ = ∑_{k ≥ 0} exp (-((k + 1) t))`. -/
theorem hasSum_exp_neg_nat_succ_mul {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ ↦ exp (-((k + 1) * t))) (exp t - 1)⁻¹ := by
  have h1 : 1 < exp t := one_lt_exp_iff.2 ht
  convert (hasSum_geometric_of_lt_one (exp_pos (-t)).le
    (exp_lt_one_iff.2 (neg_neg_of_pos ht))).mul_left (exp (-t)) using 1
  · funext k
    rw [← exp_natCast_mul, ← exp_add]
    ring_nf
  · have h2 : exp t - 1 ≠ 0 := by linarith
    rw [exp_neg]
    field_simp

/-- For `t > 0` and any scalar `a : ℝ`, the scaled geometric expansion
`a / (exp t - 1) = ∑_{k ≥ 0} a * exp (-((k + 1) * t))`. -/
theorem hasSum_mul_exp_neg_nat_succ_mul (a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ ↦ a * exp (-((k + 1) * t))) (a / (exp t - 1)) := by
  simpa [div_eq_mul_inv] using (hasSum_exp_neg_nat_succ_mul ht).mul_left a

/-- `1/u - 1/(e^u - 1) → 1/2` as `u → 0`, `u ≠ 0`. -/
theorem tendsto_one_div_sub_one_div_exp_sub_one_nhdsNE_zero :
    Tendsto (fun u => 1 / u - 1 / (exp u - 1)) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  -- substitute `t = e^u` in `1/log t - 1/(t - 1) → 1/2` as `t → 1`
  have h : Tendsto exp (𝓝[≠] 0) (𝓝[≠] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      simpa using (continuous_exp.tendsto 0).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun u hu => (exp_eq_one_iff u).not.2 hu⟩
  simpa [Function.comp_def] using TauCeti.tendsto_inv_log_sub_inv_sub_one_nhdsNE_one.comp h

/-- For `u ≠ 0` the function `1/u - 1/(e^u - 1)` has a negative derivative, namely
`-1/u² + e^u/(e^u - 1)²`. -/
private theorem exists_neg_hasDerivAt_one_div_sub_one_div_exp_sub_one {u : ℝ} (hu : u ≠ 0) :
    ∃ d < 0, HasDerivAt (fun u => 1 / u - 1 / (exp u - 1)) d u := by
  refine ⟨-(u ^ 2)⁻¹ - -((exp u - 1)⁻¹ + (exp u - 1)⁻¹ ^ 2), ?_, by
    simpa only [one_div] using (hasDerivAt_inv hu).fun_sub (hasDerivAt_inv_exp_sub_one hu)⟩
  -- `|u| < |2 sinh (u / 2)|`, that is `u² e^u < (e^u - 1)²`
  have hs : |u / 2| < |sinh (u / 2)| := by
    rw [abs_sinh]
    exact self_lt_sinh_iff.2 (abs_pos.2 (div_ne_zero hu two_ne_zero))
  have h1 : exp u - 1 = 2 * sinh (u / 2) * exp (u / 2) := by
    rw [sinh_eq, mul_div_cancel₀ _ two_ne_zero, sub_mul, ← exp_add, ← exp_add]
    simp
  have h2 : (exp u - 1) ^ 2 = (2 * sinh (u / 2)) ^ 2 * exp u := by
    rw [h1, mul_pow, ← exp_natCast_mul]
    congr 2
    push_cast
    ring
  have h3 : u ^ 2 * exp u < (exp u - 1) ^ 2 := by
    rw [h2]
    gcongr ?_ * _
    linarith [sq_lt_sq.2 hs]
  have h4 := exp_sub_one_ne_zero hu
  have h5 : (exp u - 1)⁻¹ + (exp u - 1)⁻¹ ^ 2 = exp u / (exp u - 1) ^ 2 := by
    field_simp
    ring
  rw [h5, sub_neg_eq_add, neg_add_lt_iff_lt_add, add_zero, div_lt_iff₀ (by positivity),
    inv_mul_eq_div, lt_div_iff₀ (by positivity), mul_comm]
  exact h3

/-- The function `1/u - 1/(e^u - 1)`, extended by its limit `1/2` at `u = 0`, is strictly decreasing
on `ℝ`. -/
theorem strictAnti_update_one_div_sub_one_div_exp_sub_one :
    StrictAnti (Function.update (fun u => 1 / u - 1 / (exp u - 1)) 0 (1 / 2)) := by
  have hd {u : ℝ} (hu : u ≠ 0) : ∃ d < 0,
      HasDerivAt (Function.update (fun u => 1 / u - 1 / (exp u - 1)) 0 (1 / 2)) d u := by
    obtain ⟨d, hd, h⟩ := exists_neg_hasDerivAt_one_div_sub_one_div_exp_sub_one hu
    exact ⟨d, hd, h.congr_of_eventuallyEq ((Function.update_eventuallyEq _ _ _).filter_mono
      (le_principal_iff.2 (isOpen_compl_singleton.mem_nhds hu)))⟩
  have hc : Continuous (Function.update (fun u => 1 / u - 1 / (exp u - 1)) 0 (1 / 2)) := by
    refine continuous_iff_continuousAt.2 fun u => ?_
    rcases eq_or_ne u 0 with rfl | hu
    · exact continuousAt_update_same.2 tendsto_one_div_sub_one_div_exp_sub_one_nhdsNE_zero
    · obtain ⟨d, -, h⟩ := hd hu
      exact h.continuousAt
  refine StrictAntiOn.Iic_union_Ici (a := 0)
    (strictAntiOn_of_deriv_neg (convex_Iic 0) hc.continuousOn fun u hu => ?_)
    (strictAntiOn_of_deriv_neg (convex_Ici 0) hc.continuousOn fun u hu => ?_)
  · obtain ⟨d, hd, h⟩ := hd (ne_of_lt (by simpa using hu))
    rwa [h.deriv]
  · obtain ⟨d, hd, h⟩ := hd (ne_of_gt (by simpa using hu))
    rwa [h.deriv]

/-- `1/u - 1/(e^u - 1)` is strictly decreasing in `u ≠ 0`. -/
theorem strictAntiOn_one_div_sub_one_div_exp_sub_one :
    StrictAntiOn (fun u => 1 / u - 1 / (exp u - 1)) {0}ᶜ :=
  (strictAnti_update_one_div_sub_one_div_exp_sub_one.strictAntiOn _).congr
    fun _ hu => Function.update_of_ne hu _ _

end Real
