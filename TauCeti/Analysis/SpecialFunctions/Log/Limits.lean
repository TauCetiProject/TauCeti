/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Limits of the logarithm

The logarithmic scale of a fixed nonzero numerator divided by a variable approaching zero
tends to infinity. This supplies the diverging scale in logarithmic cutoff estimates. In the other
direction, `log (y + 1)` grows sublinearly. At `0`, the product `log x · log (1 - x)` tends to `0`;
this fixes the constant in Euler's reflection formula for the dilogarithm. Also as `t → 0+`,
the derivative `log (1 - exp (-t))` of `t ↦ Li₂(exp (-t))` tends to `-∞`.
Near `0`, a positive power `x ^ σ` beats every power of `1 + |log x|`.

## Main results

* `Real.tendsto_log_div_nhdsNE_zero`: for `δ ≠ 0`, `log (δ / ε) → ∞` as `ε → 0`, `ε ≠ 0`.
* `Real.tendsto_log_add_one_div_atTop`: `log (y + 1) / y → 0` as `y → ∞`.
* `Real.tendsto_rpow_mul_one_add_abs_log_pow_nhdsGT_zero`: `x ^ σ (1 + |log x|) ^ k → 0` as
  `x → 0+`, for `σ > 0`.
* `Real.tendsto_log_mul_log_one_sub_nhdsGT_zero`: `log x · log (1 - x) → 0` as `x → 0+`.
* `Real.tendsto_log_one_sub_exp_neg_nhdsGT_zero`: `log (1 - exp (-t)) → -∞` as `t → 0+`.
* `TauCeti.eventually_exp_mul_lt_of_tendsto_log_div`: if `log (u x) / g x → b` with `u, g > 0`,
  then `exp (a g x) < u x` eventually, for every `a < b`.

Adapted from Giada Franz’s formalization in
[ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory),
`ForTauCeti/Geometry/Manifold/Riemannian/Surface/LogCutoff/Tendsto.lean`.
-/

public section

open Filter Set Topology

namespace Real

/-- For fixed `δ ≠ 0`, the scale `log (δ / ε)` tends to infinity as `ε → 0`
through nonzero values. -/
theorem tendsto_log_div_nhdsNE_zero {δ : ℝ} (hδ : δ ≠ 0) :
    Tendsto (fun ε ↦ Real.log (δ / ε)) (𝓝[≠] 0) atTop := by
  have h := tendsto_atTop_add_const_left _ (Real.log δ)
    (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsNE_zero)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp only [Function.comp_apply, Real.log_div hδ hε]
  ring

/-- `log (y + 1) / y → 0` as `y → ∞`. -/
theorem tendsto_log_add_one_div_atTop :
    Tendsto (fun y : ℝ ↦ Real.log (y + 1) / y) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_id)
  refine h.congr fun y ↦ ?_
  simp

/-- For `σ > 0` and `k : ℕ`, `x ^ σ * (1 + |log x|) ^ k → 0` as `x → 0+`: a positive power of
`x` beats every power of the logarithm. -/
theorem tendsto_rpow_mul_one_add_abs_log_pow_nhdsGT_zero {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    Tendsto (fun x ↦ x ^ σ * (1 + |Real.log x|) ^ k) (𝓝[>] 0) (𝓝 0) := by
  set a := σ / (k + 1)
  have ha : 0 < a := by positivity
  have h1 := TauCeti.tendsto_rpow_nhdsGT_zero ha
  have h2 : Tendsto (fun x : ℝ ↦ |Real.log x| * x ^ a) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_log_mul_rpow_nhdsGT_zero ha).abs
    rw [abs_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (le_of_lt hx) a)]
  have h3 := ((h1.add h2).pow k).mul h1
  rw [add_zero, mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx : 0 ≤ x := le_of_lt hx
  have hσ' : σ = a * k + a := by simp only [a]; field_simp
  have hfac : x ^ a + |Real.log x| * x ^ a = x ^ a * (1 + |Real.log x|) := by ring
  rw [hfac, mul_pow, hσ', Real.rpow_add' hx (by positivity), Real.rpow_mul_natCast hx]
  ring

/-- `log x · log (1 - x) → 0` as `x → 0+`. This fixes the constant in Euler's reflection formula
for the dilogarithm. -/
theorem tendsto_log_mul_log_one_sub_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ log x * log (1 - x)) (𝓝[>] 0) (𝓝 0) := by
  have h := ((tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).const_mul 2).abs
  rw [mul_zero, abs_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
  have h1 : |log (1 - x)| ≤ 2 * x := by
    rw [abs_of_nonpos (log_nonpos (by linarith [hx.2]) (by linarith [hx.1]))]
    exact neg_log_one_sub_le_two_mul hx.1.le hx.2.le
  simp only [norm_mul, Real.norm_eq_abs, rpow_one, abs_mul, abs_two, abs_of_pos hx.1]
  calc |log x| * |log (1 - x)| ≤ |log x| * (2 * x) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = 2 * (|log x| * x) := by ring

/-- As `t → 0+`, `log (1 - exp (-t))` tends to `-∞`. This is the derivative of
`t ↦ Li₂(exp (-t))`, whose slope is therefore unbounded below at `t = 0`. -/
theorem tendsto_log_one_sub_exp_neg_nhdsGT_zero :
    Tendsto (fun t ↦ log (1 - exp (-t))) (𝓝[>] 0) atBot := by
  refine tendsto_log_nhdsGT_zero.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
  · have : Continuous fun t : ℝ ↦ 1 - exp (-t) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact one_sub_exp_neg_pos ht

end Real

namespace TauCeti

/-- If `|x|` tends to infinity along `l`, an eventual lower bound on `V x / log |x|`
implies the corresponding lower bound on `V x`. -/
theorem eventually_mul_log_abs_le_of_eventually_le_div_log {l : Filter ℝ} {V : ℝ → ℝ} {c : ℝ}
    (habs : Tendsto (fun x : ℝ ↦ |x|) l atTop)
    (hV : ∀ᶠ x in l, c ≤ V x / Real.log |x|) :
    ∀ᶠ x in l, c * Real.log |x| ≤ V x := by
  filter_upwards [hV, habs.eventually_gt_atTop 1] with x hx hxlarge
  exact (le_div_iff₀ (Real.log_pos hxlarge)).mp hx

/-- If `u > 0` and `g > 0` eventually and the exponential growth rate `log (u x) / g x` tends to
`b`, then `exp (a g x) < u x` eventually, for every `a < b`. -/
theorem eventually_exp_mul_lt_of_tendsto_log_div {α : Type*} {l : Filter α} {u g : α → ℝ}
    {a b : ℝ} (hu : ∀ᶠ x in l, 0 < u x) (hg : ∀ᶠ x in l, 0 < g x)
    (h : Tendsto (fun x ↦ Real.log (u x) / g x) l (𝓝 b)) (hab : a < b) :
    ∀ᶠ x in l, Real.exp (a * g x) < u x := by
  filter_upwards [hu, hg, h.eventually (lt_mem_nhds hab)] with x hux hgx hx
  rw [lt_div_iff₀ hgx] at hx
  exact (Real.lt_log_iff_exp_lt hux).1 hx

end TauCeti
