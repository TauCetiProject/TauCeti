/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Topology.Instances.EReal
import TauCeti.Data.EReal.Operations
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
Near `0`, a positive power `x ^ σ` beats every power of `1 + |log x|`, uniformly on `(0, 1]` up to
a constant of size `σ⁻ᵏ`. A quantity that stays above `log y` up to a constant tends to infinity
with `y`.

## Main results

* `Real.tendsto_log_div_nhdsNE_zero`: for `δ ≠ 0`, `log (δ / ε) → ∞` as `ε → 0`, `ε ≠ 0`.
* `Real.tendsto_log_add_one_div_atTop`: `log (y + 1) / y → 0` as `y → ∞`.
* `ENNReal.tendsto_ofReal_log_add_one_div_natCast_atTop`: the same limit along `ℕ`, in `ℝ≥0∞`.
* `Real.tendsto_pow_log_add_div_add_atTop`: more generally `log (x + a) ^ n / (x + b) → 0` as
  `x → ∞`, for all shifts `a`, `b`.
* `EReal.tendsto_coe_inv_mul_neg_mul_add`: the log error vanishes after scaling by `(n + 1)⁻¹`.
* `Real.tendsto_mul_log_add_div_atTop`: `(a * log x + b) / x → 0` as `x → ∞`, for all `a`, `b`.
* `Real.tendsto_rpow_mul_one_add_abs_log_pow_nhdsGT_zero`: `x ^ σ (1 + |log x|) ^ k → 0` as
  `x → 0+`, for `σ > 0`.
* `Real.rpow_mul_one_add_abs_log_pow_le`: the bound `x ^ σ (1 + |log x|) ^ k ≤ exp σ k! / σ ^ k`
  for `0 < x ≤ 1`.
* `Real.tendsto_log_mul_log_one_sub_nhdsGT_zero`: `log x · log (1 - x) → 0` as `x → 0+`.
* `Real.tendsto_log_one_sub_exp_neg_nhdsGT_zero`: `log (1 - exp (-t)) → -∞` as `t → 0+`.
* `Real.tendsto_atTop_of_isBoundedUnder_sub_log`: if `y → ∞` and `x - log y` is bounded below, then
  `x → ∞`.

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

/-- If `y → ∞` and `x - log y` is bounded below, for instance because it converges, then
`x → ∞`. -/
theorem tendsto_atTop_of_isBoundedUnder_sub_log {ι : Type*} {l : Filter ι} {x y : ι → ℝ}
    (hy : Tendsto y l atTop) (h : l.IsBoundedUnder (· ≥ ·) fun i ↦ x i - log (y i)) :
    Tendsto x l atTop := by
  obtain ⟨b, hb⟩ := h.eventually_ge
  simpa using tendsto_atTop_add_left_of_le' l b hb (tendsto_log_atTop.comp hy)

/-- For all shifts `a`, `b` and every `n : ℕ`, `log (x + a) ^ n / (x + b) → 0` as `x → ∞`. -/
theorem tendsto_pow_log_add_div_add_atTop (a b : ℝ) (n : ℕ) :
    Tendsto (fun x : ℝ ↦ Real.log (x + a) ^ n / (x + b)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (b - a) n one_ne_zero).comp
    (tendsto_atTop_add_const_right atTop a tendsto_id)
  refine h.congr fun x ↦ ?_
  simp only [Function.comp_apply, id, one_mul]
  ring_nf

/-- `log (y + 1) / y → 0` as `y → ∞`. -/
theorem tendsto_log_add_one_div_atTop :
    Tendsto (fun y : ℝ ↦ Real.log (y + 1) / y) atTop (𝓝 0) := by
  simpa using tendsto_pow_log_add_div_add_atTop 1 0 1

/-- For all real `a` and `b`, `(a * log x + b) / x → 0` as `x → ∞`. -/
theorem tendsto_mul_log_add_div_atTop (a b : ℝ) :
    Tendsto (fun x : ℝ ↦ (a * log x + b) / x) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ ↦ log x / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_add_div_add_atTop 0 0 1
  simpa [add_div, mul_div_assoc] using (hlog.const_mul a).add (tendsto_id.const_div_atTop b)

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

/-- For `0 < x ≤ 1`, `σ > 0` and `k : ℕ`, `x ^ σ * (1 + |log x|) ^ k ≤ exp σ * k! / σ ^ k`: the
convergence of `Real.tendsto_rpow_mul_one_add_abs_log_pow_nhdsGT_zero` is dominated uniformly in
`x`, by a constant that grows like `σ⁻ᵏ` as `σ → 0+`. -/
theorem rpow_mul_one_add_abs_log_pow_le {x σ : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hσ : 0 < σ)
    (k : ℕ) : x ^ σ * (1 + |log x|) ^ k ≤ exp σ * k.factorial / σ ^ k := by
  -- Apply `y ^ k / k! ≤ exp y` at `y = σ (1 + |log x|)`, where `x ^ σ = exp (-σ |log x|)`.
  have hL : |log x| = -log x := abs_of_nonpos (log_nonpos hx.le hx1)
  have h := pow_div_factorial_le_exp (x := σ * (1 + |log x|)) (by positivity) k
  rw [div_le_iff₀ (by positivity), mul_pow, hL, mul_add, mul_one, exp_add] at h
  rw [hL, rpow_def_of_pos hx, le_div_iff₀ (by positivity)]
  calc exp (log x * σ) * (1 + -log x) ^ k * σ ^ k =
        exp (log x * σ) * (σ ^ k * (1 + -log x) ^ k) := by ring
    _ ≤ exp (log x * σ) * (exp σ * exp (σ * -log x) * k.factorial) := by gcongr
    _ = exp σ * k.factorial * exp (log x * σ + σ * -log x) := by rw [exp_add]; ring
    _ = exp σ * k.factorial := by
      rw [show log x * σ + σ * -log x = 0 by ring, exp_zero, mul_one]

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

namespace EReal

open scoped NNReal

/-- Dividing a linear term with a logarithmic error by the sample size gives the linear
coefficient in the limit, even when it is infinite. -/
theorem tendsto_coe_inv_mul_neg_mul_add (I : EReal) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) *
      (-(((n + 1 : ℕ) : ℝ) : EReal) * I + ((c * Real.log (n + 2) : ℝ) : EReal))) atTop
        (𝓝 (-I)) := by
  have heq (n : ℕ) : (((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) *
      (-(((n + 1 : ℕ) : ℝ) : EReal) * I + ((c * Real.log (n + 2) : ℝ) : EReal)) =
      -I + ((((n + 1 : ℕ) : ℝ)⁻¹ * (c * Real.log (n + 2)) : ℝ) : EReal) := by
    rw [EReal.left_distrib_of_nonneg_of_ne_top (by positivity) (EReal.coe_ne_top _),
      NNReal.coe_inv, NNReal.coe_natCast, EReal.neg_mul, mul_neg,
      EReal.coe_inv_mul_cancel_left (by positivity), ← EReal.coe_mul]
  simp_rw [heq]
  have hlog : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * (c * Real.log (n + 2))) atTop (𝓝 0) := by
    simpa [Function.comp_def, div_eq_inv_mul, mul_left_comm] using
      ((Real.tendsto_pow_log_add_div_add_atTop 2 1 1).comp tendsto_natCast_atTop_atTop).const_mul c
  have hadd := EReal.Tendsto.add (tendsto_const_nhds (x := -I))
    ((continuous_coe_real_ereal.tendsto 0).comp hlog) (.inr (EReal.coe_ne_bot _))
    (.inr (EReal.coe_ne_top _))
  rw [EReal.coe_zero, add_zero] at hadd
  exact hadd

end EReal

namespace ENNReal

/-- `log (n + 1) / n → 0` as `n → ∞` along `ℕ`, in `ℝ≥0∞`. -/
theorem tendsto_ofReal_log_add_one_div_natCast_atTop :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.log (n + 1)) / n) atTop (𝓝 0) := by
  have := ENNReal.tendsto_ofReal
    (Real.tendsto_log_add_one_div_atTop.comp tendsto_natCast_atTop_atTop)
  rw [ENNReal.ofReal_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Function.comp_apply, ENNReal.ofReal_div_of_pos (by exact_mod_cast hn),
    ENNReal.ofReal_natCast]

end ENNReal

namespace TauCeti

/-- If `|x|` tends to infinity along `l`, an eventual lower bound on `V x / log |x|`
implies the corresponding lower bound on `V x`. -/
theorem eventually_mul_log_abs_le_of_eventually_le_div_log {l : Filter ℝ} {V : ℝ → ℝ} {c : ℝ}
    (habs : Tendsto (fun x : ℝ ↦ |x|) l atTop)
    (hV : ∀ᶠ x in l, c ≤ V x / Real.log |x|) :
    ∀ᶠ x in l, c * Real.log |x| ≤ V x := by
  filter_upwards [hV, habs.eventually_gt_atTop 1] with x hx hxlarge
  exact (le_div_iff₀ (Real.log_pos hxlarge)).mp hx

end TauCeti
