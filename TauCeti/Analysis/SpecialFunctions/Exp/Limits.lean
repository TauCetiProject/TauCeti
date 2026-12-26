/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Limits of the real and complex exponential

Mathlib records `Real.tendsto_exp_nhds_zero_nhds_one : exp u → 1` as `u → 0`. This file adds
the scaled form `c e^{a u} → c`, which is how a discount factor `K e^{-r τ}` approaches the
undiscounted amount `K` as the time `τ` tends to `0`, and the first-order limit
`(e^{a t} - 1) / t → a`, the difference quotient of `t ↦ e^{a t}` at zero, which identifies the
generator of an exponentially rescaled semigroup. At infinity, it records that an exponentially
decaying bound `c e^{-κ s}`, `κ > 0`, tends to zero as `s → ∞`. Consequently a two-term bound
`C (e^{-c v / u} + e^{-c √v})` with `c > 0` is below any `ε > 0` once `v ≥ L u` for a large
enough `L`, uniformly in `u` bounded below. With `u = log q` and `v = log x` this is the
relative error in Linnik's range, small once `x ≥ q ^ L`. For the complex exponential, a
function `z t = O(t²)` has `1 - Re (exp (z t)) = -Re (z t) + O(t⁴)`, so the two have the same
limit after division by `t²`.

## Main declarations

* `Real.tendsto_mul_exp_mul_nhds_zero`: `c e^{a u} → c` as `u → 0`.
* `Real.tendsto_exp_mul_abs_sub_nhds`: `e^{a |t - s|} → 1` as `t → s`.
* `Real.le_of_forall_pos_le_exp_mul`: a bound `a ≤ e^{δ c} N` for all `δ > 0` gives `a ≤ N`.
* `Real.tendsto_exp_mul_sub_one_div`: `(e^{a t} - 1) / t → a` as `t → 0`, `t ≠ 0`.
* `Real.eventually_mul_lt_and_exp_mul_sub_one_lt`: near `0`, both `a x` and `e^{b x} - 1` are
  smaller than a given `ε > 0`.
* `Real.isBigO_exp_comp_sub_one`: if `f → 0` and `f = O(g)` along a filter, then
  `e^f - 1 = O(g)`.
* `Real.tendsto_const_mul_exp_neg_mul_atTop`: `c e^{-κ s} → 0` as `s → ∞`, for `κ > 0`.
* `Real.tendsto_const_mul_exp_mul_atBot`: `c e^{κ s} → 0` as `s → -∞`, for `κ > 0`.
* `Real.exists_mul_exp_neg_div_add_exp_neg_sqrt_le`: `C (e^{-c v / u} + e^{-c √v}) ≤ ε` once
  `L u ≤ v`, uniformly in `u ≥ δ > 0`.
* `Complex.tendsto_two_mul_one_sub_re_exp_div_sq`: if `z t = O(t²)` and `-2 Re (z t) / t² → L`,
  then `2 (1 - Re (exp (z t))) / t² → L` as `t → 0`, `t ≠ 0`.
-/

public section

open Asymptotics Filter
open scoped Topology

namespace Real

/-- For all `c` and `a`, `c e^{a u}` tends to `c` as `u → 0`. -/
theorem tendsto_mul_exp_mul_nhds_zero (c a : ℝ) :
    Tendsto (fun u => c * exp (a * u)) (𝓝 0) (𝓝 c) := by
  have h : Continuous fun u => c * exp (a * u) := by fun_prop
  simpa using h.tendsto 0

/-- The exponential comparison factor `exp (a * |t - s|)` tends to one as `t` tends to `s`. -/
theorem tendsto_exp_mul_abs_sub_nhds (a s : ℝ) :
    Tendsto (fun t : ℝ ↦ exp (a * |t - s|)) (𝓝 s) (𝓝 1) := by
  have h : Continuous (fun t : ℝ ↦ exp (a * |t - s|)) := by fun_prop
  simpa only [sub_self, abs_zero, mul_zero, exp_zero] using h.tendsto s

/-- If `a ≤ e^{δ c} N` for every `δ > 0`, then `a ≤ N`: the limit `δ → 0` that removes a damping
factor such as a Gaussian `e^{δ (z - θ)²}` from a norm bound. -/
theorem le_of_forall_pos_le_exp_mul {a c N : ℝ} (h : ∀ δ > 0, a ≤ exp (δ * c) * N) : a ≤ N :=
  ge_of_tendsto
    ((tendsto_mul_exp_mul_nhds_zero N c).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_nhdsWithin_of_forall fun δ hδ =>
      (h δ hδ).trans_eq (by rw [mul_comm N, mul_comm c]))

/-- The difference quotient `(e^{a t} - 1) / t` of `t ↦ e^{a t}` at zero tends to `a` as
`t → 0` with `t ≠ 0`. -/
theorem tendsto_exp_mul_sub_one_div (a : ℝ) :
    Tendsto (fun t => (exp (a * t) - 1) / t) (𝓝[≠] 0) (𝓝 a) := by
  simpa [div_eq_inv_mul] using ((hasDerivAt_id (0 : ℝ)).const_mul a).exp.tendsto_slope_zero

/-- For `ε > 0`, both `a x` and `e^{b x} - 1` are smaller than `ε` for `x` near `0`: the choice
of a small parameter making a linear displacement bound and an exponential derivative bound
smaller than `ε`. -/
theorem eventually_mul_lt_and_exp_mul_sub_one_lt (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 0, a * x < ε ∧ exp (b * x) - 1 < ε :=
  (ContinuousAt.eventually_lt (f := fun x ↦ a * x) (by fun_prop) continuousAt_const
      (by simpa using hε)).and
    (ContinuousAt.eventually_lt (f := fun x ↦ exp (b * x) - 1) (by fun_prop) continuousAt_const
      (by simpa using hε))

/-- If `f` tends to zero and `f = O(g)` along a filter, then `e^f - 1 = O(g)`: near zero,
`e^u - 1 = O(u)` (`HasDerivAt.isBigO_sub` for `exp` at `0`). -/
theorem isBigO_exp_comp_sub_one {α F : Type*} [Norm F] {l : Filter α} {f : α → ℝ} {g : α → F}
    (hf : Tendsto f l (𝓝 0)) (hfg : f =O[l] g) : (fun x ↦ exp (f x) - 1) =O[l] g := by
  have h := (hasDerivAt_exp 0).isBigO_sub.comp_tendsto hf
  simp only [Function.comp_def, exp_zero, sub_zero] at h
  exact h.trans hfg

/-- An exponentially decaying bound `c e^{-κ s}` with `κ > 0` tends to zero as `s → ∞`. -/
theorem tendsto_const_mul_exp_neg_mul_atTop (c : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun s => c * exp (-(κ * s))) atTop (𝓝 0) := by
  simpa using (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)).const_mul c

/-- An exponentially decaying bound `c e^{κ s}` with `κ > 0` tends to zero as `s → -∞`. -/
theorem tendsto_const_mul_exp_mul_atBot (c : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun s => c * exp (κ * s)) atBot (𝓝 0) := by
  simpa using (tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hκ)).const_mul c

/-- For `c > 0`, the two-term decay `C (e^{-c v / u} + e^{-c √v})` is at most `ε > 0` once
`L u ≤ v`, for one `L` that works for every `u ≥ δ > 0`. With `u = log q` and `v = log x`, this
makes the relative error in Linnik's range small once `x ≥ q ^ L`, uniformly in the modulus `q`. -/
theorem exists_mul_exp_neg_div_add_exp_neg_sqrt_le (C : ℝ) {c δ ε : ℝ} (hc : 0 < c)
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ L, ∀ {u v : ℝ}, δ ≤ u → L * u ≤ v → C * (exp (-c * (v / u)) + exp (-c * √v)) ≤ ε := by
  have hM : 0 < max 1 C := zero_lt_one.trans_le (le_max_left ..)
  obtain ⟨D, hD⟩ := eventually_atTop.mp
    ((tendsto_const_mul_exp_neg_mul_atTop 1 hc).eventually_le_const
      (by positivity : 0 < ε / (2 * max 1 C)))
  refine ⟨max D (D ^ 2 / δ), fun {u v} hu hv ↦ ?_⟩
  have hu₀ := hδ.trans_le hu
  have hDv : D * u ≤ v := (mul_le_mul_of_nonneg_right (le_max_left ..) hu₀.le).trans hv
  have hsq : D ^ 2 ≤ v := calc
    D ^ 2 = D ^ 2 / δ * δ := (div_mul_cancel₀ _ hδ.ne').symm
    _ ≤ max D (D ^ 2 / δ) * u :=
      mul_le_mul (le_max_right ..) hu hδ.le
        ((by positivity : 0 ≤ D ^ 2 / δ).trans (le_max_right ..))
    _ ≤ v := hv
  calc
    _ ≤ max 1 C * (exp (-c * (v / u)) + exp (-c * √v)) :=
      mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
    _ ≤ max 1 C * (ε / (2 * max 1 C) + ε / (2 * max 1 C)) := by
      gcongr
      · simpa only [one_mul, neg_mul] using hD _ ((le_div_iff₀ hu₀).mpr hDv)
      · simpa only [one_mul, neg_mul] using hD _ (le_sqrt_of_sq_le hsq)
    _ = ε := by field_simp [hM.ne']; ring

end Real

namespace Complex

/-- If `z t = O(t²)` and `-2 Re (z t) / t² → L` as `t → 0` with `t ≠ 0`, then also
`2 (1 - Re (exp (z t))) / t² → L`: the two differ by at most `2 C² t²` for small `t`,
where `‖z t‖ ≤ C t² ≤ 1`, since
`|Re (exp w - 1 - w)| ≤ ‖w‖²` for `‖w‖ ≤ 1`. -/
theorem tendsto_two_mul_one_sub_re_exp_div_sq {z : ℝ → ℂ} {L : ℝ}
    (hz : z =O[𝓝[≠] 0] fun t ↦ t ^ 2)
    (hL : Tendsto (fun t ↦ 2 * -(z t).re / t ^ 2) (𝓝[≠] 0) (𝓝 L)) :
    Tendsto (fun t ↦ 2 * (1 - (cexp (z t)).re) / t ^ 2) (𝓝[≠] 0) (𝓝 L) := by
  obtain ⟨C, hC⟩ := hz.bound
  have hAB : Tendsto (fun t ↦ 2 * (1 - (cexp (z t)).re) / t ^ 2 - 2 * -(z t).re / t ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), C * t ^ 2 ≤ 1 := by
      have : Tendsto (fun t : ℝ ↦ C * t ^ 2) (𝓝 0) (𝓝 0) := by
        simpa using ((continuous_pow 2).const_mul C).tendsto (0 : ℝ)
      exact this.eventually (ge_mem_nhds one_pos)
    refine squeeze_zero_norm' ?_ (by simpa using
      (((continuous_pow 2).const_mul (2 * C ^ 2)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hsmall, hC, self_mem_nhdsWithin]
      with t ht hzt (ht0 : t ≠ 0)
    rw [Real.norm_of_nonneg (sq_nonneg t)] at hzt
    have he := norm_exp_sub_one_sub_id_le (hzt.trans ht)
    have hre := abs_re_le_norm (cexp (z t) - 1 - z t)
    simp only [sub_re, one_re] at hre
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < t ^ 2),
      div_le_iff₀ (by positivity)]
    calc |2 * (1 - (cexp (z t)).re) - 2 * -(z t).re| = 2 * |(cexp (z t)).re - 1 - (z t).re| := by
          rw [show 2 * (1 - (cexp (z t)).re) - 2 * -(z t).re =
              -(2 * ((cexp (z t)).re - 1 - (z t).re)) by ring, abs_neg, abs_mul, abs_two]
      _ ≤ 2 * (C * t ^ 2) ^ 2 := by
          gcongr
          exact hre.trans (he.trans (pow_le_pow_left₀ (norm_nonneg _) hzt 2))
      _ = 2 * C ^ 2 * t ^ 2 * t ^ 2 := by ring
  simpa using hL.add hAB

end Complex
