/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Group.Order

/-!
# Limits of the real exponential

Mathlib records `Real.tendsto_exp_nhds_zero_nhds_one : exp u → 1` as `u → 0`. This file adds
the scaled form `c e^{a u} → c`, which is how a discount factor `K e^{-r τ}` approaches the
undiscounted amount `K` as the time `τ` tends to `0`, and the first-order limit
`(e^{a t} - 1) / t → a`, the difference quotient of `t ↦ e^{a t}` at zero, which identifies the
generator of an exponentially rescaled semigroup. At infinity, it records that an exponentially
decaying bound `c e^{-κ s}`, `κ > 0`, tends to zero as `s → ∞`. Consequently a two-term bound
`C (e^{-c v / u} + e^{-c √v})` with `c > 0` is below any `ε > 0` once `v ≥ L u` for a large
enough `L`, uniformly in `u` bounded below. With `u = log q` and `v = log x` this is the
relative error in Linnik's range, small once `x ≥ q ^ L`.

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

/-- The substitution `x = exp (-1/y)` parametrizes approach to `1` from below. -/
theorem map_exp_neg_inv_atTop :
    map (fun y : ℝ ↦ exp (-y⁻¹)) atTop = 𝓝[<] 1 := by
  have hp : exp ⁻¹' Set.Iio 1 = Set.Iio 0 := Set.ext fun _ ↦ exp_lt_one_iff
  have h := isOpenEmbedding_exp.map_nhdsWithin_preimage_eq (Set.Iio 1) 0
  rw [hp, exp_zero] at h
  change map (exp ∘ Neg.neg ∘ Inv.inv) (atTop : Filter ℝ) = _
  rw [← map_map, ← map_map, Filter.map_inv, inv_atTop₀, Filter.map_neg,
    Filter.neg_nhdsGT, neg_zero, h]

/-- At infinity, `1 / (1 - exp (-1/y))` grows like `y`. -/
theorem tendsto_inv_one_sub_exp_neg_inv_div_atTop :
    Tendsto (fun y ↦ (1 - exp (-y⁻¹))⁻¹ / y) atTop (𝓝 1) := by
  have hd := ((tendsto_exp_mul_sub_one_div (-1)).comp
    (tendsto_inv_atTop_nhdsGT_zero.mono_right (nhdsGT_le_nhdsNE 0))).neg.inv₀ (by norm_num)
  simpa only [Function.comp_apply, neg_one_mul, neg_div', neg_sub, inv_div', neg_neg,
    inv_inv, inv_one] using hd

end Real
