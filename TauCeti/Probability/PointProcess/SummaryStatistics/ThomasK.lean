/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Geometric
import TauCeti.Topology.Order.Monotone.Basic

/-!
# The K-function of the planar Thomas process

The Thomas process is the cluster process whose cluster centres form a Poisson process of intensity
`κ` and whose clusters are Poisson numbers of points with isotropic normal displacements of standard
deviation `σ`. In the plane its pair correlation function is
`g(r) = 1 + exp(-r²/(4σ²)) / (κ 4πσ²)`, and Ripley's K-function, the integral of `2πt g(t)` over
`[0, r]`, is `K(r) = π r² + (1 - exp(-r²/(4σ²)))/κ`.

This file defines the function `K` by this formula, proves that it is the integral above, and shows
that for `κ, σ ≠ 0` its values at two distances `r₁, r₂ ≠ 0` with `r₁² ≠ r₂²` determine `κ` and
`σ²`; moreover, convergence of these two values implies convergence of `κ` and `σ²`.
The connection of the formula with a point process is not treated here.

## Main definitions

* `TauCeti.thomasK κ σ r`: the function `π r² + (1 - exp(-r²/(4σ²)))/κ`.

## Main statements

* `TauCeti.hasDerivAt_thomasK`, `TauCeti.integral_eq_thomasK`: `thomasK κ σ r` is the integral of
  `2πt (1 + exp(-t²/(4σ²)) / (κ 4πσ²))` over `[0, r]`.
* `TauCeti.tendsto_thomasK_sub_atTop`: for `σ ≠ 0`, `K(r) - π r²` tends to `1/κ` as `r → ∞`.
* `TauCeti.thomasK_nonneg`: `thomasK κ σ r` is nonnegative for `0 ≤ κ`.
* `TauCeti.tendsto_and_tendsto_sq_of_tendsto_thomasK`: for `κ₀, σ₀ ≠ 0`, convergence of the values
  of `thomasK (κ i) (σ i)` at two distances `r₁, r₂ ≠ 0` with `r₁² ≠ r₂²` to those of
  `thomasK κ₀ σ₀` implies that `κ i → κ₀` and `(σ i)² → σ₀²`.
* `TauCeti.eq_and_sq_eq_of_thomasK_eq`: for `κ, σ ≠ 0`, the values of `thomasK κ σ` at two such
  distances determine `κ` and `σ²`.
* `TauCeti.eq_and_sq_eq_of_frequently_thomasK_eq`: for `κ, σ ≠ 0`, the values of `thomasK κ σ` on a
  set with an accumulation point determine `κ` and `σ²`.
* `TauCeti.thomasK_injOn`: for `κ, σ ≠ 0` and `t₀ < t₁`, the values on `[t₀, t₁]` determine `κ` and
  `σ²`.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, Example 5.3 and (5.10).
-/

public section

open Filter Real Set
open scoped Topology

namespace TauCeti

/-- Ripley's K-function `π r² + (1 - exp(-r²/(4σ²)))/κ` of the planar Thomas process with centre
intensity `κ` and displacement standard deviation `σ`. For `κ = 0` or `σ = 0` it is the Poisson
value `π r²`, by the convention `x / 0 = 0`. -/
noncomputable def thomasK (κ σ r : ℝ) : ℝ :=
  π * r ^ 2 + (1 - exp (-r ^ 2 / (4 * σ ^ 2))) / κ

/-- The formula that defines `thomasK`. -/
theorem thomasK_def (κ σ r : ℝ) :
    thomasK κ σ r = π * r ^ 2 + (1 - exp (-r ^ 2 / (4 * σ ^ 2))) / κ := (rfl)

/-- The K-function vanishes at distance `0`. -/
@[simp]
theorem thomasK_zero_right (κ σ : ℝ) : thomasK κ σ 0 = 0 := by simp [thomasK_def]

/-- For `κ = 0` the formula gives the Poisson value, by the convention `x / 0 = 0`. -/
@[simp]
theorem thomasK_zero_left (σ r : ℝ) : thomasK 0 σ r = π * r ^ 2 := by simp [thomasK_def]

/-- For `σ = 0` the formula gives the Poisson value, by the convention `x / 0 = 0`. -/
@[simp]
theorem thomasK_zero_middle (κ r : ℝ) : thomasK κ 0 r = π * r ^ 2 := by simp [thomasK_def]

/-- The K-function is nonnegative for `0 ≤ κ`. -/
theorem thomasK_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (σ r : ℝ) : 0 ≤ thomasK κ σ r := by
  have h : exp (-r ^ 2 / (4 * σ ^ 2)) ≤ 1 :=
    exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg r)) (by positivity))
  rw [thomasK_def]
  exact add_nonneg (by positivity) (div_nonneg (sub_nonneg.2 h) hκ)

/-- The derivative of the K-function at `r` is `2πr` times the pair correlation function
`1 + exp(-r²/(4σ²)) / (κ 4πσ²)`. -/
theorem hasDerivAt_thomasK (κ σ r : ℝ) :
    HasDerivAt (thomasK κ σ)
      (2 * π * r * (1 + exp (-r ^ 2 / (4 * σ ^ 2)) / (κ * (4 * π * σ ^ 2)))) r := by
  have h := ((hasDerivAt_pow 2 r).const_mul π).add
    ((((hasDerivAt_pow 2 r).neg.div_const (4 * σ ^ 2)).exp.const_sub 1).div_const κ)
  refine (h.congr_of_eventuallyEq (.of_forall fun r ↦ thomasK_def κ σ r)).congr_deriv ?_
  rcases eq_or_ne κ 0 with rfl | hκ
  · simp
    ring
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp
    ring
  simp only [Pi.neg_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp

/-- The K-function is the integral over `[0, r]` of `2πt` times the pair correlation function
`1 + exp(-t²/(4σ²)) / (κ 4πσ²)`. -/
theorem integral_eq_thomasK (κ σ r : ℝ) :
    ∫ t in 0..r, 2 * π * t * (1 + exp (-t ^ 2 / (4 * σ ^ 2)) / (κ * (4 * π * σ ^ 2))) =
      thomasK κ σ r := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_thomasK κ σ t)
    (Continuous.intervalIntegrable (by fun_prop) _ _), thomasK_zero_right, sub_zero]

/-- For `σ ≠ 0`, the excess of the K-function over the Poisson value `π r²` tends to `1/κ` as
`r → ∞`. -/
theorem tendsto_thomasK_sub_atTop (κ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    Tendsto (fun r ↦ thomasK κ σ r - π * r ^ 2) atTop (𝓝 (1 / κ)) := by
  have h : Tendsto (fun r : ℝ ↦ exp (-r ^ 2 / (4 * σ ^ 2))) atTop (𝓝 0) := by
    refine tendsto_exp_atBot.comp (Tendsto.atBot_div_const (by positivity) ?_)
    exact tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero)
  simpa [thomasK_def] using (h.const_sub 1).div_const κ

/-- The K-function tends to the Poisson value `π r²` as the intensity `κ` of the cluster centres
tends to `∞`. -/
theorem tendsto_thomasK_atTop (σ r : ℝ) :
    Tendsto (fun κ ↦ thomasK κ σ r) atTop (𝓝 (π * r ^ 2)) := by
  simpa [thomasK_def] using (tendsto_id.const_div_atTop
    (1 - exp (-r ^ 2 / (4 * σ ^ 2)))).const_add (π * r ^ 2)

/-- The K-function is real analytic in the distance. -/
theorem analyticOnNhd_thomasK (κ σ : ℝ) : AnalyticOnNhd ℝ (thomasK κ σ) univ := fun r _ ↦ by
  simp only [funext (thomasK_def κ σ), div_eq_mul_inv]
  fun_prop

/-- **Two values of the K-function determine the parameters continuously**: for `κ₀, σ₀ ≠ 0`
and two distances `r₁, r₂ ≠ 0` with `r₁² ≠ r₂²`, if the values of `thomasK (κ i) (σ i)` at `r₁` and
`r₂` tend to those of `thomasK κ₀ σ₀`, then `κ i` tends to `κ₀` and `(σ i)²` tends to `σ₀²`. -/
theorem tendsto_and_tendsto_sq_of_tendsto_thomasK {ι : Type*} {l : Filter ι} {κ σ : ι → ℝ}
    {κ₀ σ₀ r₁ r₂ : ℝ} (hκ₀ : κ₀ ≠ 0) (hσ₀ : σ₀ ≠ 0) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (hr : r₁ ^ 2 ≠ r₂ ^ 2)
    (h₁ : Tendsto (fun i ↦ thomasK (κ i) (σ i) r₁) l (𝓝 (thomasK κ₀ σ₀ r₁)))
    (h₂ : Tendsto (fun i ↦ thomasK (κ i) (σ i) r₂) l (𝓝 (thomasK κ₀ σ₀ r₂))) :
    Tendsto κ l (𝓝 κ₀) ∧ Tendsto (fun i ↦ σ i ^ 2) l (𝓝 (σ₀ ^ 2)) := by
  wlog hlt : r₁ ^ 2 < r₂ ^ 2 generalizing r₁ r₂
  · exact this hr₂ hr₁ hr.symm h₂ h₁ (lt_of_le_of_ne (not_lt.1 hlt) hr.symm)
  -- in terms of `x s = exp(-r₁²/(4s²))` the excesses over the Poisson value are `(1 - x)/κ` and
  -- `(1 - x ^ p)/κ` with `p = r₂²/r₁² > 1`
  set p := r₂ ^ 2 / r₁ ^ 2
  have hp : 1 < p := (one_lt_div (by positivity)).2 hlt
  set x : ℝ → ℝ := fun s ↦ exp (-r₁ ^ 2 / (4 * s ^ 2)) with hx
  have hxp : ∀ s, exp (-r₂ ^ 2 / (4 * s ^ 2)) = x s ^ p := fun s ↦ by
    rw [hx, ← exp_mul]
    congr 1
    simp only [p]
    field_simp
  have hK : ∀ k s r, (1 - exp (-r ^ 2 / (4 * s ^ 2))) / k = thomasK k s r - π * r ^ 2 :=
    fun k s r ↦ by rw [thomasK_def, add_sub_cancel_left]
  have hx1 : ∀ {s}, s ≠ 0 → x s ∈ Ico 0 1 := fun {s} hs ↦
    ⟨(exp_pos _).le, exp_lt_one_iff.2
      (div_neg_of_neg_of_pos (neg_lt_zero.2 (by positivity)) (by positivity))⟩
  have he₁ : Tendsto (fun i ↦ (1 - x (σ i)) / κ i) l (𝓝 ((1 - x σ₀) / κ₀)) := by
    simp only [hx, hK]
    exact h₁.sub_const _
  have he₂ : Tendsto (fun i ↦ (1 - x (σ i) ^ p) / κ i) l (𝓝 ((1 - x σ₀ ^ p) / κ₀)) := by
    simp only [← hxp, hK]
    exact h₂.sub_const _
  have h0 : (1 - x σ₀) / κ₀ ≠ 0 := div_ne_zero (sub_pos.2 (hx1 hσ₀).2).ne' hκ₀
  have hev : ∀ᶠ i in l, 1 - x (σ i) ≠ 0 ∧ κ i ≠ 0 :=
    (he₁.eventually_ne h0).mono fun i hi ↦ div_ne_zero_iff.1 hi
  -- the quotient of the excesses is a strictly increasing function of `x ∈ [0, 1)`
  have hmono := (strictMonoOn_one_sub_rpow_div_one_sub hp).mono fun y (hy : y ∈ Ico 0 1) ↦
    ⟨hy.1, hy.2.ne⟩
  have hxlim : Tendsto (fun i ↦ x (σ i)) l (𝓝 (x σ₀)) := by
    refine hmono.tendsto_of_tendsto_apply ordConnected_Ico (hx1 hσ₀) ?_ ?_
    · exact hev.mono fun i hi ↦ hx1 fun h ↦ hi.1 (by simp [hx, h])
    · rw [← div_div_div_cancel_right₀ hκ₀]
      exact (he₂.div he₁ h0).congr' (hev.mono fun i hi ↦ div_div_div_cancel_right₀ hi.2 _ _)
  constructor
  · have hlim := (hxlim.const_sub 1).div he₁ h0
    rw [div_div_cancel₀ (sub_pos.2 (hx1 hσ₀).2).ne'] at hlim
    exact hlim.congr' (hev.mono fun i hi ↦ div_div_cancel₀ hi.1)
  · have hσ : ∀ s, -r₁ ^ 2 / (4 * log (x s)) = s ^ 2 := fun s ↦ by
      rw [hx, log_exp]
      field_simp
    have hlog : 4 * log (x σ₀) ≠ 0 :=
      mul_ne_zero four_ne_zero (log_neg (exp_pos _) (hx1 hσ₀).2).ne
    have hlim := (tendsto_const_nhds (x := -r₁ ^ 2)).div
      ((hxlim.log (exp_pos _).ne').const_mul 4) hlog
    rw [hσ] at hlim
    exact hlim.congr fun i ↦ hσ (σ i)

/-- **Identifiability of the Thomas K-function at two distances**: for `κ, σ ≠ 0` and two distances
`r₁, r₂ ≠ 0` with `r₁² ≠ r₂²`, if `thomasK κ σ` and `thomasK κ' σ'` agree at `r₁` and `r₂`, then
`κ = κ'` and `σ² = σ'²`. -/
theorem eq_and_sq_eq_of_thomasK_eq {κ κ' σ σ' r₁ r₂ : ℝ} (hκ : κ ≠ 0) (hσ : σ ≠ 0) (hr₁ : r₁ ≠ 0)
    (hr₂ : r₂ ≠ 0) (hr : r₁ ^ 2 ≠ r₂ ^ 2) (h₁ : thomasK κ σ r₁ = thomasK κ' σ' r₁)
    (h₂ : thomasK κ σ r₂ = thomasK κ' σ' r₂) : κ = κ' ∧ σ ^ 2 = σ' ^ 2 := by
  obtain ⟨h, h'⟩ := tendsto_and_tendsto_sq_of_tendsto_thomasK (l := (atTop : Filter ℕ))
    (κ := fun _ ↦ κ') (σ := fun _ ↦ σ') hκ hσ hr₁ hr₂ hr (h₁ ▸ tendsto_const_nhds)
    (h₂ ▸ tendsto_const_nhds)
  exact ⟨tendsto_nhds_unique h tendsto_const_nhds, tendsto_nhds_unique h' tendsto_const_nhds⟩

/-- **Identifiability of the Thomas K-function**: for `κ, σ ≠ 0`, if `thomasK κ σ` and
`thomasK κ' σ'` agree at points `r ≠ r₀` arbitrarily close to some `r₀`, then `κ = κ'` and
`σ² = σ'²`. -/
theorem eq_and_sq_eq_of_frequently_thomasK_eq {κ κ' σ σ' r₀ : ℝ} (hκ : κ ≠ 0) (hσ : σ ≠ 0)
    (h : ∃ᶠ r in 𝓝[≠] r₀, thomasK κ σ r = thomasK κ' σ' r) : κ = κ' ∧ σ ^ 2 = σ' ^ 2 := by
  have hne : ∀ a, ∀ᶠ r in 𝓝[≠] r₀, r ≠ a := fun a ↦ by
    rcases eq_or_ne r₀ a with rfl | ha
    · exact self_mem_nhdsWithin
    · exact eventually_ne_nhdsWithin ha
  obtain ⟨r₁, h₁, hr₁⟩ := (h.and_eventually (hne 0)).exists
  obtain ⟨r₂, h₂, hr₂, h21, h21'⟩ :=
    (h.and_eventually ((hne 0).and ((hne r₁).and (hne (-r₁))))).exists
  exact eq_and_sq_eq_of_thomasK_eq hκ hσ hr₁ hr₂
    (fun h ↦ (sq_eq_sq_iff_eq_or_eq_neg.1 h.symm).elim h21 h21') h₁ h₂

/-- **Identifiability of the Thomas K-function on an interval**: for `κ, σ ≠ 0` and `t₀ < t₁`, the
values of `thomasK κ σ` on `[t₀, t₁]` determine `κ` and `σ²`. -/
theorem thomasK_injOn {κ κ' σ σ' t₀ t₁ : ℝ} (hκ : κ ≠ 0) (hσ : σ ≠ 0) (ht : t₀ < t₁)
    (heq : ∀ r ∈ Icc t₀ t₁, thomasK κ σ r = thomasK κ' σ' r) : κ = κ' ∧ σ ^ 2 = σ' ^ 2 := by
  refine eq_and_sq_eq_of_frequently_thomasK_eq (r₀ := t₀) hκ hσ ?_
  have h : ∀ᶠ r in 𝓝[>] t₀, thomasK κ σ r = thomasK κ' σ' r := by
    filter_upwards [Icc_mem_nhdsGT ht] with r hr using heq r hr
  exact h.frequently.filter_mono (nhdsGT_le_nhdsNE t₀)

end TauCeti
