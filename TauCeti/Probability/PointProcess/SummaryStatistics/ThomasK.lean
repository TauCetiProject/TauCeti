/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The K-function of the planar Thomas process

The Thomas process is the cluster process whose cluster centres form a Poisson process of intensity
`κ` and whose clusters are Poisson numbers of points with isotropic normal displacements of standard
deviation `σ`. In the plane its pair correlation function is
`g(r) = 1 + exp(-r²/(4σ²)) / (κ 4πσ²)`, and Ripley's K-function, the integral of `2πt g(t)` over
`[0, r]`, is `K(r) = π r² + (1 - exp(-r²/(4σ²)))/κ`.

This file defines the function `K` by this formula, proves that it is the integral above, and shows
that its values on any interval with more than one point determine `κ` and `σ²`. The connection of
the formula with a point process is not treated here.

## Main definitions

* `TauCeti.thomasK κ σ r`: the function `π r² + (1 - exp(-r²/(4σ²)))/κ`.

## Main statements

* `TauCeti.hasDerivAt_thomasK`, `TauCeti.integral_eq_thomasK`: `thomasK κ σ r` is the integral of
  `2πt (1 + exp(-t²/(4σ²)) / (κ 4πσ²))` over `[0, r]`.
* `TauCeti.tendsto_thomasK_sub_atTop`: `K(r) - π r²` tends to `1/κ` as `r → ∞`.
* `TauCeti.eq_and_sq_eq_of_frequently_thomasK_eq`: for `κ, σ ≠ 0`, the values of `thomasK κ σ` on a
  set with an accumulation point determine `κ` and `σ²`.
* `TauCeti.thomasK_injOn`: the values on an interval `[t₀, t₁]` with `t₀ < t₁` determine `κ` and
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

/-- **Identifiability of the Thomas K-function**: for `κ, σ ≠ 0`, if `thomasK κ σ` and
`thomasK κ' σ'` agree at points `r ≠ r₀` arbitrarily close to some `r₀`, then `κ = κ'` and
`σ² = σ'²`. -/
theorem eq_and_sq_eq_of_frequently_thomasK_eq {κ κ' σ σ' r₀ : ℝ} (hκ : κ ≠ 0) (hσ : σ ≠ 0)
    (h : ∃ᶠ r in 𝓝[≠] r₀, thomasK κ σ r = thomasK κ' σ' r) : κ = κ' ∧ σ ^ 2 = σ' ^ 2 := by
  have heq : ∀ r, thomasK κ σ r = thomasK κ' σ' r := congrFun
    ((analyticOnNhd_thomasK κ σ).eq_of_frequently_eq (analyticOnNhd_thomasK κ' σ') h)
  -- `thomasK κ σ` is not the Poisson value at distance `1`, so `κ'` and `σ'` are not `0` either
  have hexp : exp (-1 ^ 2 / (4 * σ ^ 2)) < 1 :=
    exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have hne : thomasK κ σ 1 ≠ π * 1 ^ 2 := by
    rw [thomasK_def, Ne, add_eq_left]
    exact div_ne_zero (sub_pos.2 hexp).ne' hκ
  have hκ' : κ' ≠ 0 := fun h0 ↦ hne (by rw [heq, h0, thomasK_zero_left])
  have hσ' : σ' ≠ 0 := fun h0 ↦ hne (by rw [heq, h0, thomasK_zero_middle])
  -- the limits at `∞` give `κ = κ'`, and then the values at `1` give `σ² = σ'²`
  have hlim := tendsto_thomasK_sub_atTop κ hσ
  simp only [heq] at hlim
  obtain rfl : κ = κ' := by
    simpa using tendsto_nhds_unique hlim (tendsto_thomasK_sub_atTop κ' hσ')
  have h1 := heq 1
  rw [thomasK_def, thomasK_def, add_right_inj, div_left_inj₀ hκ, sub_right_inj, exp_eq_exp,
    div_eq_mul_inv, div_eq_mul_inv, mul_right_inj' (by norm_num), inv_inj,
    mul_right_inj' four_ne_zero] at h1
  exact ⟨rfl, h1⟩

/-- **Identifiability of the Thomas K-function on an interval**: for `κ, σ ≠ 0` and `t₀ < t₁`, the
values of `thomasK κ σ` on `[t₀, t₁]` determine `κ` and `σ²`. -/
theorem thomasK_injOn {κ κ' σ σ' t₀ t₁ : ℝ} (hκ : κ ≠ 0) (hσ : σ ≠ 0) (ht : t₀ < t₁)
    (heq : ∀ r ∈ Icc t₀ t₁, thomasK κ σ r = thomasK κ' σ' r) : κ = κ' ∧ σ ^ 2 = σ' ^ 2 := by
  refine eq_and_sq_eq_of_frequently_thomasK_eq (r₀ := t₀) hκ hσ ?_
  have h : ∀ᶠ r in 𝓝[>] t₀, thomasK κ σ r = thomasK κ' σ' r :=
    by
    filter_upwards [Ioc_mem_nhdsGT ht] with r hr using heq r (Ioc_subset_Icc_self hr)
  exact h.frequently.filter_mono (nhdsWithin_mono _ fun r hr ↦ ne_of_gt hr)

end TauCeti
