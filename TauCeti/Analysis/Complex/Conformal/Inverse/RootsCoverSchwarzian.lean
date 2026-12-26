/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.Inverse.RootsCover
public import TauCeti.Analysis.Complex.Conformal.Schwarzian
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Schwarzian derivative of the hypergeometric inverse ratio

The inverse-cover equation
`4 (u ^ N - 1)² y'' + ((N² - 1) u ^ (N - 2) + u ^ (2N - 2)) y = 0`
has quotient `J_N = η₁ / η₂ = inverseRatio N`. A second-order equation `y'' + Q y = 0` gives its
quotient Schwarzian `2 Q`; here this yields the rational Schwarzian
`((N² - 1) u ^ (N - 2) + u ^ (2N - 2)) / (2 (u ^ N - 1)²)`.
-/

public noncomputable section

open Complex Filter Metric Set
open scoped Topology

namespace TauCeti

/-- The rational coefficient `Q` of the inverse-cover equation. -/
noncomputable def inverseCoverQ (N : ℕ) (u : ℂ) : ℂ :=
  (((N : ℂ) ^ 2 - 1) * u ^ (N - 2) + u ^ (2 * N - 2)) / (4 * (u ^ N - 1) ^ 2)

/-- The Schwarzian derivative written through the third derivative and the logarithmic derivative
of the second derivative. -/
lemma schwarzian_eq_of_deriv_ne_zero {f : ℂ → ℂ} {u : ℂ}
    (_h1 : deriv f u ≠ 0)
    (_h2 : DifferentiableAt ℂ (deriv f) u)
    (_h3 : DifferentiableAt ℂ (deriv (deriv f)) u) :
    schwarzian f u = deriv (deriv (deriv f)) u / deriv f u -
      (3 / 2 : ℂ) * (deriv (deriv f) u / deriv f u) ^ 2 := by
  rw [schwarzian_eq_div_sub_sq]
  have h2eq : iteratedDeriv 2 f u = deriv (deriv f) u := by
    rw [iteratedDeriv_eq_iterate]
    simp [Function.iterate_succ, Function.comp_apply]
  have h3eq : iteratedDeriv 3 f u = deriv (deriv (deriv f)) u := by
    rw [iteratedDeriv_eq_iterate]
    simp [Function.iterate_succ, Function.comp_apply]
  rw [h2eq, h3eq]

/-- On the unit disc where the denominator does not vanish, the derivative of `J_N = η₁ / η₂`
is `η₂⁻²`, by the Wronskian `η₁ η₂' - η₁' η₂ = -1`. -/
lemma deriv_inverseRatio_of_den_ne_zero {N : ℕ} (hN : 2 ≤ N) {u : ℂ}
    (hu : ‖u ^ N‖ < 1) (hden : inverseRatioDen N u ≠ 0) :
    deriv (inverseRatio N) u = (inverseRatioDen N u)⁻¹ ^ 2 := by
  have h₁ : AnalyticAt ℂ (inverseRatioNum N) u := analyticAt_inverseRatioNum hu
  have h₂ : AnalyticAt ℂ (inverseRatioDen N) u := analyticAt_inverseRatioDen hu
  have hev : inverseRatio N =ᶠ[𝓝 u]
      fun v => inverseRatioNum N v / inverseRatioDen N v := by
    filter_upwards [(continuous_norm.comp (continuous_pow N)).continuousAt.eventually_lt
      continuousAt_const hu] with v hv
    exact (inverseRatioNum_div_inverseRatioDen hv).symm
  have hW := inverseRatioNum_mul_deriv_inverseRatioDen_sub hN hu
  have hnum : deriv (inverseRatioNum N) u * inverseRatioDen N u -
      inverseRatioNum N u * deriv (inverseRatioDen N) u = 1 := by
    linear_combination -hW
  have hfun : (fun v => inverseRatioNum N v / inverseRatioDen N v) =
      inverseRatioNum N / inverseRatioDen N := rfl
  rw [Filter.EventuallyEq.deriv_eq hev, hfun,
    deriv_div h₁.differentiableAt h₂.differentiableAt hden, hnum, one_div]
  field_simp [hden]

/-- The previous derivative formula holds eventually near any point where `η₂ ≠ 0`. -/
lemma eventually_deriv_inverseRatio_eq_inv_sq {N : ℕ} (hN : 2 ≤ N) {u : ℂ}
    (hu : ‖u ^ N‖ < 1) (hden : inverseRatioDen N u ≠ 0) :
    ∀ᶠ v in 𝓝 u, deriv (inverseRatio N) v = (inverseRatioDen N v)⁻¹ ^ 2 := by
  have hball : ∀ᶠ v in 𝓝 u, ‖v ^ N‖ < 1 :=
    (continuous_norm.comp (continuous_pow N)).continuousAt.eventually_lt continuousAt_const hu
  have hne : ∀ᶠ v in 𝓝 u, inverseRatioDen N v ≠ 0 := by
    have hcont : ContinuousAt (inverseRatioDen N) u :=
      (analyticAt_inverseRatioDen hu).continuousAt
    exact hcont.eventually_ne hden
  filter_upwards [hball, hne] with v hv hvne
  exact deriv_inverseRatio_of_den_ne_zero hN hv hvne

/-- The second derivative of `J_N` where `η₂ ≠ 0`. -/
lemma deriv_deriv_inverseRatio_of_den_ne_zero {N : ℕ} (hN : 2 ≤ N) {u : ℂ}
    (hu : ‖u ^ N‖ < 1) (hden : inverseRatioDen N u ≠ 0) :
    deriv (deriv (inverseRatio N)) u =
      -2 * (inverseRatioDen N u)⁻¹ ^ 3 * deriv (inverseRatioDen N) u := by
  have hJ := eventually_deriv_inverseRatio_eq_inv_sq hN hu hden
  have hderiv : deriv (deriv (inverseRatio N)) u =
      deriv (fun v => (inverseRatioDen N v)⁻¹ ^ 2) u :=
    Filter.EventuallyEq.deriv_eq hJ
  rw [hderiv]
  have h₂ : AnalyticAt ℂ (inverseRatioDen N) u := analyticAt_inverseRatioDen hu
  have hη : HasDerivAt (inverseRatioDen N) (deriv (inverseRatioDen N) u) u :=
    h₂.differentiableAt.hasDerivAt
  have hinv : HasDerivAt (fun v => (inverseRatioDen N v)⁻¹)
      (-(deriv (inverseRatioDen N) u) / (inverseRatioDen N u) ^ 2) u :=
    hη.inv hden
  have hsq := _root_.HasDerivAt.pow hinv 2
  have hfun : (fun v => (inverseRatioDen N v)⁻¹ ^ 2) =
      ((fun v => (inverseRatioDen N v)⁻¹) ^ 2) := by
    funext v
    simp [Pi.pow_apply]
  rw [hfun, hsq.deriv]
  norm_num
  field_simp [hden]

/-- The third derivative of `J_N` where `η₂ ≠ 0`, in terms of `η₂`, `η₂'` and `η₂''`. -/
lemma deriv_deriv_deriv_inverseRatio_of_den_ne_zero {N : ℕ} (hN : 2 ≤ N) {u : ℂ}
    (hu : ‖u ^ N‖ < 1) (hden : inverseRatioDen N u ≠ 0) :
    deriv (deriv (deriv (inverseRatio N))) u =
      6 * (inverseRatioDen N u)⁻¹ ^ 4 * deriv (inverseRatioDen N) u ^ 2 -
        2 * (inverseRatioDen N u)⁻¹ ^ 3 * deriv (deriv (inverseRatioDen N)) u := by
  have hball : ∀ᶠ v in 𝓝 u, ‖v ^ N‖ < 1 :=
    (continuous_norm.comp (continuous_pow N)).continuousAt.eventually_lt continuousAt_const hu
  have hne : ∀ᶠ v in 𝓝 u, inverseRatioDen N v ≠ 0 := by
    have hcont : ContinuousAt (inverseRatioDen N) u :=
      (analyticAt_inverseRatioDen hu).continuousAt
    exact hcont.eventually_ne hden
  have h2 : ∀ᶠ v in 𝓝 u, deriv (deriv (inverseRatio N)) v =
      -2 * (inverseRatioDen N v)⁻¹ ^ 3 * deriv (inverseRatioDen N) v := by
    filter_upwards [hball, hne] with v hv hvne
    exact deriv_deriv_inverseRatio_of_den_ne_zero hN hv hvne
  have hderiv : deriv (deriv (deriv (inverseRatio N))) u =
      deriv (fun v => -2 * (inverseRatioDen N v)⁻¹ ^ 3 * deriv (inverseRatioDen N) v) u :=
    Filter.EventuallyEq.deriv_eq h2
  rw [hderiv]
  have h₂ : AnalyticAt ℂ (inverseRatioDen N) u := analyticAt_inverseRatioDen hu
  have hη : HasDerivAt (inverseRatioDen N) (deriv (inverseRatioDen N) u) u :=
    h₂.differentiableAt.hasDerivAt
  have hη' : HasDerivAt (deriv (inverseRatioDen N))
      (deriv (deriv (inverseRatioDen N)) u) u :=
    h₂.deriv.differentiableAt.hasDerivAt
  have hinv : HasDerivAt (fun v => (inverseRatioDen N v)⁻¹)
      (-(deriv (inverseRatioDen N) u) / (inverseRatioDen N u) ^ 2) u :=
    hη.inv hden
  have hcube := _root_.HasDerivAt.pow hinv 3
  have hprod := (_root_.HasDerivAt.const_mul (-2) hcube).mul hη'
  have hfun : (fun v => -2 * (inverseRatioDen N v)⁻¹ ^ 3 *
        deriv (inverseRatioDen N) v) =
      ((fun y => -2 * ((fun v => (inverseRatioDen N v)⁻¹) ^ 3) y) *
        deriv (inverseRatioDen N)) := by
    funext v
    simp [Pi.pow_apply, Pi.mul_apply, mul_assoc]
  rw [hfun, hprod.deriv]
  norm_num
  field_simp [hden]
  ring

/-- **The Schwarzian derivative of the hypergeometric inverse ratio.** On the unit disc, away
from zeros of the denominator `η₂`, the Schwarzian of `J_N = inverseRatio N` is
`((N² - 1) u ^ (N - 2) + u ^ (2N - 2)) / (2 (u ^ N - 1)²)`. -/
theorem schwarzian_inverseRatio_of_den_ne_zero {N : ℕ} (hN : 2 ≤ N) {u : ℂ}
    (hu : ‖u ^ N‖ < 1) (hden : inverseRatioDen N u ≠ 0) :
    schwarzian (inverseRatio N) u =
      (((N : ℂ) ^ 2 - 1) * u ^ (N - 2) + u ^ (2 * N - 2)) /
        (2 * (u ^ N - 1) ^ 2) := by
  have h₂ : AnalyticAt ℂ (inverseRatioDen N) u := analyticAt_inverseRatioDen hu
  have hJ1 := deriv_inverseRatio_of_den_ne_zero hN hu hden
  have hJ2 := deriv_deriv_inverseRatio_of_den_ne_zero hN hu hden
  have hJ3 := deriv_deriv_deriv_inverseRatio_of_den_ne_zero hN hu hden
  have hJev := eventually_deriv_inverseRatio_eq_inv_sq hN hu hden
  have hg_diff : DifferentiableAt ℂ
      (fun v => (inverseRatioDen N v)⁻¹ ^ 2) u :=
    (h₂.differentiableAt.inv hden).pow 2
  have h_diff1 : DifferentiableAt ℂ (deriv (inverseRatio N)) u :=
    (Filter.EventuallyEq.differentiableAt_iff hJev).mpr hg_diff
  have hball : ∀ᶠ v in 𝓝 u, ‖v ^ N‖ < 1 :=
    (continuous_norm.comp (continuous_pow N)).continuousAt.eventually_lt continuousAt_const hu
  have hne : ∀ᶠ v in 𝓝 u, inverseRatioDen N v ≠ 0 :=
    h₂.continuousAt.eventually_ne hden
  have h2ev : ∀ᶠ v in 𝓝 u, deriv (deriv (inverseRatio N)) v =
      -2 * (inverseRatioDen N v)⁻¹ ^ 3 * deriv (inverseRatioDen N) v := by
    filter_upwards [hball, hne] with v hv hvne
    exact deriv_deriv_inverseRatio_of_den_ne_zero hN hv hvne
  have hh_diff : DifferentiableAt ℂ
      (fun v => -2 * (inverseRatioDen N v)⁻¹ ^ 3 * deriv (inverseRatioDen N) v) u :=
    ((h₂.differentiableAt.inv hden).pow 3 |>.const_mul (-2)).mul h₂.deriv.differentiableAt
  have h_diff2 : DifferentiableAt ℂ (deriv (deriv (inverseRatio N))) u :=
    (Filter.EventuallyEq.differentiableAt_iff h2ev).mpr hh_diff
  have ht_ne : inverseRatioDen N u ≠ 0 := hden
  have hd_ne : deriv (inverseRatio N) u ≠ 0 := by
    rw [hJ1]
    exact pow_ne_zero 2 (inv_ne_zero ht_ne)
  set t : ℂ := inverseRatioDen N u
  set t' : ℂ := deriv (inverseRatioDen N) u
  set t'' : ℂ := deriv (deriv (inverseRatioDen N)) u
  have hJ1' : deriv (inverseRatio N) u = t⁻¹ ^ 2 := by simpa [t] using hJ1
  have hJ2' : deriv (deriv (inverseRatio N)) u = -2 * t⁻¹ ^ 3 * t' := by
    simpa [t, t'] using hJ2
  have hJ3' : deriv (deriv (deriv (inverseRatio N))) u =
      6 * t⁻¹ ^ 4 * t' ^ 2 - 2 * t⁻¹ ^ 3 * t'' := by
    simpa [t, t', t''] using hJ3
  have hODE : 4 * (u ^ N - 1) ^ 2 * t'' +
      (((N : ℂ) ^ 2 - 1) * u ^ (N - 2) + u ^ (2 * N - 2)) * t = 0 := by
    simpa [t, t''] using inverseRatioDen_inverseCoverEquation hN hu
  have huN : u ^ N - 1 ≠ 0 := by
    intro h
    have h1 : u ^ N = 1 := sub_eq_zero.mp h
    rw [h1, norm_one] at hu
    exact lt_irrefl 1 hu
  have hfac : 4 * (u ^ N - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 huN)
  have ht'' : t'' = -((((N : ℂ) ^ 2 - 1) * u ^ (N - 2) + u ^ (2 * N - 2)) * t) /
      (4 * (u ^ N - 1) ^ 2) := by
    field_simp [hfac] at hODE ⊢
    linear_combination hODE
  have ht_ne' : t ≠ 0 := by simpa [t] using ht_ne
  rw [schwarzian_eq_of_deriv_ne_zero hd_ne h_diff1 h_diff2, hJ3', hJ2', hJ1', ht'']
  field_simp [ht_ne', hfac]
  ring

/-- The inverse-ratio Schwarzian in the named `roots_inverse_schwarzian` form. -/
theorem roots_inverse_schwarzian {N : ℕ} (hN : 2 ≤ N) {u : ℂ}
    (hu : ‖u ^ N‖ < 1) (hden : inverseRatioDen N u ≠ 0) :
    schwarzian (inverseRatio N) u =
      (((N : ℂ) ^ 2 - 1) * u ^ (N - 2) + u ^ (2 * N - 2)) /
        (2 * (u ^ N - 1) ^ 2) :=
  schwarzian_inverseRatio_of_den_ne_zero hN hu hden

/-- At the origin the formula specializes to `3 / 2` for `N = 2` and to `0` for `N ≥ 3`. -/
theorem schwarzian_inverseRatio_zero {N : ℕ} (hN : 2 ≤ N) :
    schwarzian (inverseRatio N) 0 = (if N = 2 then (3 / 2 : ℂ) else 0) := by
  have hden : inverseRatioDen N 0 ≠ 0 := by
    rw [inverseRatioDen_zero (by omega)]
    norm_num
  have hN0 : N ≠ 0 := by omega
  have hu : ‖(0 : ℂ) ^ N‖ < 1 := by
    rw [zero_pow hN0]
    simp
  rw [schwarzian_inverseRatio_of_den_ne_zero hN hu hden]
  split_ifs with h
  · subst h
    norm_num
  · have h3 : 3 ≤ N := by omega
    have h1 : (0 : ℂ) ^ (N - 2) = 0 := zero_pow (by omega)
    have h2 : (0 : ℂ) ^ (2 * N - 2) = 0 := zero_pow (by omega)
    simp [h1, h2, zero_pow hN0]

end TauCeti
