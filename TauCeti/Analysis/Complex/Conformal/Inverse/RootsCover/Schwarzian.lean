/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.Inverse.RootsCover.Basic
public import TauCeti.Analysis.ODE.Complex.Schwarzian

/-!
# Schwarzian derivative of the hypergeometric inverse ratio

The inverse-cover equation
`4 (u ^ N - 1)² y'' + ((N² - 1) u ^ (N - 2) + u ^ (2N - 2)) y = 0`
has quotient `J_N = η₁ / η₂ = inverseRatio N`.  Dividing by `4 (u ^ N - 1)²` puts it in the
normalized form `y'' + inverseCoverQ N u * y = 0`; the Schwarzian of a quotient of solutions of
such an equation is `2 * inverseCoverQ N u`, which gives the rational formula
`((N² - 1) u ^ (N - 2) + u ^ (2N - 2)) / (2 (u ^ N - 1)²)`.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), Lemma 5.1.8 and equation (5.1.11), pp. 669–671;
  Lemma 5.1.16 and its proof, pp. 671–672.
-/

public noncomputable section

open Complex Filter Metric Set TopologicalSpace
open scoped Topology

namespace TauCeti

/-- The rational coefficient `Q` of the normalized inverse-cover equation
`y'' + Q y = 0`, obtained by dividing the inverse-cover equation
`4 (u ^ N - 1)² y'' + ((N² - 1) u ^ (N - 2) + u ^ (2N - 2)) y = 0` by `4 (u ^ N - 1)²`. -/
noncomputable def inverseCoverQ (N : ℕ) (u : ℂ) : ℂ :=
  (((N : ℂ) ^ 2 - 1) * u ^ (N - 2) + u ^ (2 * N - 2)) / (4 * (u ^ N - 1) ^ 2)

/-- The defining formula of `inverseCoverQ`. -/
theorem inverseCoverQ_def (N : ℕ) (u : ℂ) :
    inverseCoverQ N u =
      (((N : ℂ) ^ 2 - 1) * u ^ (N - 2) + u ^ (2 * N - 2)) / (4 * (u ^ N - 1) ^ 2) :=
  (rfl)

/-- The open unit disc `{u | ‖u ^ N‖ < 1}` on which the inverse-ratio series converge. -/
private def inverseRatioDomain (N : ℕ) : Opens ℂ :=
  ⟨{u : ℂ | ‖u ^ N‖ < 1},
    isOpen_lt (continuous_norm.comp (continuous_pow N)) continuous_const⟩

private theorem one_sub_pow_ne_zero_of_norm_lt_one {N : ℕ} {u : ℂ} (hu : ‖u ^ N‖ < 1) :
    u ^ N - 1 ≠ 0 := by
  intro h
  have h1 : u ^ N = 1 := sub_eq_zero.mp h
  rw [h1, norm_one] at hu
  exact lt_irrefl 1 hu

private theorem eventually_norm_lt_one_and_inverseRatioDen_ne_zero {N : ℕ} {u : ℂ}
    (hu : ‖u ^ N‖ < 1) (hden : inverseRatioDen N u ≠ 0) :
    ∀ᶠ v in 𝓝 u, ‖v ^ N‖ < 1 ∧ inverseRatioDen N v ≠ 0 := by
  have hball : ∀ᶠ v in 𝓝 u, ‖v ^ N‖ < 1 :=
    (continuous_norm.comp (continuous_pow N)).continuousAt.eventually_lt continuousAt_const hu
  have hne : ∀ᶠ v in 𝓝 u, inverseRatioDen N v ≠ 0 :=
    (analyticAt_inverseRatioDen hu).continuousAt.eventually_ne hden
  filter_upwards [hball, hne] with v hv hvne
  exact ⟨hv, hvne⟩

private theorem analyticAt_inverseCoverQ {N : ℕ} {u : ℂ} (hu : ‖u ^ N‖ < 1) :
    AnalyticAt ℂ (inverseCoverQ N) u := by
  have hden : 4 * (u ^ N - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (one_sub_pow_ne_zero_of_norm_lt_one hu))
  have hnum : AnalyticAt ℂ (fun w : ℂ => ((N : ℂ) ^ 2 - 1) * w ^ (N - 2) + w ^ (2 * N - 2)) u := by
    fun_prop
  have hden' : AnalyticAt ℂ (fun w : ℂ => 4 * (w ^ N - 1) ^ 2) u := by
    fun_prop
  exact hnum.div hden' hden

private theorem differentiableOn_inverseCoverQ (N : ℕ) :
    DifferentiableOn ℂ (inverseCoverQ N) (inverseRatioDomain N) := by
  intro u hu
  exact (analyticAt_inverseCoverQ hu).differentiableAt.differentiableWithinAt

private theorem deriv_deriv_add_inverseCoverQ_mul_eq_zero {N : ℕ} {u : ℂ} {y : ℂ → ℂ}
    (hfac : 4 * (u ^ N - 1) ^ 2 ≠ 0)
    (hEq : 4 * (u ^ N - 1) ^ 2 * deriv (deriv y) u +
      (((N : ℂ) ^ 2 - 1) * u ^ (N - 2) + u ^ (2 * N - 2)) * y u = 0) :
    deriv (deriv y) u + inverseCoverQ N u * y u = 0 := by
  have hNne : u ^ N - 1 ≠ 0 := by
    intro h
    apply hfac
    rw [h]
    norm_num
  have hQ : inverseCoverQ N u * (4 * (u ^ N - 1) ^ 2) =
      (((N : ℂ) ^ 2 - 1) * u ^ (N - 2) + u ^ (2 * N - 2)) := by
    rw [inverseCoverQ_def]
    field_simp [hNne]
  have hmul : (deriv (deriv y) u + inverseCoverQ N u * y u) *
      (4 * (u ^ N - 1) ^ 2) = 0 := by
    rw [add_mul]
    rw [show inverseCoverQ N u * y u * (4 * (u ^ N - 1) ^ 2) =
        inverseCoverQ N u * (4 * (u ^ N - 1) ^ 2) * y u by ring]
    rw [hQ]
    linear_combination hEq
  exact (mul_eq_zero.mp hmul).resolve_right hfac

/-- The normalized inverse-cover equation `y'' + inverseCoverQ N u * y = 0` on
`{u | ‖u ^ N‖ < 1}`. -/
private noncomputable def inverseCoverEquation (N : ℕ) :
    LinearEquation (inverseRatioDomain N) 2 where
  order_pos := two_pos
  coeff := ![HolomorphicFunctions.of (inverseRatioDomain N) (inverseCoverQ N)
      (differentiableOn_inverseCoverQ N), 0]

private theorem inverseCoverEquation_coeff_zero (N : ℕ) :
    (inverseCoverEquation N).coeff 0 =
      HolomorphicFunctions.of (inverseRatioDomain N) (inverseCoverQ N)
        (differentiableOn_inverseCoverQ N) :=
  (rfl)

private theorem inverseCoverEquation_coeff_one (N : ℕ) :
    (inverseCoverEquation N).coeff 1 = 0 :=
  (rfl)

private theorem inverseRatioNum_isSolution (hN : 2 ≤ N) :
    (inverseCoverEquation N).IsSolution (inverseRatioNum N) := by
  rw [LinearEquation.isSolution_iff_deriv_deriv]
  refine ⟨fun u hu => analyticAt_inverseRatioNum hu, fun u hu => ?_⟩
  have hEq := inverseRatioNum_inverseCoverEquation hN hu
  have hfac : 4 * (u ^ N - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (one_sub_pow_ne_zero_of_norm_lt_one hu))
  rw [inverseCoverEquation_coeff_zero, inverseCoverEquation_coeff_one,
    HolomorphicFunctions.extend_of _ hu, HolomorphicFunctions.extend_zero]
  simp only [Pi.zero_apply, zero_mul, add_zero]
  exact deriv_deriv_add_inverseCoverQ_mul_eq_zero hfac hEq

private theorem inverseRatioDen_isSolution (hN : 2 ≤ N) :
    (inverseCoverEquation N).IsSolution (inverseRatioDen N) := by
  rw [LinearEquation.isSolution_iff_deriv_deriv]
  refine ⟨fun u hu => analyticAt_inverseRatioDen hu, fun u hu => ?_⟩
  have hEq := inverseRatioDen_inverseCoverEquation hN hu
  have hfac : 4 * (u ^ N - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (one_sub_pow_ne_zero_of_norm_lt_one hu))
  rw [inverseCoverEquation_coeff_zero, inverseCoverEquation_coeff_one,
    HolomorphicFunctions.extend_of _ hu, HolomorphicFunctions.extend_zero]
  simp only [Pi.zero_apply, zero_mul, add_zero]
  exact deriv_deriv_add_inverseCoverQ_mul_eq_zero hfac hEq

/-- On the unit disc where the denominator does not vanish, the derivative of `J_N = η₁ / η₂`
is `η₂⁻²`, by the Wronskian `η₁ η₂' - η₁' η₂ = -1`. -/
theorem deriv_inverseRatio_of_den_ne_zero {N : ℕ} (hN : 2 ≤ N) {u : ℂ}
    (hu : ‖u ^ N‖ < 1) (hden : inverseRatioDen N u ≠ 0) :
    deriv (inverseRatio N) u = (inverseRatioDen N u)⁻¹ ^ 2 := by
  have h₁ : AnalyticAt ℂ (inverseRatioNum N) u := analyticAt_inverseRatioNum hu
  have h₂ : AnalyticAt ℂ (inverseRatioDen N) u := analyticAt_inverseRatioDen hu
  have hev : inverseRatio N =ᶠ[𝓝 u]
      fun v => inverseRatioNum N v / inverseRatioDen N v := by
    filter_upwards [eventually_norm_lt_one_and_inverseRatioDen_ne_zero hu hden] with v hv
    exact (inverseRatioNum_div_inverseRatioDen hv.1).symm
  have hW := inverseRatioNum_mul_deriv_inverseRatioDen_sub hN hu
  have hnum : deriv (inverseRatioNum N) u * inverseRatioDen N u -
      inverseRatioNum N u * deriv (inverseRatioDen N) u = 1 := by
    linear_combination -hW
  have hfun : (fun v => inverseRatioNum N v / inverseRatioDen N v) =
      inverseRatioNum N / inverseRatioDen N := rfl
  rw [Filter.EventuallyEq.deriv_eq hev, hfun,
    deriv_div h₁.differentiableAt h₂.differentiableAt hden, hnum, one_div]
  field_simp [hden]

/-- **The Schwarzian derivative of the hypergeometric inverse ratio.** On the unit disc, away
from zeros of the denominator `η₂`, the Schwarzian of `J_N = inverseRatio N` is
`2 * inverseCoverQ N u = ((N² - 1) u ^ (N - 2) + u ^ (2N - 2)) / (2 (u ^ N - 1)²)`. -/
theorem schwarzian_inverseRatio_of_den_ne_zero {N : ℕ} (hN : 2 ≤ N) {u : ℂ}
    (hu : ‖u ^ N‖ < 1) (hden : inverseRatioDen N u ≠ 0) :
    schwarzian (inverseRatio N) u = 2 * inverseCoverQ N u := by
  have hW : inverseRatioNum N u * deriv (inverseRatioDen N) u -
      deriv (inverseRatioNum N) u * inverseRatioDen N u ≠ 0 := by
    rw [inverseRatioNum_mul_deriv_inverseRatioDen_sub hN hu]
    norm_num
  have hdiv := LinearEquation.IsSolution.schwarzian_div (E := inverseCoverEquation N)
    (y₁ := inverseRatioNum N) (y₂ := inverseRatioDen N)
    (inverseRatioNum_isSolution hN) (inverseRatioDen_isSolution hN)
    (inverseCoverEquation_coeff_one N) hu hW hden
  have hcoeff : HolomorphicFunctions.extend ((inverseCoverEquation N).coeff 0) u =
      inverseCoverQ N u := by
    rw [inverseCoverEquation_coeff_zero]
    exact HolomorphicFunctions.extend_of _ hu
  have hev : (fun x => inverseRatioNum N x / inverseRatioDen N x) =ᶠ[𝓝 u] inverseRatio N := by
    filter_upwards [((continuous_norm.comp (continuous_pow N)).continuousAt.eventually_lt
      continuousAt_const hu)] with v hv
    exact inverseRatioNum_div_inverseRatioDen hv
  calc
    schwarzian (inverseRatio N) u =
        schwarzian (fun x => inverseRatioNum N x / inverseRatioDen N x) u :=
      (Filter.EventuallyEq.schwarzian_eq hev).symm
    _ = 2 * HolomorphicFunctions.extend ((inverseCoverEquation N).coeff 0) u := hdiv
    _ = 2 * inverseCoverQ N u := by rw [hcoeff]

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
  unfold inverseCoverQ
  split_ifs with h
  · subst h
    norm_num
  · have h3 : 3 ≤ N := by omega
    have h1 : (0 : ℂ) ^ (N - 2) = 0 := zero_pow (by omega)
    have h2 : (0 : ℂ) ^ (2 * N - 2) = 0 := zero_pow (by omega)
    simp [h1, h2, zero_pow hN0]

end TauCeti
