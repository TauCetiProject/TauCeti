/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Spherical.Basic
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.Deriv.ZPow
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Normed.Group.NearbyNorm
import TauCeti.Analysis.SpecialFunctions.Spheroidal.EquationForms

/-!
# The spherical Bessel limit of the spheroidal equation

In the variable `ζ = γz` the spheroidal equation (DLMF 30.2.1) takes the form 30.2.4,
`(ζ² − γ²) v'' + 2ζ v' + (ζ² − λ − γ² − γ²μ²/(ζ² − γ²)) v = 0`
(`TauCeti.spheroidal_zeta_form`). Substituting `w(z) = (1 − z⁻²)^{m/2} f(γz)` with `μ = m`, that is
`v(ζ) = w(ζ/γ) = (1 − γ²/ζ²)^{m/2} f(ζ)` with the principal power, and letting `γ → 0` with `ζ`
and `m` fixed gives the spherical Bessel equation `ζ² f'' + 2ζ f' + (ζ² − λ) f = 0`
(Falloon–Abbott–Wang (18); DLMF §30.2(iii)). This file proves this as a limit of the left sides:
for `ζ ≠ 0` and `f` twice differentiable at `ζ`, the left side of 30.2.4 for
`v_γ(s) = (1 − γ²/s²)^{m/2} f(s)` at `ζ` tends, as `γ → 0`, to
`ζ² f''(ζ) + 2ζ f'(ζ) + (ζ² − λ) f(ζ)`. For `λ = n(n + 1)` and `f` a spherical Bessel function
`j_n` or `y_n` this limit is `0`.

## Main results

* `TauCeti.tendsto_spheroidal_zeta_form_sphericalBessel`: the left side of 30.2.4 for `v_γ`
  tends to the left side of the spherical Bessel equation for `f`.
* `TauCeti.tendsto_spheroidal_form_sphericalBessel`: the same limit for minus the left side of
  30.2.1 for `w_γ(z) = (1 − z⁻²)^{m/2} f(γz)` at `z = ζ/γ`, as `γ → 0` with `γ ≠ 0`.
* `TauCeti.tendsto_spheroidal_zeta_form_sphericalBesselJ`,
  `TauCeti.tendsto_spheroidal_zeta_form_sphericalBesselY`: for `λ = n(n + 1)` and `f = j_n`,
  `f = y_n`, the limit is `0`.

## References

* *NIST Digital Library of Mathematical Functions*, 30.2.4 and §30.2(iii).
* P. E. Falloon, P. C. Abbott and J. B. Wang, *Theory and computation of spheroidal
  wavefunctions*, J. Phys. A 36 (2003), 5477–5495, equation (18).
-/

public section

open Complex Filter Topology

namespace TauCeti

/-- For `‖γ‖ < ‖ζ‖/2` and `‖s − ζ‖ < ‖ζ‖/2`, `s ≠ 0` and `1 − γ²/s²` lies in the slit plane. -/
private theorem ne_zero_and_one_sub_div_sq_mem_slitPlane {γ ζ s : ℂ} (hγ : ‖γ‖ < ‖ζ‖ / 2)
    (hs : ‖s - ζ‖ < ‖ζ‖ / 2) : s ≠ 0 ∧ 1 - γ ^ 2 / s ^ 2 ∈ slitPlane := by
  have hs' : ‖γ‖ < ‖s‖ := hγ.trans_le (half_norm_le_norm_of_norm_sub_le_half hs.le)
  refine ⟨norm_pos_iff.1 ((norm_nonneg γ).trans_lt hs'), one_sub_mem_slitPlane_of_norm_lt_one ?_⟩
  rw [norm_div, norm_pow, norm_pow, div_lt_one (pow_pos ((norm_nonneg γ).trans_lt hs') 2)]
  exact pow_lt_pow_left₀ hs' (norm_nonneg _) two_ne_zero

/-- The derivative of `s ↦ 1 − γ²/s²` is `2γ²/s³` at `s ≠ 0`. -/
private theorem hasDerivAt_one_sub_div_sq (γ : ℂ) {s : ℂ} (hs : s ≠ 0) :
    HasDerivAt (fun s ↦ 1 - γ ^ 2 / s ^ 2) (2 * γ ^ 2 / s ^ 3) s := by
  refine (((hasDerivAt_id s).const_div_pow hs (γ ^ 2) 2).const_sub 1).congr_deriv ?_
  norm_num [id]
  ring

/-- The derivative of `s ↦ 2γ²/s³` is `−6γ²/s⁴` at `s ≠ 0`. -/
private theorem hasDerivAt_two_mul_div_cube (γ : ℂ) {s : ℂ} (hs : s ≠ 0) :
    HasDerivAt (fun s ↦ 2 * γ ^ 2 / s ^ 3) (-6 * γ ^ 2 / s ^ 4) s := by
  refine ((hasDerivAt_id s).const_div_pow hs (2 * γ ^ 2) 3).congr_deriv ?_
  norm_num [id]
  ring

/-- For `ζ ≠ 0`, `‖γ‖ < ‖ζ‖/2` and `f` twice differentiable at `ζ`, the second derivative of
`v(s) = (1 − γ²/s²)^p f(s)` at `ζ` is `h₂ f + 2 h₁ f' + h f''`, where `h = u^p`,
`h₁ = p u^{p−1} u'` and `h₂ = p ((p − 1) u^{p−2} u'² + u^{p−1} u'')` are the derivatives of
`u^p` for `u(s) = 1 − γ²/s²`, together with the first derivative at `ζ`. -/
private theorem deriv_deriv_one_sub_div_sq_cpow_mul {p γ ζ : ℂ} {f f' : ℂ → ℂ} {f'' : ℂ}
    (hγ : ‖γ‖ < ‖ζ‖ / 2) (hf : ∀ᶠ s in 𝓝 ζ, HasDerivAt f (f' s) s) (hf' : HasDerivAt f' f'' ζ) :
    deriv (fun s ↦ (1 - γ ^ 2 / s ^ 2) ^ p * f s) ζ =
        p * (1 - γ ^ 2 / ζ ^ 2) ^ (p - 1) * (2 * γ ^ 2 / ζ ^ 3) * f ζ +
          (1 - γ ^ 2 / ζ ^ 2) ^ p * f' ζ ∧
      deriv (deriv fun s ↦ (1 - γ ^ 2 / s ^ 2) ^ p * f s) ζ =
        p * ((p - 1) * (1 - γ ^ 2 / ζ ^ 2) ^ (p - 1 - 1) * (2 * γ ^ 2 / ζ ^ 3) *
            (2 * γ ^ 2 / ζ ^ 3) + (1 - γ ^ 2 / ζ ^ 2) ^ (p - 1) * (-6 * γ ^ 2 / ζ ^ 4)) * f ζ +
          2 * (p * (1 - γ ^ 2 / ζ ^ 2) ^ (p - 1) * (2 * γ ^ 2 / ζ ^ 3)) * f' ζ +
            (1 - γ ^ 2 / ζ ^ 2) ^ p * f'' := by
  have hr : 0 < ‖ζ‖ / 2 := by linarith [norm_nonneg γ]
  have hreg : ∀ s ∈ Metric.ball ζ (‖ζ‖ / 2), s ≠ 0 ∧ 1 - γ ^ 2 / s ^ 2 ∈ slitPlane :=
    fun s hs => ne_zero_and_one_sub_div_sq_mem_slitPlane hγ (by rwa [← dist_eq_norm])
  have hh : ∀ s ∈ Metric.ball ζ (‖ζ‖ / 2), HasDerivAt (fun s ↦ (1 - γ ^ 2 / s ^ 2) ^ p)
      (p * (1 - γ ^ 2 / s ^ 2) ^ (p - 1) * (2 * γ ^ 2 / s ^ 3)) s := fun s hs =>
    ((hasDerivAt_one_sub_div_sq γ (hreg s hs).1).cpow_const (hreg s hs).2).congr_deriv (by ring)
  have hv : ∀ᶠ s in 𝓝 ζ, HasDerivAt (fun s ↦ (1 - γ ^ 2 / s ^ 2) ^ p * f s)
      (p * (1 - γ ^ 2 / s ^ 2) ^ (p - 1) * (2 * γ ^ 2 / s ^ 3) * f s +
        (1 - γ ^ 2 / s ^ 2) ^ p * f' s) s := by
    filter_upwards [Metric.ball_mem_nhds ζ hr, hf] with s hs hfs
    exact (hh s hs).mul hfs
  refine ⟨hv.self_of_nhds.deriv, ?_⟩
  have hζ := hreg ζ (Metric.mem_ball_self hr)
  refine (deriv_deriv_eq_of_hasDerivAt hv
    (((((hasDerivAt_one_sub_div_sq γ hζ.1).cpow_const hζ.2).const_mul p).fun_mul
      (hasDerivAt_two_mul_div_cube γ hζ.1)).fun_mul hf.self_of_nhds |>.fun_add
        ((hh ζ (Metric.mem_ball_self hr)).fun_mul hf'))).trans ?_
  ring

/-- **The spherical Bessel limit** of the spheroidal equation (DLMF §30.2(iii)): for `ζ ≠ 0` and
`f` with derivative `f'` near `ζ` and `f'` with derivative `f''` at `ζ`, the left side of DLMF
30.2.4 with `μ = m`,
`(ζ² − γ²) v'' + 2ζ v' + (ζ² − λ − γ² − γ²m²/(ζ² − γ²)) v`, for
`v_γ(s) = (1 − γ²/s²)^{m/2} f(s)` at `ζ`, tends as `γ → 0` to the left side
`ζ² f''(ζ) + 2ζ f'(ζ) + (ζ² − λ) f(ζ)` of the spherical Bessel equation. Here `v_γ(ζ) = w(ζ/γ)`
for `w(z) = (1 − z⁻²)^{m/2} f(γz)` when `γ ≠ 0`. -/
theorem tendsto_spheroidal_zeta_form_sphericalBessel (lam m : ℂ) {f f' : ℂ → ℂ} {f'' ζ : ℂ}
    (hζ : ζ ≠ 0) (hf : ∀ᶠ s in 𝓝 ζ, HasDerivAt f (f' s) s) (hf' : HasDerivAt f' f'' ζ) :
    Tendsto (fun γ : ℂ ↦
      (ζ ^ 2 - γ ^ 2) * deriv (deriv fun s ↦ (1 - γ ^ 2 / s ^ 2) ^ (m / 2) * f s) ζ +
        2 * ζ * deriv (fun s ↦ (1 - γ ^ 2 / s ^ 2) ^ (m / 2) * f s) ζ +
          (ζ ^ 2 - lam - γ ^ 2 - γ ^ 2 * m ^ 2 / (ζ ^ 2 - γ ^ 2)) *
            ((1 - γ ^ 2 / ζ ^ 2) ^ (m / 2) * f ζ))
      (𝓝 0) (𝓝 (ζ ^ 2 * f'' + 2 * ζ * f' ζ + (ζ ^ 2 - lam) * f ζ)) := by
  set p := m / 2
  -- The left side is a closed-form expression in `γ` for `‖γ‖ < ‖ζ‖/2`, continuous at `γ = 0`.
  have hE : ContinuousAt (fun γ : ℂ ↦ (ζ ^ 2 - γ ^ 2) *
      (p * ((p - 1) * (1 - γ ^ 2 / ζ ^ 2) ^ (p - 1 - 1) * (2 * γ ^ 2 / ζ ^ 3) *
          (2 * γ ^ 2 / ζ ^ 3) + (1 - γ ^ 2 / ζ ^ 2) ^ (p - 1) * (-6 * γ ^ 2 / ζ ^ 4)) * f ζ +
        2 * (p * (1 - γ ^ 2 / ζ ^ 2) ^ (p - 1) * (2 * γ ^ 2 / ζ ^ 3)) * f' ζ +
          (1 - γ ^ 2 / ζ ^ 2) ^ p * f'') +
      2 * ζ * (p * (1 - γ ^ 2 / ζ ^ 2) ^ (p - 1) * (2 * γ ^ 2 / ζ ^ 3) * f ζ +
        (1 - γ ^ 2 / ζ ^ 2) ^ p * f' ζ) +
      (ζ ^ 2 - lam - γ ^ 2 - γ ^ 2 * m ^ 2 / (ζ ^ 2 - γ ^ 2)) *
        ((1 - γ ^ 2 / ζ ^ 2) ^ p * f ζ)) 0 := by
    fun_prop (disch := simp [hζ])
  convert hE.tendsto.congr' ?_ using 2
  · simp
  · filter_upwards [Metric.ball_mem_nhds 0 (half_pos (norm_pos_iff.2 hζ))] with γ hγ
    obtain ⟨h₁, h₂⟩ := deriv_deriv_one_sub_div_sq_cpow_mul (p := p) (mem_ball_zero_iff.1 hγ) hf hf'
    rw [h₁, h₂]

/-- **The spherical Bessel limit** in the form of DLMF 30.2.1: for `γ ≠ 0` let
`w_γ(z) = (1 − z⁻²)^{m/2} f(γz)`. For `ζ ≠ 0` and `f` twice differentiable at `ζ`, minus the left
side `(1 − z²) w'' − 2z w' + (λ + γ²(1 − z²) − m²/(1 − z²)) w` of the spheroidal equation for
`w_γ` at `z = ζ/γ` tends, as `γ → 0` with `γ ≠ 0`, to `ζ² f''(ζ) + 2ζ f'(ζ) + (ζ² − λ) f(ζ)`. -/
theorem tendsto_spheroidal_form_sphericalBessel (lam m : ℂ) {f f' : ℂ → ℂ} {f'' ζ : ℂ}
    (hζ : ζ ≠ 0) (hf : ∀ᶠ s in 𝓝 ζ, HasDerivAt f (f' s) s) (hf' : HasDerivAt f' f'' ζ) :
    Tendsto (fun γ : ℂ ↦
      -((1 - (ζ / γ) ^ 2) * deriv (deriv fun z ↦ (1 - (z ^ 2)⁻¹) ^ (m / 2) * f (γ * z)) (ζ / γ) -
        2 * (ζ / γ) * deriv (fun z ↦ (1 - (z ^ 2)⁻¹) ^ (m / 2) * f (γ * z)) (ζ / γ) +
          (lam + γ ^ 2 * (1 - (ζ / γ) ^ 2) - m ^ 2 / (1 - (ζ / γ) ^ 2)) *
            ((1 - ((ζ / γ) ^ 2)⁻¹) ^ (m / 2) * f (γ * (ζ / γ)))))
      (𝓝[≠] 0) (𝓝 (ζ ^ 2 * f'' + 2 * ζ * f' ζ + (ζ ^ 2 - lam) * f ζ)) := by
  refine ((tendsto_spheroidal_zeta_form_sphericalBessel lam m hζ hf hf').mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : γ ≠ 0)
  -- `v(s) = w_γ(s/γ)` is `(1 − γ²/s²)^{m/2} f(s)`, and `γ (ζ/γ) = ζ`.
  have hv : (fun s ↦ (fun z ↦ (1 - (z ^ 2)⁻¹) ^ (m / 2) * f (γ * z)) (s / γ)) =
      fun s ↦ (1 - γ ^ 2 / s ^ 2) ^ (m / 2) * f s := by
    funext s
    dsimp only
    rw [div_pow, inv_div, mul_div_cancel₀ _ hγ]
  have h := spheroidal_zeta_form lam m hγ (fun z ↦ (1 - (z ^ 2)⁻¹) ^ (m / 2) * f (γ * z)) (ζ / γ)
  rw [hv] at h
  simp only [mul_div_cancel₀ _ hγ, div_pow ζ γ, inv_div] at h ⊢
  exact h

/-- For `λ = n(n + 1)` and `f = j_n`, the limit in `tendsto_spheroidal_zeta_form_sphericalBessel`
is `0`: the left side of DLMF 30.2.4 for `v_γ(s) = (1 − γ²/s²)^{m/2} j_n(s)` at `ζ ≠ 0` tends to
`0` as `γ → 0`. -/
theorem tendsto_spheroidal_zeta_form_sphericalBesselJ (n : ℕ) (m : ℂ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    Tendsto (fun γ : ℂ ↦
      (ζ ^ 2 - γ ^ 2) * deriv (deriv fun s ↦ (1 - γ ^ 2 / s ^ 2) ^ (m / 2) *
          sphericalBesselJ n s) ζ +
        2 * ζ * deriv (fun s ↦ (1 - γ ^ 2 / s ^ 2) ^ (m / 2) * sphericalBesselJ n s) ζ +
          (ζ ^ 2 - n * (n + 1) - γ ^ 2 - γ ^ 2 * m ^ 2 / (ζ ^ 2 - γ ^ 2)) *
            ((1 - γ ^ 2 / ζ ^ 2) ^ (m / 2) * sphericalBesselJ n ζ))
      (𝓝 0) (𝓝 0) := by
  convert tendsto_spheroidal_zeta_form_sphericalBessel (n * (n + 1)) m hζ
    (.of_forall fun s => (analyticAt_sphericalBesselJ n s).differentiableAt.hasDerivAt)
    (analyticAt_sphericalBesselJ n ζ).deriv.differentiableAt.hasDerivAt using 2
  rw [← sphericalBesselJ_ode n ζ, Function.iterate_succ_apply', Function.iterate_one]

/-- For `λ = n(n + 1)` and `f = y_n`, the limit in `tendsto_spheroidal_zeta_form_sphericalBessel`
is `0`: the left side of DLMF 30.2.4 for `v_γ(s) = (1 − γ²/s²)^{m/2} y_n(s)` at `ζ ≠ 0` tends to
`0` as `γ → 0`. -/
theorem tendsto_spheroidal_zeta_form_sphericalBesselY (n : ℕ) (m : ℂ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    Tendsto (fun γ : ℂ ↦
      (ζ ^ 2 - γ ^ 2) * deriv (deriv fun s ↦ (1 - γ ^ 2 / s ^ 2) ^ (m / 2) *
          sphericalBesselY n s) ζ +
        2 * ζ * deriv (fun s ↦ (1 - γ ^ 2 / s ^ 2) ^ (m / 2) * sphericalBesselY n s) ζ +
          (ζ ^ 2 - n * (n + 1) - γ ^ 2 - γ ^ 2 * m ^ 2 / (ζ ^ 2 - γ ^ 2)) *
            ((1 - γ ^ 2 / ζ ^ 2) ^ (m / 2) * sphericalBesselY n ζ))
      (𝓝 0) (𝓝 0) := by
  convert tendsto_spheroidal_zeta_form_sphericalBessel (n * (n + 1)) m hζ
    ((eventually_ne_nhds hζ).mono fun s hs =>
      (analyticAt_sphericalBesselY n hs).differentiableAt.hasDerivAt)
    (analyticAt_sphericalBesselY n hζ).deriv.differentiableAt.hasDerivAt using 2
  rw [← sphericalBesselY_ode n ζ, Function.iterate_succ_apply', Function.iterate_one]

end TauCeti
