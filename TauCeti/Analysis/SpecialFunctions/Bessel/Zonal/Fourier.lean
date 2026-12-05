/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Sphere

/-!
# The Fourier transform of a radial function

On a real inner product space `E` of finite dimension `n ≥ 1`, the Fourier transform
`𝓕f(ξ) = ∫ e^{-2πi⟨x, ξ⟩} f(x) dx` of a radial function `f(x) = φ(|x|)` is again radial, and it
is a Hankel transform of `φ` of order `n/2 - 1`:
`𝓕f(ξ) = 2π |ξ|^{1-n/2} ∫₀^∞ φ(r) J_{n/2-1}(2π|ξ| r) r^{n/2} dr` for `ξ ≠ 0`
(Vilenkin–Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2, §10.2.6 (1)–(2),
p. 186; Dieudonné, *Special Functions and Linear Representations of Lie Groups*, §16, p. 57).
The proof integrates in polar coordinates: the integral over unit vectors `u` of the plane wave
evaluated at `r • u` is the zonal Bessel function `Ω_n(2π, |ξ| r)` times the area of the unit sphere
(`TauCeti.integral_toSphere_exp_inner`), and the zonal function is a Bessel function of order
`n/2 - 1`.

## Main results

* `TauCeti.fourier_radial_eq_integral_besselZonal`: the zonal form
  `𝓕f(ξ) = |S^{n-1}| ∫₀^∞ Ω_n(2π, |ξ| r) φ(r) r^{n-1} dr`, for every `ξ`.
* `TauCeti.fourier_radial_finrank`: the Bessel form on a real inner product space of dimension
  `n`, for `ξ ≠ 0`.
* `TauCeti.fourier_radial`: the Bessel form on `ℝⁿ`.
* `TauCeti.fourier_radial_coefficient`: the real identity combining the sphere area, the radial
  Jacobian and the Bessel normalization into `2π q^{1-n/2} r^{n/2}`.

The proofs are adapted from lean-SFVK (<https://github.com/bjbraams/lean-SFVK>),
`SFVK/MotionGroups/Hankel.lean` (`fourier_radial` and its normalization step
`radialCoefficient`, here `TauCeti.fourier_radial_coefficient`).
-/

public section

open Complex MeasureTheory Set
open scoped Real InnerProductSpace FourierTransform

namespace TauCeti

/-- **The normalization of the radial Fourier transform.** For `n ≥ 1` and `q, r ≥ 0`, the radial
Jacobian `r^{n-1}`, the sphere area `2π^{n/2}/Γ(n/2)` and the factor `Γ(n/2) (2/(2πqr))^{n/2-1}`
relating `Ω_n(2π, qr)` to `J_{n/2-1}(2πqr)` combine to `2π q^{1-n/2} r^{n/2}`. -/
theorem fourier_radial_coefficient {n : ℕ} (hn : 1 ≤ n) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) :
    r ^ (n - 1) * (2 * π ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
      (Real.Gamma ((n : ℝ) / 2) * (2 / (2 * π * q * r)) ^ ((n : ℝ) / 2 - 1)) =
        2 * π * q ^ (1 - (n : ℝ) / 2) * r ^ ((n : ℝ) / 2) := by
  set c := (n : ℝ) / 2
  have hc : 0 < c := by positivity
  have hΓ : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
  rcases (mul_nonneg hq hr).eq_or_lt with h0 | hqr
  · -- if `q r = 0`, both sides vanish unless `n = 2`, where both are `2πr`
    have h2 : (2 : ℝ) / (2 * π * q * r) = 0 := by
      rw [mul_assoc _ q, ← h0, mul_zero, div_zero]
    rw [h2]
    rcases eq_or_ne n 2 with rfl | hn2
    · norm_num [c, mul_comm]
    have hc1 : c ≠ 1 := fun h ↦ hn2 <| by
      have : (n : ℝ) = 2 := by linarith [show (n : ℝ) / 2 = 1 from h]
      exact_mod_cast this
    rw [Real.zero_rpow (sub_ne_zero.2 hc1), mul_zero, mul_zero]
    rcases (mul_eq_zero.mp h0.symm) with rfl | rfl
    · rw [Real.zero_rpow (sub_ne_zero.2 hc1.symm), mul_zero, zero_mul]
    · rw [Real.zero_rpow hc.ne', mul_zero]
  have hq : 0 < q := pos_of_mul_pos_left hqr hr
  have hr : 0 < r := pos_of_mul_pos_right hqr hq.le
  have he : (2 : ℝ) / (2 * π * q * r) = (π * q * r)⁻¹ := by
    field_simp
  rw [he, Real.inv_rpow (by positivity), Real.mul_rpow (by positivity) hr.le,
    Real.mul_rpow Real.pi_pos.le hq.le, mul_inv_rev, mul_inv_rev]
  have hp : π ^ c * (π ^ (c - 1))⁻¹ = π := by
    rw [← div_eq_mul_inv, ← Real.rpow_sub Real.pi_pos, sub_sub_cancel, Real.rpow_one]
  have hq' : (q ^ (c - 1))⁻¹ = q ^ (1 - c) := by
    rw [← Real.rpow_neg hq.le, neg_sub]
  have hr' : r ^ (n - 1) * (r ^ (c - 1))⁻¹ = r ^ c := by
    rw [← Real.rpow_natCast, ← div_eq_mul_inv, ← Real.rpow_sub hr, Nat.cast_sub hn,
      Nat.cast_one]
    congr 1
    ring
  calc
    _ = 2 * (π ^ c * (π ^ (c - 1))⁻¹) * (q ^ (c - 1))⁻¹ * (r ^ (n - 1) * (r ^ (c - 1))⁻¹) := by
      field_simp
    _ = _ := by rw [hp, hq', hr']

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Fourier transform of a radial function, zonal form.** On a nontrivial real inner product
space `E` of dimension `n`, if `∫₀^∞ |φ(r)| r^{n-1} dr < ∞` then the Fourier transform of
`f(x) = φ(|x|)` is `𝓕f(ξ) = |S^{n-1}| ∫₀^∞ Ω_n(2π, |ξ| r) φ(r) r^{n-1} dr` for every `ξ`. -/
theorem fourier_radial_eq_integral_besselZonal [Nontrivial E] (φ : ℝ → ℂ)
    (hφ : IntegrableOn (fun r : ℝ ↦ φ r * r ^ (Module.finrank ℝ E - 1)) (Ioi 0)) (ξ : E) :
    𝓕 (fun x : E ↦ φ ‖x‖) ξ =
      ((volume : Measure E).toSphere univ).toReal *
        ∫ r in Ioi (0 : ℝ), besselZonal (Module.finrank ℝ E) (2 * π) (‖ξ‖ * r) *
          (φ r * r ^ (Module.finrank ℝ E - 1)) := by
  set n := Module.finrank ℝ E
  have hf : Integrable (fun x : E ↦ φ ‖x‖) := by
    rw [integrable_fun_norm_addHaar]
    simpa only [real_smul, ofReal_pow, mul_comm] using hφ
  rw [Real.fourier_eq, integral_eq_integral_Ioi_integral_toSphere _
    ((Real.fourierIntegral_convergent_iff ξ).mpr hf), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  -- on the sphere of radius `r` the integrand is the plane wave `e^{2πi⟨-rξ, u⟩}` times `φ(r)`
  have hsphere : ∀ u : Metric.sphere (0 : E) 1, 𝐞 (-⟪r • (u : E), ξ⟫_ℝ) • φ ‖r • (u : E)‖ =
      cexp (I * (2 * π) * (⟪-(r • ξ), (u : E)⟫_ℝ : ℝ)) * φ r := fun u ↦ by
    rw [norm_smul, mem_sphere_zero_iff_norm.mp u.property, Real.norm_of_nonneg hr.le,
      mul_one]
    simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    congr 2
    simp only [real_inner_comm, real_inner_smul_right, mul_neg, ofReal_neg, ofReal_mul,
      ofReal_ofNat, neg_mul, inner_neg_left, neg_inj]
    ring
  have hnorm : ‖-(r • ξ)‖ = ‖ξ‖ * r := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hr.le, mul_comm]
  simp_rw [hsphere]
  rw [integral_mul_const, integral_toSphere_exp_inner, hnorm, real_smul]
  push_cast
  ring

/-- **Fourier transform of a radial function.** On a real inner product space `E` of dimension
`n`, if `∫₀^∞ |φ(r)| r^{n-1} dr < ∞` and `ξ ≠ 0`, then the Fourier transform of `f(x) = φ(|x|)` is
`𝓕f(ξ) = 2π |ξ|^{1-n/2} ∫₀^∞ φ(r) J_{n/2-1}(2π|ξ| r) r^{n/2} dr`. -/
theorem fourier_radial_finrank (φ : ℝ → ℂ)
    (hφ : IntegrableOn (fun r : ℝ ↦ φ r * r ^ (Module.finrank ℝ E - 1)) (Ioi 0)) {ξ : E}
    (hξ : ξ ≠ 0) :
    𝓕 (fun x : E ↦ φ ‖x‖) ξ =
      2 * π * ((‖ξ‖ ^ (1 - (Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        ∫ r in Ioi (0 : ℝ), φ r * besselJ ((Module.finrank ℝ E : ℂ) / 2 - 1) (2 * π * ‖ξ‖ * r) *
          ((r ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) := by
  have : Nontrivial E := ⟨⟨ξ, 0, hξ⟩⟩
  rw [fourier_radial_eq_integral_besselZonal φ hφ, toSphere_volume_apply_univ,
    ENNReal.toReal_ofReal (by positivity), ← integral_const_mul, ← integral_const_mul]
  set n := Module.finrank ℝ E
  have hn : 1 ≤ n := Module.finrank_pos
  have hq : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  have hslit : (2 * π : ℂ) * ((‖ξ‖ * r : ℝ) : ℂ) ∈ slitPlane := by
    rw [← ofReal_ofNat, ← ofReal_mul, ← ofReal_mul]
    exact ofReal_mem_slitPlane.mpr (by positivity)
  have hpow : (2 / ((2 * π : ℂ) * ((‖ξ‖ * r : ℝ) : ℂ))) ^ ((n : ℂ) / 2 - 1) =
      (((2 / (2 * π * ‖ξ‖ * r)) ^ ((n : ℝ) / 2 - 1) : ℝ) : ℂ) := by
    rw [ofReal_cpow (by positivity)]
    push_cast
    ring_nf
  have hgamma : Complex.Gamma ((n : ℂ) / 2) = (Real.Gamma ((n : ℝ) / 2) : ℂ) := by
    simpa only [ofReal_div, ofReal_natCast, ofReal_ofNat] using
      Complex.Gamma_ofReal ((n : ℝ) / 2)
  -- the sphere area, the Bessel normalization and the radial Jacobian give `2π q^{1-c} r^c`
  have hcoef := congrArg ofReal (fourier_radial_coefficient hn hq.le hr.le)
  rw [besselZonal_eq_gamma_mul_cpow_mul_besselJ hslit, hpow, hgamma]
  push_cast at hcoef ⊢
  -- Match the Bessel argument before linear_combination, which treats function values as atoms.
  rw [← mul_assoc (2 * (π : ℂ))]
  linear_combination (φ r * besselJ ((n : ℂ) / 2 - 1) (2 * π * ‖ξ‖ * r)) * hcoef

/-- **Fourier transform of a radial function on `ℝⁿ`.** If `∫₀^∞ |φ(r)| r^{n-1} dr < ∞` and
`ξ ≠ 0`, then the Fourier transform of `f(x) = φ(|x|)` on `ℝⁿ` is
`𝓕f(ξ) = 2π |ξ|^{1-n/2} ∫₀^∞ φ(r) J_{n/2-1}(2π|ξ| r) r^{n/2} dr`. -/
theorem fourier_radial {n : ℕ} (φ : ℝ → ℂ)
    (hφ : IntegrableOn (fun r : ℝ ↦ φ r * r ^ (n - 1)) (Ioi 0)) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ≠ 0) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦ φ ‖x‖) ξ =
      2 * π * ((‖ξ‖ ^ (1 - (n : ℝ) / 2) : ℝ) : ℂ) *
        ∫ r in Ioi (0 : ℝ), φ r * besselJ ((n : ℂ) / 2 - 1) (2 * π * ‖ξ‖ * r) *
          ((r ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
  have h := fourier_radial_finrank φ (by rwa [finrank_euclideanSpace_fin]) hξ
  rwa [finrank_euclideanSpace_fin] at h

end TauCeti
