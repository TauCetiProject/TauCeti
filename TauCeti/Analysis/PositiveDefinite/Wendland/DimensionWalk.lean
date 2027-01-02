/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.Analysis.PositiveDefinite.Wendland.Basic
public import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Fourier
import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Integral

/-!
# The radial Fourier transform and the dimension walk

The `d`-dimensional radial Fourier transform of a profile `φ : ℝ → ℝ` is
`F_d φ(r) = 2π r^{-(d-2)/2} ∫₀^∞ φ(t) t^{d/2} J_{(d-2)/2}(2π r t) dt`
(`TauCeti.radialFourier`). For `d ≥ 1`, `r > 0` and `t^{d-1} φ(t)` integrable on `(0, ∞)` it is the
value at the points `ξ` of norm `r` of the Fourier transform, with kernel `e^{-2πi⟨x, ξ⟩}`, of the
radial function `x ↦ φ(‖x‖)` on `ℝᵈ`. Wendland's operator `(I φ)(r) = ∫_r^∞ t φ(t) dt`
(`TauCeti.radialIntegral`) lowers the dimension by two: `F_d φ = 2π F_{d-2} (I φ)` for `d ≥ 3`. This
is the identity which carries the positive definiteness of a radial function on `ℝᵈ` to its image
under `I` on `ℝ^{d-2}`.

At `r = 0` the complex power makes `F_d φ(0) = 0` for `d ≠ 2`; this is not the Fourier transform at
the origin.

## Main definitions

* `TauCeti.radialFourier d φ r`: the `d`-dimensional radial Fourier transform of the profile `φ`.

## Main results

* `TauCeti.radialFourier_eq_integral_besselZonal`: for `d ≥ 1` and `r ≠ 0`,
  `F_d φ(r) = (2 π^{d/2} / Γ(d/2)) ∫₀^∞ Ω_d(2πr, t) t^{d-1} φ(t) dt` with the zonal Bessel function
  `Ω_d`.
* `TauCeti.radialFourier_neg_right`: `F_d φ` is even.
* `TauCeti.fourier_ofReal_norm_eq_radialFourier`: on a real inner product space of dimension `d`,
  if `t^{d-1} φ(t)` is integrable on `(0, ∞)` and `ξ ≠ 0`, the Fourier transform of `x ↦ φ(‖x‖)` at
  `ξ` is `F_d φ(‖ξ‖)`.
* `TauCeti.integrableOn_pow_mul_radialIntegral`: for `d ≥ 1`, if `t^{d+1} φ(t)` is integrable on
  `(0, ∞)`, then so is `t^{d-1} (I φ)(t)`.
* `TauCeti.radialFourier_radialIntegral`: **the dimension walk** `F_d φ(r) = 2π F_{d-2}(I φ)(r)` for
  `d ≥ 3`, `r ≠ 0` and `t^{d-1} φ(t)` integrable on `(0, ∞)`.
* `TauCeti.radialFourier_iterate_radialIntegral`: `F_{d+2k} φ(r) = (2π)ᵏ F_d(Iᵏ φ)(r)` for `d ≥ 1`,
  `r ≠ 0` and `t^{d+2k-1} φ(t)` integrable on `(0, ∞)`.

## References

* H. Wendland, *Scattered Data Approximation*, Cambridge University Press, 2005, Theorem 5.26,
  p. 60, Definition 9.4 and Theorem 9.6 (1), p. 121. Wendland's Fourier transform is
  `(2π)^{-d/2} ∫ f(x) e^{-i⟨x, ω⟩} dx`, for which the dimension walk has no factor `2π`.
-/

public section

open Complex MeasureTheory Set
open scoped Real FourierTransform

namespace TauCeti

/-! ### The radial Fourier transform -/

/-- The `d`-dimensional **radial Fourier transform** of a profile `φ`,
`2π r^{-(d-2)/2} ∫₀^∞ φ(t) t^{d/2} J_{(d-2)/2}(2π r t) dt`, with principal complex powers and a
Bochner integral. For `d ≥ 1` and `t^{d-1} φ(t)` integrable on `(0, ∞)` it is the Fourier transform
of `x ↦ φ(‖x‖)` on `ℝᵈ` at the points of norm `r > 0`. At `r = 0` it is `0` for `d ≠ 2`. -/
noncomputable def radialFourier (d : ℕ) (φ : ℝ → ℝ) (r : ℝ) : ℂ :=
  2 * π * (r : ℂ) ^ (-(((d : ℂ) - 2) / 2)) *
    ∫ t in Ioi (0 : ℝ), (φ t : ℂ) * (t : ℂ) ^ ((d : ℂ) / 2) *
      besselJ (((d : ℂ) - 2) / 2) (2 * π * r * t)

/-- The defining formula of `radialFourier`. -/
theorem radialFourier_def (d : ℕ) (φ : ℝ → ℝ) (r : ℝ) :
    radialFourier d φ r = 2 * π * (r : ℂ) ^ (-(((d : ℂ) - 2) / 2)) *
      ∫ t in Ioi (0 : ℝ), (φ t : ℂ) * (t : ℂ) ^ ((d : ℂ) / 2) *
        besselJ (((d : ℂ) - 2) / 2) (2 * π * r * t) := by
  rw [radialFourier]

/-- The radial Fourier transform only depends on the profile almost everywhere on `(0, ∞)`. -/
theorem radialFourier_congr_ae (d : ℕ) {φ ψ : ℝ → ℝ} (h : φ =ᵐ[volume.restrict (Ioi 0)] ψ) :
    radialFourier d φ = radialFourier d ψ := by
  funext r
  rw [radialFourier_def, radialFourier_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with t ht
  rw [ht]

/-- The radial Fourier transform of the zero profile is zero. -/
@[simp]
theorem radialFourier_zero (d : ℕ) (r : ℝ) : radialFourier d 0 r = 0 := by
  simp [radialFourier_def]

/-- The radial Fourier transform commutes with real scalars. -/
theorem radialFourier_smul (d : ℕ) (c : ℝ) (φ : ℝ → ℝ) (r : ℝ) :
    radialFourier d (c • φ) r = c * radialFourier d φ r := by
  simp only [radialFourier_def, Pi.smul_apply, smul_eq_mul, ofReal_mul, mul_assoc,
    integral_const_mul]
  ring

/-- For `d ≠ 2` the radial Fourier transform takes the value `0` at `r = 0`, because of the factor
`0 ^ (-(d-2)/2)`. -/
@[simp]
theorem radialFourier_zero_right {d : ℕ} (hd : d ≠ 2) (φ : ℝ → ℝ) : radialFourier d φ 0 = 0 := by
  have h : -(((d : ℂ) - 2) / 2) ≠ 0 :=
    neg_ne_zero.2 (div_ne_zero (sub_ne_zero.2 (by exact_mod_cast hd)) two_ne_zero)
  rw [radialFourier_def, ofReal_zero, zero_cpow h, mul_zero, zero_mul]

/-- The radial Fourier transform is even. -/
@[simp]
theorem radialFourier_neg_right (d : ℕ) (φ : ℝ → ℝ) (r : ℝ) :
    radialFourier d φ (-r) = radialFourier d φ r := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [neg_zero]
  simp only [radialFourier_def, mul_assoc, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  -- `s^{-ν} J_ν(2π s t)` is `(2πt)^ν` times an entire function of `s²`
  have h {s : ℝ} (hs : s ≠ 0) (ν : ℂ) : (s : ℂ) ^ (-ν) * besselJ ν (2 * (π * (s * t))) =
      ((2 * π * t : ℝ) : ℂ) ^ ν * besselJEntire ν ((s : ℂ) ^ 2 * ((2 * π * t : ℝ) : ℂ) ^ 2) := by
    have hs' : (s : ℂ) ^ ν ≠ 0 := cpow_ne_zero_iff.2 (Or.inl (ofReal_ne_zero.2 hs))
    rw [show (2 * (π * (s * t)) : ℂ) = s * ((2 * π * t : ℝ) : ℂ) by push_cast; ring,
      besselJ_mul_ofReal ν s (by positivity), cpow_neg, mul_assoc, inv_mul_cancel_left₀ hs']
  have h' := (h (neg_ne_zero.2 hr) (((d : ℂ) - 2) / 2)).trans
    (by rw [ofReal_neg, neg_sq, ← h hr])
  linear_combination (2 * π * φ t * (t : ℂ) ^ ((d : ℂ) / 2)) * h'

/-- **Zonal form of the radial Fourier transform.** For `d ≥ 1` and `r ≠ 0`,
`F_d φ(r) = (2 π^{d/2} / Γ(d/2)) ∫₀^∞ t^{d-1} Ω_d(2πr, t) φ(t) dt`. -/
theorem radialFourier_eq_integral_besselZonal {d : ℕ} (hd : d ≠ 0) (φ : ℝ → ℝ) {r : ℝ}
    (hr : r ≠ 0) :
    radialFourier d φ r = 2 * (π : ℂ) ^ ((d : ℂ) / 2) / Gamma (d / 2) *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (d - 1) * besselZonal d (2 * π * r) t * φ t := by
  have hr' : (r : ℂ) ^ ((d : ℂ) / 2 - 1) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl (ofReal_ne_zero.2 hr))
  have hG := Gamma_natCast_div_two_ne_zero hd
  have hν : ((d : ℂ) - 2) / 2 = (d : ℂ) / 2 - 1 := by ring
  have hπ : 2 * (π : ℂ) * (π : ℂ) ^ ((d : ℂ) / 2 - 1) = 2 * (π : ℂ) ^ ((d : ℂ) / 2) := by
    rw [cpow_sub _ _ (ofReal_ne_zero.2 Real.pi_ne_zero), cpow_one]
    field_simp
  rw [radialFourier_def, ← integral_const_mul, ← integral_const_mul, hν, cpow_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  -- the powers of `t` combine to the radial Jacobian `t^{d-1}`
  have hpow : (t : ℂ) ^ ((d : ℂ) / 2) * (t : ℂ) ^ ((d : ℂ) / 2 - 1) = (t : ℂ) ^ (d - 1) := by
    rw [← cpow_add _ _ ht', ← cpow_natCast, Nat.cast_pred (Nat.pos_of_ne_zero hd)]
    ring_nf
  have hJ := cpow_mul_besselZonal_eq_gamma_mul_besselJ d (2 * π * r) t
  rw [show (2 * π * r * t / 2 : ℂ) = ((π * t : ℝ) : ℂ) * r by push_cast; ring,
    ofReal_mul_cpow (by positivity), ofReal_mul, ofReal_mul_cpow Real.pi_pos.le] at hJ
  rw [← hpow, ← hπ]
  -- keep `field_simp` out of the exponent
  generalize (d : ℂ) / 2 - 1 = ν at *
  field_simp
  linear_combination (-(t : ℂ) ^ ((d : ℂ) / 2) * φ t) * hJ

/-- **The radial Fourier transform is a Fourier transform.** Let `E` be a real inner product space
of finite dimension `d`, let `t^{d-1} φ(t)` be integrable on `(0, ∞)` and let `ξ ≠ 0`. Then the
Fourier transform of `x ↦ φ(‖x‖)` at `ξ` is `F_d φ(‖ξ‖)`. -/
theorem fourier_ofReal_norm_eq_radialFourier {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {φ : ℝ → ℝ} (hφ : IntegrableOn (fun t ↦ t ^ (Module.finrank ℝ E - 1) * φ t) (Ioi 0)) {ξ : E}
    (hξ : ξ ≠ 0) :
    𝓕 (fun x : E ↦ (φ ‖x‖ : ℂ)) ξ = radialFourier (Module.finrank ℝ E) φ ‖ξ‖ := by
  have hφ' := hφ.ofReal (𝕜 := ℂ)
  simp only [RCLike.ofReal_eq_complex_ofReal, mul_comm _ (φ _), ofReal_mul, ofReal_pow] at hφ'
  rw [fourier_radial_finrank (fun t ↦ (φ t : ℂ)) hφ' hξ, radialFourier_def,
    ofReal_cpow (norm_nonneg ξ)]
  congr 1
  · push_cast
    ring_nf
  · refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [ofReal_cpow ht.le, sub_div, div_self two_ne_zero]
    push_cast
    ring

/-! ### The dimension walk -/

/-- The dimension walk for the zonal functions: the tail integral in
`TauCeti.integrableOn_and_integral_besselZonal_smul_integral_Ioi` is `I φ` for `f(s) = s φ(s)`. -/
private theorem integrableOn_and_integral_besselZonal_mul_radialIntegral {d : ℕ} (hd : d ≠ 0)
    {lam : ℂ} (hlam : lam.im = 0) {φ : ℝ → ℝ}
    (hφ : IntegrableOn (fun t ↦ t ^ (d + 1) * φ t) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (d - 1) * besselZonal d lam t * radialIntegral φ t)
        (Ioi 0) ∧
      d * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (d - 1) * besselZonal d lam t * radialIntegral φ t =
        ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (d + 1) * besselZonal (d + 2) lam s * φ s := by
  have hf : IntegrableOn (fun s : ℝ ↦ s ^ d • ((s * φ s : ℝ) : ℂ)) (Ioi 0) := by
    simp_rw [real_smul, ← ofReal_mul, ← mul_assoc, ← pow_succ]
    exact hφ.ofReal
  have h := integrableOn_and_integral_besselZonal_smul_integral_Ioi hd hlam hf
  simp only [integral_complex_ofReal, ← radialIntegral_def, smul_eq_mul] at h
  refine ⟨h.1, h.2.trans (integral_congr_ae (.of_forall fun s ↦ ?_))⟩
  push_cast
  ring

/-- If `t^{d+1} φ(t)` is integrable on `(0, ∞)` and `d ≥ 1`, then so is `t^{d-1} (I φ)(t)`, with
Wendland's operator `(I φ)(t) = ∫_t^∞ s φ(s) ds`. -/
theorem integrableOn_pow_mul_radialIntegral {d : ℕ} (hd : d ≠ 0) {φ : ℝ → ℝ}
    (hφ : IntegrableOn (fun t ↦ t ^ (d + 1) * φ t) (Ioi 0)) :
    IntegrableOn (fun t ↦ t ^ (d - 1) * radialIntegral φ t) (Ioi 0) := by
  -- at frequency `0` the zonal function is `1`
  have h := (integrableOn_and_integral_besselZonal_mul_radialIntegral hd zero_im hφ).1
  simp only [besselZonal_zero_left (Nat.one_le_iff_ne_zero.2 hd), mul_one, ← ofReal_pow,
    ← ofReal_mul] at h
  simpa only [RCLike.re_eq_complex_re, ofReal_re] using h.re

/-- One step of the dimension walk, from dimension `d + 2` to dimension `d ≥ 1`. -/
private theorem radialFourier_add_two {d : ℕ} (hd : d ≠ 0) {φ : ℝ → ℝ}
    (hφ : IntegrableOn (fun t ↦ t ^ (d + 1) * φ t) (Ioi 0)) {r : ℝ} (hr : r ≠ 0) :
    radialFourier (d + 2) φ r = 2 * π * radialFourier d (radialIntegral φ) r := by
  have hd' : (d : ℂ) / 2 ≠ 0 := div_ne_zero (Nat.cast_ne_zero.2 hd) two_ne_zero
  have hG := Gamma_natCast_div_two_ne_zero hd
  have hc : ((d + 2 : ℕ) : ℂ) / 2 = (d : ℂ) / 2 + 1 := by
    push_cast
    ring
  rw [radialFourier_eq_integral_besselZonal (by omega) φ hr,
    radialFourier_eq_integral_besselZonal hd _ hr, Nat.add_succ_sub_one,
    ← (integrableOn_and_integral_besselZonal_mul_radialIntegral hd (by simp) hφ).2, hc,
    Gamma_add_one _ hd', cpow_add _ _ (ofReal_ne_zero.2 Real.pi_ne_zero), cpow_one]
  field_simp

/-- **The dimension walk** (Wendland, Theorem 9.6 (1)). For `d ≥ 3`, a profile `φ` with
`t^{d-1} φ(t)` integrable on `(0, ∞)` and `r ≠ 0`, the `d`-dimensional radial Fourier transform of
`φ` at `r` is `2π` times the `(d - 2)`-dimensional radial Fourier transform of
`(I φ)(t) = ∫_t^∞ s φ(s) ds`. -/
theorem radialFourier_radialIntegral {d : ℕ} (hd : 3 ≤ d) {φ : ℝ → ℝ}
    (hφ : IntegrableOn (fun t ↦ t ^ (d - 1) * φ t) (Ioi 0)) {r : ℝ} (hr : r ≠ 0) :
    radialFourier d φ r = 2 * π * radialFourier (d - 2) (radialIntegral φ) r := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ d by omega)
  exact radialFourier_add_two (by omega) hφ hr

/-- **The iterated dimension walk.** For `d ≥ 1`, a profile `φ` with `t^{d+2k-1} φ(t)` integrable on
`(0, ∞)` and `r ≠ 0`, the `(d + 2k)`-dimensional radial Fourier transform of `φ` at `r` is `(2π)ᵏ`
times the `d`-dimensional radial Fourier transform of `Iᵏ φ`. -/
theorem radialFourier_iterate_radialIntegral {d : ℕ} (hd : d ≠ 0) (k : ℕ) {φ : ℝ → ℝ}
    (hφ : IntegrableOn (fun t ↦ t ^ (d + 2 * k - 1) * φ t) (Ioi 0)) {r : ℝ} (hr : r ≠ 0) :
    radialFourier (d + 2 * k) φ r =
      (2 * π) ^ k * radialFourier d (radialIntegral^[k] φ) r := by
  induction k generalizing φ with
  | zero => simp
  | succ k ih =>
    have hφ' : IntegrableOn (fun t ↦ t ^ (d + 2 * k + 1) * φ t) (Ioi 0) := hφ
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc,
      ← ih (integrableOn_pow_mul_radialIntegral (by omega) hφ')]
    exact radialFourier_add_two (by omega) hφ' hr

end TauCeti
