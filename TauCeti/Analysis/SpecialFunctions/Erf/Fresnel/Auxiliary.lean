/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Analysis.Asymptotics.Expansion.Basic
public import TauCeti.Analysis.LaplaceTransform.Ray
public import TauCeti.Analysis.SpecialFunctions.Erf.Fresnel.Basic
import TauCeti.Analysis.Complex.Sector.RealPart
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.LaplaceTransform.Basic
import TauCeti.Analysis.LaplaceTransform.OneAddSqKernel
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Values
import TauCeti.Analysis.SpecialFunctions.Erf.Fresnel.Relations
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Erfc
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.StieltjesTypeIntegrals
import TauCeti.Analysis.SpecialFunctions.Integrals.Rational.Mellin
import TauCeti.Analysis.SpecialFunctions.Pow.Sector

/-!
# The auxiliary Fresnel functions: integral representations and large-argument expansions

The auxiliary functions `f` and `g` of the Fresnel integrals are Laplace integrals in the variable
`πz²/2` (DLMF 7.7.10–7.7.11):

`f(z) = (π√2)⁻¹ ∫₀^∞ e^{−πz²t/2} / (√t (t² + 1)) dt`,
`g(z) = (π√2)⁻¹ ∫₀^∞ √t e^{−πz²t/2} / (t² + 1) dt`, for `|ph z| ≤ π/4`.

Turning the ray of integration by an angle `θ` with `|θ| < π/2`, short of the poles at `t = ±i`,
gives representations for `|2 ph z + θ| < π/2`, and together these cover the half-plane
`|ph z| < π/2`. Expanding `1/(1 + t²)` in a finite geometric series gives the expansions of DLMF
§7.12(ii), with an exact remainder. The choice `θ = −2 ph z` gives the remainder bounds, and
`θ = −ph z` the expansion in every sector `|ph z| ≤ π/2 − δ`. Through DLMF 7.5.3–7.5.4 these
expansions describe `C(z)` and `S(z)` for large `z`, for instance near their zeros.

## Main results

* `TauCeti.fresnelAuxF_eq_rayLaplace`, `TauCeti.fresnelAuxG_eq_rayLaplace`: the representations
  along a ray, for `z ≠ 0` with `|ph z| < π/2`.
* `TauCeti.fresnelAuxF_eq_integral`, `TauCeti.fresnelAuxG_eq_integral`: DLMF 7.7.10 and 7.7.11,
  including the boundary rays `ph z = ±π/4` and the point `z = 0`.
* `TauCeti.fresnelAuxF_eq_sum_add_integral`, `TauCeti.fresnelAuxG_eq_sum_add_integral`: the
  expansions with their remainders as integrals, for `z ≠ 0` with `|ph z| < π/4`
  (DLMF 7.12.4–7.12.7).
* `TauCeti.norm_fresnelAuxF_sub_sum_le`, `TauCeti.norm_fresnelAuxG_sub_sum_le`: for
  `z ≠ 0` with `|ph z| ≤ π/8` the remainder is at most the first neglected term in modulus.
* `TauCeti.norm_fresnelAuxF_sub_sum_le_div_abs_sin`,
  `TauCeti.norm_fresnelAuxG_sub_sum_le_div_abs_sin`: for `0 < |ph z| < π/4` it is at most
  `|csc (4 ph z)|` times that term.
* `TauCeti.hasAsymptoticExpansion_fresnelAuxF`, `TauCeti.hasAsymptoticExpansion_fresnelAuxG`:
  DLMF 7.12.2 and 7.12.3.

## Implementation notes

By DLMF 7.5.10, `g ± i f` is `((1 ± i)/2) e^{ζ²} erfc ζ` with `ζ = (√π/2)(1 ∓ i) z`, and
`√π erfc ζ = Γ(½, ζ²)` on the logarithmic plane. The ray form of DLMF 8.6.4 for `Γ(½, ·)`, turned by
`±π/2`, has the kernel `t^{−1/2}/(1 ± it) = t^{−1/2}(1 ∓ it)/(1 + t²)`.

## References

* *NIST Digital Library of Mathematical Functions*, 7.7.10–7.7.11, <https://dlmf.nist.gov/7.7.ii>,
  and 7.12.2–7.12.7, <https://dlmf.nist.gov/7.12.ii>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 3, Ex. 1.4, p. 67.
* N. N. Lebedev, *Special Functions and Their Applications*, Prentice-Hall, 1965, (2.4.7), p. 23.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti

/-- For `s = ±1` and `Re t > 0`, `(sit)^{−1/2} = e^{−sπi/4} t^{−1/2}`. -/
private theorem mul_sign_mul_I_cpow_neg_half {s : ℝ} (hs : s = 1 ∨ s = -1) {t : ℂ}
    (hre : 0 < t.re) :
    (t * (s * I)) ^ (-(1 / 2) : ℂ) = cexp (-(s * π / 4 * I)) * t ^ ((1 / 2 : ℂ) - 1) := by
  have hq : cexp ((s * π / 2 : ℝ) * I) = s * I := by
    simpa [mul_div_assoc] using exp_sign_mul_pi_div_two_mul_I hs
  have harg := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl hre))
  have hs' := abs_le.1 (abs_sign_mul_pi_div_two hs).le
  rw [← hq, mul_exp_mul_I_cpow_of_arg_eq
    ((arg_mul_exp_mul_I_eq_add_iff (ne_zero_of_re_pos hre)).2 (by constructor <;> linarith))]
  push_cast
  ring_nf

/-- For `s = ±1`, the Laplace integral of the kernel `t^{−1/2}/(1 + t)` of `Γ(½, ·)`, turned by
`sπ/2`, splits into the integrals for `f` and `g`. -/
private theorem rayLaplace_half_add_angle {s : ℝ} (hs : s = 1 ∨ s = -1) {θ : ℝ}
    (hθ : |θ| < π / 2) {ζ : ℂ} (hζ : |ζ.im + θ| < π / 2) :
    rayLaplace (fun t => t ^ (-(1 / 2) : ℂ) / (1 + t)) (θ + s * π / 2)
        (ζ - (s * π / 2 : ℝ) * I) =
      cexp (-(s * π / 4 * I)) *
        (rayLaplace (fun t => t ^ ((3 / 2 : ℂ) - 1) / (1 + t ^ 2)) θ ζ +
          s * I * rayLaplace (fun t => t ^ ((1 / 2 : ℂ) - 1) / (1 + t ^ 2)) θ ζ) := by
  have hj : (s * I : ℂ) ^ 2 = -1 := sign_mul_I_sq (by exact_mod_cast hs)
  have hq : cexp ((s * π / 2 : ℝ) * I) = s * I := by
    simpa [mul_div_assoc] using exp_sign_mul_pi_div_two_mul_I hs
  have hker : rayLaplace (fun t => (t * (s * I)) ^ (-(1 / 2) : ℂ) / (1 + t * (s * I))) θ ζ =
      rayLaplace (cexp (-(s * π / 4 * I)) •
        fun t => t ^ ((1 / 2 : ℂ) - 1) / (1 + t * (s * I))) θ ζ :=
    rayLaplace_congr (fun r hr => by
      rw [mul_sign_mul_I_cpow_neg_half hs (by
        rw [re_ofReal_mul, exp_ofReal_mul_I_re]
        exact mul_pos hr (Real.cos_pos_of_mem_Ioo (abs_lt.1 hθ))), Pi.smul_apply, smul_eq_mul,
        mul_div_assoc]) ζ
  rw [rayLaplace_add_angle, hq, hker, rayLaplace_const_smul,
    rayLaplace_cpow_div_one_add_mul_sign_mul_I (by norm_num) hs hθ hζ,
    show (1 / 2 + 1 : ℂ) = 3 / 2 by norm_num, smul_eq_mul, smul_eq_mul]
  linear_combination (-cexp (-(s * π / 4 * I)) *
    rayLaplace (fun t => t ^ ((3 / 2 : ℂ) - 1) / (1 + t ^ 2)) θ ζ) * hj

/-- The logarithm `L = log (π/2) + 2 log z` of `πz²/2` has imaginary part `2 ph z`. -/
private theorem im_log_add_two_mul_log (z : ℂ) :
    (Real.log (π / 2) + 2 * log z : ℂ).im = 2 * arg z := by
  rw [add_im, ofReal_im, zero_add, ← ofReal_ofNat, im_ofReal_mul, log_im]

/-- For the logarithm `L = log (π/2) + 2 log z` of `πz²/2`, `e^{L/2} = (√π/√2) z`. -/
private theorem cexp_half_mul_log {z : ℂ} (hz : z ≠ 0) :
    cexp (1 / 2 * (Real.log (π / 2) + 2 * log z)) = √π / √2 * z := by
  have hreal : Real.exp (Real.log (π / 2) / 2) = √π / √2 := by
    rw [Real.exp_half, Real.exp_log (by positivity), Real.sqrt_div Real.pi_pos.le]
  have hcomplex : cexp (Real.log (π / 2) / 2) = √π / √2 := by exact_mod_cast hreal
  rw [show (1 / 2 * (Real.log (π / 2) + 2 * log z) : ℂ) = Real.log (π / 2) / 2 + log z by ring,
    exp_add, hcomplex, exp_log hz]

/-- For `s = ±1` and the logarithm `L = log (π/2) + 2 log z` of `πz²/2`,
`e^{L/2 − sπi/4} = (√π/2)(1 − si) z`. -/
private theorem cexp_half_log_sub {s : ℝ} (hs : s = 1 ∨ s = -1) {z : ℂ} (hz : z ≠ 0) :
    cexp ((Real.log (π / 2) + 2 * log z) / 2 - s * π / 4 * I) = √π * (1 - s * I) / 2 * z := by
  have h2 : (√2 : ℂ) ≠ 0 := ofReal_sqrt_ne_zero two_pos
  have h4 : cexp (-(s * π / 4 * I)) = (1 - s * I) / √2 := by
    simpa [mul_div_assoc, sub_eq_add_neg] using
      exp_sign_mul_pi_div_four_mul_I (s := -s) (by simpa [neg_eq_iff_eq_neg, or_comm] using hs)
  rw [sub_eq_add_neg, exp_add, div_eq_inv_mul, ← one_div, cexp_half_mul_log hz, h4]
  field_simp
  linear_combination -(1 - s * I) * sq_ofReal_sqrt_two

/-- Both signs of DLMF 7.5.10, with `erfc` written as a Laplace integral along a ray. -/
private theorem fresnelAuxG_add_mul_fresnelAuxF {s : ℝ} (hs : s = 1 ∨ s = -1) {z : ℂ}
    (hz : z ≠ 0) {θ : ℝ} (hθ : |θ| < π / 2) (h : |2 * arg z + θ| < π / 2) :
    fresnelAuxG z + s * I * fresnelAuxF z =
      (π * √2 : ℂ)⁻¹ *
        (rayLaplace (fun t => t ^ ((3 / 2 : ℂ) - 1) / (1 + t ^ 2)) θ
            (Real.log (π / 2) + 2 * log z) +
          s * I * rayLaplace (fun t => t ^ ((1 / 2 : ℂ) - 1) / (1 + t ^ 2)) θ
            (Real.log (π / 2) + 2 * log z)) := by
  have hπ : (√π : ℂ) ≠ 0 := ofReal_sqrt_ne_zero Real.pi_pos
  have hπsq : (√π : ℂ) ^ 2 = π := sq_ofReal_sqrt Real.pi_pos.le
  have h2 : (√2 : ℂ) ≠ 0 := ofReal_sqrt_ne_zero two_pos
  have h4 : cexp (-(s * π / 4 * I)) = (1 - s * I) / √2 := by
    simpa [mul_div_assoc, sub_eq_add_neg] using
      exp_sign_mul_pi_div_four_mul_I (s := -s) (by simpa [neg_eq_iff_eq_neg, or_comm] using hs)
  have hj : (s * I : ℂ) ^ 2 = -1 := sign_mul_I_sq (by exact_mod_cast hs)
  set L : ℂ := Real.log (π / 2) + 2 * log z
  have hLim : L.im = 2 * arg z := im_log_add_two_mul_log z
  -- DLMF 7.5.10
  have hrel : fresnelAuxG z + s * I * fresnelAuxF z =
      (1 + s * I) / 2 * cexp ((√π * (1 - s * I) / 2 * z) ^ 2) *
        Complex.erfc (√π * (1 - s * I) / 2 * z) := by
    rcases hs with rfl | rfl
    · simpa using fresnelAuxG_add_I_mul_fresnelAuxF z
    · simpa [sub_eq_add_neg] using fresnelAuxG_sub_I_mul_fresnelAuxF z
  have hw : 2 * (L / 2 - s * π / 4 * I) = L - (s * π / 2 : ℝ) * I := by push_cast; ring
  have hwim : (2 * (L / 2 - s * π / 4 * I)).im = 2 * arg z - s * π / 2 := by
    rw [hw, sub_im, hLim, im_ofReal_mul, I_im, mul_one]
  have he : cexp (2 * (L / 2 - s * π / 4 * I)) = (√π * (1 - s * I) / 2 * z) ^ 2 := by
    rw [two_mul, exp_add, cexp_half_log_sub hs hz, sq]
  -- `erfc` through the ray form of `Γ(½, ·)`
  have hΓ := upperIncompleteGammaLog_half_two_mul_eq_erfc (L / 2 - s * π / 4 * I)
  rw [upperIncompleteGammaLog_eq_exp_neg_div_Gamma_mul_rayLaplace (a := 1 / 2)
      (θ := θ + s * π / 2) (by norm_num)
      ((abs_add_le _ _).trans_lt (by rw [abs_sign_mul_pi_div_two hs]; linarith))
      (by rw [hwim]; simpa using h), he, hw, rayLaplace_half_add_angle hs hθ (hLim ▸ h),
    cexp_half_log_sub hs hz, h4, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num,
    Gamma_one_half_eq_sqrt] at hΓ
  rw [hrel]
  generalize √π * (1 - s * I) / 2 * z = Z at hΓ ⊢
  generalize rayLaplace (fun t => t ^ ((3 / 2 : ℂ) - 1) / (1 + t ^ 2)) θ L +
    s * I * rayLaplace (fun t => t ^ ((1 / 2 : ℂ) - 1) / (1 + t ^ 2)) θ L = S at hΓ ⊢
  have hE : cexp (Z ^ 2) * cexp (-Z ^ 2) = 1 := by rw [mul_comm, exp_neg_mul_exp]
  have hc : Complex.erfc Z = cexp (-Z ^ 2) * (1 - s * I) / (π * √2) * S := by
    rw [← mul_right_inj' hπ, ← hΓ, ← hπsq]
    field_simp
  rw [hc, ← hπsq]
  field_simp
  linear_combination (1 - (s * I) ^ 2) * S * hE - S * hj

/-- **The auxiliary Fresnel function `f` as a Laplace integral along a ray.** For `z ≠ 0`,
`|θ| < π/2` and `|2 ph z + θ| < π/2`, `f(z)` is `(π√2)⁻¹` times the integral of
`e^{−πz²t/2} t^{−1/2}/(1 + t²)` along the ray `ph t = θ`. For `θ = 0` this is DLMF 7.7.10. The
integral is written with `TauCeti.rayLaplace`, at the logarithm `log (π/2) + 2 log z` of `πz²/2`. -/
theorem fresnelAuxF_eq_rayLaplace {z : ℂ} (hz : z ≠ 0) {θ : ℝ} (hθ : |θ| < π / 2)
    (h : |2 * arg z + θ| < π / 2) :
    fresnelAuxF z = (π * √2 : ℂ)⁻¹ *
      rayLaplace (fun t => t ^ ((1 / 2 : ℂ) - 1) / (1 + t ^ 2)) θ
        (Real.log (π / 2) + 2 * log z) := by
  have h₁ := fresnelAuxG_add_mul_fresnelAuxF (.inl rfl) hz hθ h
  have h₂ := fresnelAuxG_add_mul_fresnelAuxF (.inr rfl) hz hθ h
  push_cast at h₁ h₂
  linear_combination (-I / 2) * (h₁ - h₂) + (fresnelAuxF z - (π * √2 : ℂ)⁻¹ *
    rayLaplace (fun t => t ^ ((1 / 2 : ℂ) - 1) / (1 + t ^ 2)) θ
      (Real.log (π / 2) + 2 * log z)) * I_sq

/-- **The auxiliary Fresnel function `g` as a Laplace integral along a ray.** For `z ≠ 0`,
`|θ| < π/2` and `|2 ph z + θ| < π/2`, `g(z)` is `(π√2)⁻¹` times the integral of
`e^{−πz²t/2} t^{1/2}/(1 + t²)` along the ray `ph t = θ`. For `θ = 0` this is DLMF 7.7.11. The
integral is written with `TauCeti.rayLaplace`, at the logarithm `log (π/2) + 2 log z` of `πz²/2`. -/
theorem fresnelAuxG_eq_rayLaplace {z : ℂ} (hz : z ≠ 0) {θ : ℝ} (hθ : |θ| < π / 2)
    (h : |2 * arg z + θ| < π / 2) :
    fresnelAuxG z = (π * √2 : ℂ)⁻¹ *
      rayLaplace (fun t => t ^ ((3 / 2 : ℂ) - 1) / (1 + t ^ 2)) θ
        (Real.log (π / 2) + 2 * log z) := by
  have h₁ := fresnelAuxG_add_mul_fresnelAuxF (.inl rfl) hz hθ h
  have h₂ := fresnelAuxG_add_mul_fresnelAuxF (.inr rfl) hz hθ h
  push_cast at h₁ h₂
  linear_combination (h₁ + h₂) / 2

/-! ### The integrals along the positive axis -/

/-- `log (π/2) + 2 log z` is a logarithm of `πz²/2`. -/
private theorem cexp_log_add_two_mul_log {z : ℂ} (hz : z ≠ 0) :
    cexp (Real.log (π / 2) + 2 * log z) = π * z ^ 2 / 2 := by
  rw [exp_add, exp_ofReal_log (by positivity), two_mul, exp_add, exp_log hz]
  push_cast
  ring

/-- Along the positive axis, the ray integrals of `f` and `g` are Laplace integrals in `πz²/2`. -/
private theorem rayLaplace_zero_angle_eq_integral {z : ℂ} (hz : z ≠ 0) (p : ℝ) :
    rayLaplace (fun t => t ^ ((p + 1 : ℂ) - 1) / (1 + t ^ 2)) 0 (Real.log (π / 2) + 2 * log z) =
      ∫ t in Ioi (0 : ℝ), (t ^ p : ℝ) * cexp (-(π * z ^ 2 * t / 2)) / (t ^ 2 + 1) := by
  rw [rayLaplace_zero_angle, cexp_log_add_two_mul_log hz]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  rw [add_sub_cancel_right, ofReal_cpow ht.le, smul_eq_mul, add_comm (1 : ℂ),
    show (π * z ^ 2 / 2 * t : ℂ) = π * z ^ 2 * t / 2 by ring]
  ring

/-- For `−1 < p < 1`, an identity `H z = c ∫₀^∞ t^p e^{−πz²t/2}/(t² + 1) dt` with `H` continuous
extends from the open sector `|ph z| < π/4` to its closure. -/
private theorem eq_mul_integral_of_abs_im_le_re {H : ℂ → ℂ} (hH : Continuous H) (c : ℂ) {p : ℝ}
    (hp₁ : -1 < p) (hp₂ : p < 1)
    (h : EqOn H (fun z => c * ∫ t in Ioi (0 : ℝ),
      (t ^ p : ℝ) * cexp (-(π * z ^ 2 * t / 2)) / (t ^ 2 + 1)) {z | |z.im| < z.re})
    {z : ℂ} (hz : |z.im| ≤ z.re) :
    H z = c * ∫ t in Ioi (0 : ℝ), (t ^ p : ℝ) * cexp (-(π * z ^ 2 * t / 2)) / (t ^ 2 + 1) := by
  have hint : IntegrableOn (fun t : ℝ => t ^ p / (t ^ 2 + 1)) (Ioi 0) := by
    simpa using integrableOn_rpow_div_sq_add_sq (s := p + 1) (by linarith) (by linarith)
      (one_ne_zero (α := ℝ))
  -- on the closed sector `Re z² ≥ 0`, where the Laplace transform of `t^p/(t² + 1)` is continuous
  have hcont : ContinuousOn (fun z : ℂ => c * ∫ t in Ioi (0 : ℝ),
      (t ^ p : ℝ) * cexp (-(π * z ^ 2 * t / 2)) / (t ^ 2 + 1)) {z | |z.im| ≤ z.re} := by
    have hL := continuousOn_setIntegral_cexp_neg_mul_smul (c := 0)
      (q := fun t => ((t ^ p / (t ^ 2 + 1) : ℝ) : ℂ)) (by simpa using hint.ofReal (𝕜 := ℂ))
    have hmaps : MapsTo (fun w : ℂ => ((π / 2 : ℝ) : ℂ) * w ^ 2) {w | |w.im| ≤ w.re}
        {w | 0 ≤ w.re} := fun w (hw : |w.im| ≤ w.re) => by
      rw [mem_ofPred_eq, re_ofReal_mul]
      exact mul_nonneg (by positivity) ((sq_re_nonneg_iff ((abs_nonneg _).trans hw)).2 hw)
    refine continuousOn_const.mul ((hL.comp (by fun_prop) hmaps).congr fun w _ => ?_)
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [smul_eq_mul]
    push_cast
    ring_nf
  refine h.of_subset_closure hH.continuousOn hcont
    (fun w (hw : |w.im| < w.re) => hw.le) (fun w (hw : |w.im| ≤ w.re) => ?_) hz
  -- the points `w + ε`, `ε > 0`, lie in the open sector
  have hlim : Tendsto (fun ε : ℝ => w + ε) (𝓝[>] 0) (𝓝 w) := by
    have h := (show Continuous fun ε : ℝ => w + ε by fun_prop).tendsto 0
    rw [ofReal_zero, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simpa using hw.trans_lt (lt_add_of_pos_right _ hε)

/-- **DLMF 7.7.10**: for `|ph z| ≤ π/4`, written as `|Im z| ≤ Re z` (which includes `z = 0`),
`f(z) = (π√2)⁻¹ ∫₀^∞ e^{−πz²t/2} / (√t (t² + 1)) dt`. -/
theorem fresnelAuxF_eq_integral {z : ℂ} (hz : |z.im| ≤ z.re) :
    fresnelAuxF z = (π * √2 : ℂ)⁻¹ *
      ∫ t in Ioi (0 : ℝ), cexp (-(π * z ^ 2 * t / 2)) / (√t * (t ^ 2 + 1)) := by
  rw [eq_mul_integral_of_abs_im_le_re (p := -(1 / 2)) differentiable_fresnelAuxF.continuous
    (π * √2 : ℂ)⁻¹ (by norm_num) (by norm_num) (fun w hw => ?_) hz]
  · refine congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_)
    rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, ofReal_inv]
    field_simp
  · obtain ⟨hw0, harg⟩ := abs_im_lt_re_iff.1 hw
    beta_reduce
    rw [fresnelAuxF_eq_rayLaplace hw0 (θ := 0) (by simp [Real.pi_pos])
      (by rw [add_zero, abs_mul, abs_two]; linarith), ← rayLaplace_zero_angle_eq_integral hw0]
    push_cast
    norm_num

/-- **DLMF 7.7.11**: for `|ph z| ≤ π/4`, written as `|Im z| ≤ Re z` (which includes `z = 0`),
`g(z) = (π√2)⁻¹ ∫₀^∞ √t e^{−πz²t/2} / (t² + 1) dt`. -/
theorem fresnelAuxG_eq_integral {z : ℂ} (hz : |z.im| ≤ z.re) :
    fresnelAuxG z = (π * √2 : ℂ)⁻¹ *
      ∫ t in Ioi (0 : ℝ), √t * cexp (-(π * z ^ 2 * t / 2)) / (t ^ 2 + 1) := by
  rw [eq_mul_integral_of_abs_im_le_re (p := 1 / 2) differentiable_fresnelAuxG.continuous
    (π * √2 : ℂ)⁻¹ (by norm_num) (by norm_num) (fun w hw => ?_) hz]
  · simp only [Real.sqrt_eq_rpow]
  · obtain ⟨hw0, harg⟩ := abs_im_lt_re_iff.1 hw
    beta_reduce
    rw [fresnelAuxG_eq_rayLaplace hw0 (θ := 0) (by simp [Real.pi_pos])
      (by rw [add_zero, abs_mul, abs_two]; linarith), ← rayLaplace_zero_angle_eq_integral hw0]
    push_cast
    norm_num

/-! ### The large-argument expansions

`f` and `g` are treated together, as the members `j = 0` and `j = 1` of a family. The remainder of
the expansion of either after `n` terms is `±` the member `2n + j`. -/

/-- `(π√2)⁻¹ ∫ e^{−πz²t/2} t^{k − 1/2}/(1 + t²) dt` along the ray `ph t = θ`. -/
private def auxLaplace (k : ℕ) (θ : ℝ) (z : ℂ) : ℂ :=
  (π * √2 : ℂ)⁻¹ * rayLaplace (fun t => t ^ ((1 / 2 + k : ℂ) - 1) / (1 + t ^ 2)) θ
    (Real.log (π / 2) + 2 * log z)

private theorem fresnelAuxF_eq_auxLaplace {z : ℂ} (hz : z ≠ 0) {θ : ℝ} (hθ : |θ| < π / 2)
    (h : |2 * arg z + θ| < π / 2) : fresnelAuxF z = auxLaplace 0 θ z := by
  rw [fresnelAuxF_eq_rayLaplace hz hθ h, auxLaplace, Nat.cast_zero, add_zero]

private theorem fresnelAuxG_eq_auxLaplace {z : ℂ} (hz : z ≠ 0) {θ : ℝ} (hθ : |θ| < π / 2)
    (h : |2 * arg z + θ| < π / 2) : fresnelAuxG z = auxLaplace 1 θ z := by
  rw [fresnelAuxG_eq_rayLaplace hz hθ h, auxLaplace, Nat.cast_one,
    show (1 / 2 + 1 : ℂ) = 3 / 2 by norm_num]

/-- The terms of the expansion: for the logarithm `L = log (π/2) + 2 log z` of `πz²/2`,
`(π√2)⁻¹ Γ(½ + k) e^{−(½ + k)L} = (πz)⁻¹ (½)_k (πz²/2)^{−k}`. -/
private theorem mul_Gamma_mul_cexp_eq {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    (π * √2 : ℂ)⁻¹ * (Gamma (1 / 2 + k) *
        cexp (-((1 / 2 + k) * (Real.log (π / 2) + 2 * log z)))) =
      1 / (π * z) * ((ascPochhammer ℂ k).eval (1 / 2) / (π * z ^ 2 / 2) ^ k) := by
  have hπ : (√π : ℂ) ≠ 0 := ofReal_sqrt_ne_zero Real.pi_pos
  have h2 : (√2 : ℂ) ≠ 0 := ofReal_sqrt_ne_zero two_pos
  have hπsq : (√π : ℂ) ^ 2 = π := sq_ofReal_sqrt Real.pi_pos.le
  rw [Gamma_add_natCast_eq_ascPochhammer_eval_mul (ne_neg_natCast_of_re_pos (by norm_num)),
    Gamma_one_half_eq_sqrt, exp_neg, add_mul, exp_add, exp_natCast_mul,
    cexp_log_add_two_mul_log hz, cexp_half_mul_log hz, ← hπsq]
  field_simp

/-- The exponents of the expansion at `a = ½ + j`. -/
private theorem half_add_add_two_mul_eq (j m : ℕ) :
    (1 / 2 + j + 2 * m : ℂ) = 1 / 2 + (2 * m + j : ℕ) := by
  push_cast
  ring

/-- The expansion with its exact remainder. -/
private theorem auxLaplace_eq_sum_add {z : ℂ} (hz : z ≠ 0) {θ : ℝ} (hθ : |θ| < π / 2)
    (h : |2 * arg z + θ| < π / 2) (j n : ℕ) :
    auxLaplace j θ z =
      1 / (π * z) * ∑ m ∈ Finset.range n, (-1) ^ m *
          (ascPochhammer ℂ (2 * m + j)).eval (1 / 2) / (π * z ^ 2 / 2) ^ (2 * m + j) +
        (-1) ^ n * auxLaplace (2 * n + j) θ z := by
  rw [auxLaplace, rayLaplace_cpow_div_one_add_sq_eq_sum_add (a := 1 / 2 + j)
    (by rw [add_re, natCast_re]; norm_num; positivity) hθ (by rwa [im_log_add_two_mul_log]) n,
    mul_add, Finset.mul_sum, Finset.mul_sum]
  simp only [half_add_add_two_mul_eq, auxLaplace]
  congr 1
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_left_comm, mul_Gamma_mul_cexp_eq hz]
    ring
  · ring

/-- The remainder of the expansion in the notation of
`TauCeti.norm_rayLaplace_cpow_div_one_add_sq_sub_sum_le`, at `a = ½ + j`. -/
private theorem auxLaplace_sub_sum_eq {z : ℂ} (hz : z ≠ 0) (θ : ℝ) (j n : ℕ) :
    auxLaplace j θ z - 1 / (π * z) * ∑ m ∈ Finset.range n,
        (-1) ^ m * (ascPochhammer ℂ (2 * m + j)).eval (1 / 2) / (π * z ^ 2 / 2) ^ (2 * m + j) =
      (π * √2 : ℂ)⁻¹ * (rayLaplace (fun t => t ^ (((1 / 2 + j : ℝ) : ℂ) - 1) / (1 + t ^ 2)) θ
          (Real.log (π / 2) + 2 * log z) -
        ∑ m ∈ Finset.range n, (-1) ^ m * (Gamma ((1 / 2 + j : ℝ) + 2 * m) *
          cexp (-(((1 / 2 + j : ℝ) + 2 * m) * (Real.log (π / 2) + 2 * log z))))) := by
  push_cast
  rw [auxLaplace, mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [half_add_add_two_mul_eq, mul_left_comm (π * √2 : ℂ)⁻¹, mul_Gamma_mul_cexp_eq hz]
  ring

/-- The modulus of the first neglected term in the same notation. -/
private theorem norm_mul_norm_Gamma_mul_cexp_eq {z : ℂ} (hz : z ≠ 0) (j n : ℕ) :
    ‖(π * √2 : ℂ)⁻¹‖ * ‖Gamma ((1 / 2 + j : ℝ) + 2 * n) *
        cexp (-(((1 / 2 + j : ℝ) + 2 * n) * (Real.log (π / 2) + 2 * log z)))‖ =
      ‖1 / (π * z) * ((-1) ^ n * (ascPochhammer ℂ (2 * n + j)).eval (1 / 2) /
        (π * z ^ 2 / 2) ^ (2 * n + j))‖ := by
  push_cast
  rw [← norm_mul, half_add_add_two_mul_eq, mul_Gamma_mul_cexp_eq hz]
  simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- Along the positive axis the members of the family are integrals over `(0, ∞)`. -/
private theorem auxLaplace_zero_angle {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    auxLaplace k 0 z = (π * √2 : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ),
      (t ^ (k - 1 / 2 : ℝ) : ℝ) * cexp (-(π * z ^ 2 * t / 2)) / (t ^ 2 + 1) := by
  rw [← rayLaplace_zero_angle_eq_integral hz, auxLaplace]
  push_cast
  ring_nf

section Remainder

variable {H : ℂ → ℂ} {j : ℕ}

private theorem norm_sub_sum_le {z : ℂ}
    (hH : ∀ θ : ℝ, |θ| < π / 2 → |2 * arg z + θ| < π / 2 → H z = auxLaplace j θ z) (hz : z ≠ 0)
    (h : |arg z| ≤ π / 8) (n : ℕ) :
    ‖H z - 1 / (π * z) * ∑ m ∈ Finset.range n,
        (-1) ^ m * (ascPochhammer ℂ (2 * m + j)).eval (1 / 2) / (π * z ^ 2 / 2) ^ (2 * m + j)‖ ≤
      ‖1 / (π * z) *
        ((-1) ^ n * (ascPochhammer ℂ (2 * n + j)).eval (1 / 2) /
          (π * z ^ 2 / 2) ^ (2 * n + j))‖ := by
  have habs : |2 * arg z| = 2 * |arg z| := by rw [abs_mul, abs_two]
  have hb := norm_rayLaplace_neg_im_cpow_div_one_add_sq_sub_sum_le (a := 1 / 2 + j)
    (by positivity) (ζ := Real.log (π / 2) + 2 * log z)
    (by rw [im_log_add_two_mul_log]; linarith) n
  rw [im_log_add_two_mul_log] at hb
  rw [hH (-(2 * arg z)) (by rw [abs_neg]; linarith [Real.pi_pos]) (by simp [Real.pi_pos]),
    auxLaplace_sub_sum_eq hz, norm_mul, ← norm_mul_norm_Gamma_mul_cexp_eq hz]
  gcongr

private theorem norm_sub_sum_le_div_abs_sin {z : ℂ}
    (hH : ∀ θ : ℝ, |θ| < π / 2 → |2 * arg z + θ| < π / 2 → H z = auxLaplace j θ z)
    (hz : arg z ≠ 0) (h : |arg z| < π / 4) (n : ℕ) :
    ‖H z - 1 / (π * z) * ∑ m ∈ Finset.range n,
        (-1) ^ m * (ascPochhammer ℂ (2 * m + j)).eval (1 / 2) / (π * z ^ 2 / 2) ^ (2 * m + j)‖ ≤
      ‖1 / (π * z) *
        ((-1) ^ n * (ascPochhammer ℂ (2 * n + j)).eval (1 / 2) / (π * z ^ 2 / 2) ^ (2 * n + j))‖ /
        |Real.sin (4 * arg z)| := by
  have hz0 : z ≠ 0 := fun h0 => hz (by simp [h0])
  have habs : |2 * arg z| = 2 * |arg z| := by rw [abs_mul, abs_two]
  have hb := norm_rayLaplace_neg_im_cpow_div_one_add_sq_sub_sum_le_div_abs_sin (a := 1 / 2 + j)
    (by positivity) (ζ := Real.log (π / 2) + 2 * log z)
    (by rw [im_log_add_two_mul_log]; exact mul_ne_zero two_ne_zero hz)
    (by rw [im_log_add_two_mul_log]; linarith) n
  rw [im_log_add_two_mul_log, ← mul_assoc, show (2 * 2 : ℝ) = 4 by norm_num] at hb
  rw [hH (-(2 * arg z)) (by rw [abs_neg]; linarith) (by simp [Real.pi_pos]),
    auxLaplace_sub_sum_eq hz0, norm_mul, ← norm_mul_norm_Gamma_mul_cexp_eq hz0, mul_div_assoc]
  gcongr

/-- The expansion in the sector: on the ray `θ = −ph z` the bounds are uniform. -/
private theorem hasAsymptoticExpansion_of_eq_auxLaplace
    (hH : ∀ z : ℂ, z ≠ 0 → ∀ θ : ℝ, |θ| < π / 2 → |2 * arg z + θ| < π / 2 →
      H z = auxLaplace j θ z) {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (Bornology.cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 2 - δ})
      (fun m z => 1 / (π * z) * ((π * z ^ 2 / 2) ^ (2 * m + j))⁻¹)
      (fun m => (-1) ^ m * (ascPochhammer ℂ (2 * m + j)).eval (1 / 2)) H := by
  refine .of_isBigO fun n => ?_
  -- it suffices to treat small `δ`
  obtain ⟨η, hη, hηδ, hηπ⟩ : ∃ η > 0, η ≤ δ ∧ η ≤ π / 4 :=
    ⟨min δ (π / 4), lt_min hδ (by positivity), min_le_left _ _, min_le_right _ _⟩
  set c : ℂ := (ascPochhammer ℂ (2 * n + j)).eval (1 / 2)
  refine .of_bound ((Real.sin (2 * η))⁻¹ * Real.sin η ^ (-(1 / 2 + j + 2 * n : ℝ)) * ‖c‖) ?_
  filter_upwards [mem_inf_of_left (Bornology.eventually_ne_cobounded (0 : ℂ)),
    mem_inf_of_right (mem_principal_self _)] with z hz0 (hz : |arg z| ≤ π / 2 - δ)
  have habs : |2 * arg z| = 2 * |arg z| := by rw [abs_mul, abs_two]
  have hhalf (x : ℝ) : 2 * x / 2 = x := mul_div_cancel_left₀ x two_ne_zero
  have hb := norm_rayLaplace_neg_im_div_two_cpow_div_one_add_sq_sub_sum_le (a := 1 / 2 + j)
    (by positivity) (δ := 2 * η) (by linarith) (by linarith [Real.pi_pos])
    (ζ := Real.log (π / 2) + 2 * log z) (by rw [im_log_add_two_mul_log]; linarith) n
  rw [im_log_add_two_mul_log, hhalf, hhalf] at hb
  have hsum : ∑ m ∈ Finset.range n, (1 / (π * z) * ((π * z ^ 2 / 2) ^ (2 * m + j))⁻¹) •
      ((-1) ^ m * (ascPochhammer ℂ (2 * m + j)).eval (1 / 2)) =
      1 / (π * z) * ∑ m ∈ Finset.range n, (-1) ^ m *
        (ascPochhammer ℂ (2 * m + j)).eval (1 / 2) / (π * z ^ 2 / 2) ^ (2 * m + j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [smul_eq_mul]; ring
  rw [hsum, hH z hz0 (-arg z) (by rw [abs_neg]; linarith)
    (by rw [two_mul, add_neg_cancel_right]; linarith), auxLaplace_sub_sum_eq hz0, norm_mul]
  refine (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq ?_
  rw [mul_left_comm, norm_mul_norm_Gamma_mul_cexp_eq hz0]
  simp only [norm_mul, norm_div, norm_inv, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  ring

end Remainder

/-- **DLMF 7.12.4 with 7.12.6**: for `z ≠ 0` with `|ph z| < π/4`, written as `|Im z| < Re z`,
`f(z) = (πz)⁻¹ ∑_{m<n} (−1)^m (½)_{2m} (πz²/2)^{−2m} + R_n(z)` with
`R_n(z) = ((−1)ⁿ/(π√2)) ∫₀^∞ e^{−πz²t/2} t^{2n−1/2}/(t² + 1) dt`. -/
theorem fresnelAuxF_eq_sum_add_integral {z : ℂ} (hz : |z.im| < z.re) (n : ℕ) :
    fresnelAuxF z =
      1 / (π * z) * ∑ m ∈ Finset.range n,
          (-1) ^ m * (ascPochhammer ℂ (2 * m)).eval (1 / 2) / (π * z ^ 2 / 2) ^ (2 * m) +
        (-1) ^ n * ((π * √2 : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ),
          (t ^ (2 * n - 1 / 2 : ℝ) : ℝ) * cexp (-(π * z ^ 2 * t / 2)) / (t ^ 2 + 1)) := by
  obtain ⟨hz0, harg⟩ := abs_im_lt_re_iff.1 hz
  have hθ : |(0 : ℝ)| < π / 2 := by simp [Real.pi_pos]
  have h : |2 * arg z + 0| < π / 2 := by rw [add_zero, abs_mul, abs_two]; linarith
  rw [fresnelAuxF_eq_auxLaplace hz0 hθ h, auxLaplace_eq_sum_add hz0 hθ h 0 n,
    auxLaplace_zero_angle hz0,
    show ((2 * n + 0 : ℕ) - 1 / 2 : ℝ) = 2 * n - 1 / 2 by push_cast; ring]
  simp only [add_zero]

/-- **DLMF 7.12.5 with 7.12.7**: for `z ≠ 0` with `|ph z| < π/4`, written as `|Im z| < Re z`,
`g(z) = (πz)⁻¹ ∑_{m<n} (−1)^m (½)_{2m+1} (πz²/2)^{−2m−1} + R_n(z)` with
`R_n(z) = ((−1)ⁿ/(π√2)) ∫₀^∞ e^{−πz²t/2} t^{2n+1/2}/(t² + 1) dt`. -/
theorem fresnelAuxG_eq_sum_add_integral {z : ℂ} (hz : |z.im| < z.re) (n : ℕ) :
    fresnelAuxG z =
      1 / (π * z) * ∑ m ∈ Finset.range n,
          (-1) ^ m * (ascPochhammer ℂ (2 * m + 1)).eval (1 / 2) / (π * z ^ 2 / 2) ^ (2 * m + 1) +
        (-1) ^ n * ((π * √2 : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ),
          (t ^ (2 * n + 1 / 2 : ℝ) : ℝ) * cexp (-(π * z ^ 2 * t / 2)) / (t ^ 2 + 1)) := by
  obtain ⟨hz0, harg⟩ := abs_im_lt_re_iff.1 hz
  have hθ : |(0 : ℝ)| < π / 2 := by simp [Real.pi_pos]
  have h : |2 * arg z + 0| < π / 2 := by rw [add_zero, abs_mul, abs_two]; linarith
  rw [fresnelAuxG_eq_auxLaplace hz0 hθ h, auxLaplace_eq_sum_add hz0 hθ h 1 n,
    auxLaplace_zero_angle hz0,
    show ((2 * n + 1 : ℕ) - 1 / 2 : ℝ) = 2 * n + 1 / 2 by push_cast; ring]

/-- **The remainder of the expansion of `f` in `|ph z| ≤ π/8`, `z ≠ 0`,** (DLMF §7.12(ii)) is
bounded in modulus by the first neglected term. -/
theorem norm_fresnelAuxF_sub_sum_le {z : ℂ} (hz : z ≠ 0) (h : |arg z| ≤ π / 8) (n : ℕ) :
    ‖fresnelAuxF z - 1 / (π * z) * ∑ m ∈ Finset.range n,
        (-1) ^ m * (ascPochhammer ℂ (2 * m)).eval (1 / 2) / (π * z ^ 2 / 2) ^ (2 * m)‖ ≤
      ‖1 / (π * z) *
        ((-1) ^ n * (ascPochhammer ℂ (2 * n)).eval (1 / 2) / (π * z ^ 2 / 2) ^ (2 * n))‖ :=
  norm_sub_sum_le (j := 0) (fun _ => fresnelAuxF_eq_auxLaplace hz) hz h n

/-- **The remainder of the expansion of `f` in `0 < |ph z| < π/4`** (DLMF §7.12(ii)) is bounded in
modulus by `|csc (4 ph z)|` times the first neglected term. For `|ph z| ≤ π/8` the bound
`TauCeti.norm_fresnelAuxF_sub_sum_le` is better. -/
theorem norm_fresnelAuxF_sub_sum_le_div_abs_sin {z : ℂ} (hz : arg z ≠ 0) (h : |arg z| < π / 4)
    (n : ℕ) :
    ‖fresnelAuxF z - 1 / (π * z) * ∑ m ∈ Finset.range n,
        (-1) ^ m * (ascPochhammer ℂ (2 * m)).eval (1 / 2) / (π * z ^ 2 / 2) ^ (2 * m)‖ ≤
      ‖1 / (π * z) *
        ((-1) ^ n * (ascPochhammer ℂ (2 * n)).eval (1 / 2) / (π * z ^ 2 / 2) ^ (2 * n))‖ /
        |Real.sin (4 * arg z)| :=
  norm_sub_sum_le_div_abs_sin (j := 0)
    (fun _ => fresnelAuxF_eq_auxLaplace fun h0 => hz (by simp [h0])) hz h n

/-- **The remainder of the expansion of `g` in `|ph z| ≤ π/8`, `z ≠ 0`,** (DLMF §7.12(ii)) is
bounded in modulus by the first neglected term. -/
theorem norm_fresnelAuxG_sub_sum_le {z : ℂ} (hz : z ≠ 0) (h : |arg z| ≤ π / 8) (n : ℕ) :
    ‖fresnelAuxG z - 1 / (π * z) * ∑ m ∈ Finset.range n,
        (-1) ^ m * (ascPochhammer ℂ (2 * m + 1)).eval (1 / 2) / (π * z ^ 2 / 2) ^ (2 * m + 1)‖ ≤
      ‖1 / (π * z) *
        ((-1) ^ n * (ascPochhammer ℂ (2 * n + 1)).eval (1 / 2) / (π * z ^ 2 / 2) ^ (2 * n + 1))‖ :=
  norm_sub_sum_le (j := 1) (fun _ => fresnelAuxG_eq_auxLaplace hz) hz h n

/-- **The remainder of the expansion of `g` in `0 < |ph z| < π/4`** (DLMF §7.12(ii)) is bounded in
modulus by `|csc (4 ph z)|` times the first neglected term. For `|ph z| ≤ π/8` the bound
`TauCeti.norm_fresnelAuxG_sub_sum_le` is better. -/
theorem norm_fresnelAuxG_sub_sum_le_div_abs_sin {z : ℂ} (hz : arg z ≠ 0) (h : |arg z| < π / 4)
    (n : ℕ) :
    ‖fresnelAuxG z - 1 / (π * z) * ∑ m ∈ Finset.range n,
        (-1) ^ m * (ascPochhammer ℂ (2 * m + 1)).eval (1 / 2) / (π * z ^ 2 / 2) ^ (2 * m + 1)‖ ≤
      ‖1 / (π * z) *
        ((-1) ^ n * (ascPochhammer ℂ (2 * n + 1)).eval (1 / 2) / (π * z ^ 2 / 2) ^ (2 * n + 1))‖ /
        |Real.sin (4 * arg z)| :=
  norm_sub_sum_le_div_abs_sin (j := 1)
    (fun _ => fresnelAuxG_eq_auxLaplace fun h0 => hz (by simp [h0])) hz h n

/-- **DLMF 7.12.2**: `f(z) ∼ (πz)⁻¹ ∑ (−1)^m (½)_{2m} (πz²/2)^{−2m}` as `z → ∞` in
`|ph z| ≤ π/2 − δ`. -/
theorem hasAsymptoticExpansion_fresnelAuxF {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (Bornology.cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 2 - δ})
      (fun m z => 1 / (π * z) * ((π * z ^ 2 / 2) ^ (2 * m))⁻¹)
      (fun m => (-1) ^ m * (ascPochhammer ℂ (2 * m)).eval (1 / 2)) fresnelAuxF :=
  hasAsymptoticExpansion_of_eq_auxLaplace (j := 0)
    (fun _ hz _ => fresnelAuxF_eq_auxLaplace hz) hδ

/-- **DLMF 7.12.3**: `g(z) ∼ (πz)⁻¹ ∑ (−1)^m (½)_{2m+1} (πz²/2)^{−2m−1}` as `z → ∞` in
`|ph z| ≤ π/2 − δ`. -/
theorem hasAsymptoticExpansion_fresnelAuxG {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (Bornology.cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 2 - δ})
      (fun m z => 1 / (π * z) * ((π * z ^ 2 / 2) ^ (2 * m + 1))⁻¹)
      (fun m => (-1) ^ m * (ascPochhammer ℂ (2 * m + 1)).eval (1 / 2)) fresnelAuxG :=
  hasAsymptoticExpansion_of_eq_auxLaplace (j := 1)
    (fun _ hz _ => fresnelAuxG_eq_auxLaplace hz) hδ

end TauCeti
