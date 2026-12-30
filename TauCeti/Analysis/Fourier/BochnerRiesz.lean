/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.SpecialFunctions.Bessel.J.Normalized
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.SpecialFunctions.Beta.OneSubSq
import TauCeti.Analysis.SpecialFunctions.Bessel.J.Sonine
import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Fourier
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Bochner–Riesz functions and their Fourier transform

For a complex exponent `a`, the Bochner–Riesz function on a finite-dimensional real inner product
space `V` of dimension `n` is `m_a(x) = (1 - ‖x‖²)^a` on the open unit ball and `0` outside it.
On the ball the base is a positive real, so the complex power is the principal one; for `a = 0` it
is the indicator of the open unit ball.

For `Re a > -1` the function `m_a` is integrable, and its integral, the value of its Fourier
transform at the origin, is

`𝓕 m_a(0) = ∫ m_a = π^{n/2} Γ(a + 1) / Γ(n/2 + a + 1)`.

In polar coordinates (`TauCeti.setIntegral_ball_fun_norm_addHaar`), `∫ m_a` is `n |B|` times the
radial integral
`∫₀¹ (1 - r²)^a r^{n-1} dr = Γ(n/2) Γ(a + 1) / (2 Γ(n/2 + a + 1))`
(`Complex.integral_one_sub_sq_cpow_mul_pow`), where `|B| = π^{n/2} / Γ(n/2 + 1)` is the volume of
the unit ball. In dimension `0` both sides are `1`.

Away from the origin the transform is a Bessel function:

`𝓕 m_a(ξ) = Γ(a + 1) π^{-a} J_{n/2+a}(2π‖ξ‖) ‖ξ‖^{-n/2-a}` for `ξ ≠ 0`.

The radial Fourier transform (`TauCeti.fourier_radial_eq_integral_besselZonal`) writes `𝓕 m_a(ξ)`
as the sphere area times `∫₀¹ (1 - r²)^a r^{n-1} 𝔧_{n/2-1}(2π‖ξ‖ r) dr`, with the normalized Bessel
function `𝔧_ν` (`TauCeti.besselJNormalized`), and Sonine's first finite integral
(`TauCeti.integral_one_sub_sq_cpow_mul_cpow_mul_besselJNormalized`) evaluates this as a multiple
of `𝔧_{n/2+a}(2π‖ξ‖)`. For `a = 0` it gives the transform `J_{n/2}(2π‖ξ‖) / ‖ξ‖^{n/2}` of the
indicator of the unit ball.

## Main definitions

* `TauCeti.bochnerRiesz a`: the Bochner–Riesz function `m_a`.

## Main results

* `TauCeti.bochnerRiesz_of_norm_lt_one`, `TauCeti.bochnerRiesz_of_one_le_norm`,
  `TauCeti.bochnerRiesz_apply_zero`, `TauCeti.bochnerRiesz_zero_left`: evaluation.
* `TauCeti.norm_bochnerRiesz_of_norm_lt_one`: `‖m_a(x)‖ = (1 - ‖x‖²)^{Re a}` on the open ball.
* `TauCeti.integrable_bochnerRiesz`: `m_a` is integrable for `Re a > -1`.
* `TauCeti.integral_bochnerRiesz`, `TauCeti.fourier_bochnerRiesz_zero`:
  `𝓕 m_a(0) = ∫ m_a = π^{n/2} Γ(a + 1) / Γ(n/2 + a + 1)` for `Re a > -1`.
* `TauCeti.fourier_bochnerRiesz_eq_besselJNormalized`: for `Re a > -1` and every `ξ`,
  `𝓕 m_a(ξ) = π^{n/2} Γ(a + 1) / Γ(n/2 + a + 1) 𝔧_{n/2+a}(2π‖ξ‖)`.
* `TauCeti.fourier_bochnerRiesz`: the Bessel form of the transform for `ξ ≠ 0`.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249, 2014, Appendix B.5,
  pp. 577–578.
* B. Braams, `lean-SFIT`, files `SFIT/Fourier/Basic/Kernels.lean` (`bochnerRiesz` and its
  evaluation lemmas) and `SFIT/Fourier/BochnerRiesz.lean` (`integrable_bochnerRiesz`,
  `integral_bochnerRiesz`, `fourier_bochnerRiesz_zero`), <https://github.com/bjbraams/lean-SFIT>:
  the definition and the polar coordinate proofs are adapted from there.
-/

public section

noncomputable section

open MeasureTheory Module Set
open scoped Real FourierTransform

namespace TauCeti

section Seminormed

variable {V : Type*} [SeminormedAddCommGroup V]

/-- **The Bochner–Riesz function** `m_a(x) = (1 - ‖x‖²)^a` on the open unit ball and `0` outside,
for a complex exponent `a`. On the ball the base is a positive real, so the complex power is the
principal one. For `a = 0` it is the indicator of the open unit ball. -/
def bochnerRiesz (a : ℂ) : V → ℂ :=
  (Metric.ball (0 : V) 1).indicator fun x => ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) ^ a

/-- The defining formula of the Bochner–Riesz function. -/
theorem bochnerRiesz_def (a : ℂ) :
    bochnerRiesz (V := V) a =
      (Metric.ball (0 : V) 1).indicator fun x => ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) ^ a :=
  (rfl)

/-- On the open unit ball, `m_a(x) = (1 - ‖x‖²)^a`. -/
@[simp]
theorem bochnerRiesz_of_norm_lt_one (a : ℂ) {x : V} (hx : ‖x‖ < 1) :
    bochnerRiesz a x = ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) ^ a := by
  rw [bochnerRiesz_def, indicator_of_mem (mem_ball_zero_iff.2 hx)]

/-- Outside the open unit ball, `m_a(x) = 0`. -/
@[simp]
theorem bochnerRiesz_of_one_le_norm (a : ℂ) {x : V} (hx : 1 ≤ ‖x‖) : bochnerRiesz a x = 0 := by
  rw [bochnerRiesz_def, indicator_of_notMem (by simpa using hx)]

/-- `m_a(0) = 1` for every exponent `a`. This is not a `simp` lemma: `simp` proves it from
`bochnerRiesz_of_norm_lt_one`. -/
theorem bochnerRiesz_apply_zero (a : ℂ) : bochnerRiesz a (0 : V) = 1 := by
  rw [bochnerRiesz_of_norm_lt_one a (by simp)]
  simp

/-- For `a = 0` the Bochner–Riesz function is the indicator of the open unit ball. -/
@[simp]
theorem bochnerRiesz_zero_left :
    bochnerRiesz (V := V) 0 = (Metric.ball (0 : V) 1).indicator fun _ => 1 := by
  simp only [bochnerRiesz_def, Complex.cpow_zero]

/-- On the open unit ball, `‖m_a(x)‖ = (1 - ‖x‖²)^{Re a}`. -/
theorem norm_bochnerRiesz_of_norm_lt_one (a : ℂ) {x : V} (hx : ‖x‖ < 1) :
    ‖bochnerRiesz a x‖ = (1 - ‖x‖ ^ 2) ^ a.re := by
  have hpos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  rw [bochnerRiesz_of_norm_lt_one a hx, Complex.norm_cpow_eq_rpow_re_of_pos hpos]

/-- The Bochner–Riesz function is the radial profile `(1 - r²)^a`, cut off at `r = 1`, composed
with the norm. -/
theorem bochnerRiesz_eq_indicator_comp_norm (a : ℂ) (x : V) :
    bochnerRiesz a x = (Iio (1 : ℝ)).indicator (fun r => ((1 - r ^ 2 : ℝ) : ℂ) ^ a) ‖x‖ := by
  rw [bochnerRiesz_def]
  by_cases hx : ‖x‖ < 1
  · rw [indicator_of_mem (mem_ball_zero_iff.2 hx), indicator_of_mem (mem_Iio.2 hx)]
  · rw [indicator_of_notMem (by simpa using hx), indicator_of_notMem (by simpa using hx)]

end Seminormed

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The radial integrand of `m_a` in polar coordinates of dimension `m + 1`, as the integrand
`(1 - r²)^a r^m` of the Beta moments. -/
private theorem pow_smul_ofReal_one_sub_sq_cpow (a : ℂ) (m : ℕ) :
    (fun r : ℝ => r ^ m • ((1 - r ^ 2 : ℝ) : ℂ) ^ a) =
      fun r : ℝ => (1 - (r : ℂ) ^ 2) ^ a * (r : ℂ) ^ m := by
  funext r
  simp [mul_comm]

/-- **Integrability of the Bochner–Riesz function** for `Re a > -1`. -/
theorem integrable_bochnerRiesz {a : ℂ} (ha : -1 < a.re) :
    Integrable (bochnerRiesz (V := V) a) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · have : IsFiniteMeasure (volume : Measure V) :=
      ⟨by rw [volume_eq_one_of_subsingleton univ_nonempty]; exact ENNReal.one_lt_top⟩
    exact .of_subsingleton
  rw [bochnerRiesz_def, integrable_indicator_iff measurableSet_ball,
    integrableOn_fun_norm_addHaar volume (f := fun r => ((1 - r ^ 2 : ℝ) : ℂ) ^ a),
    pow_smul_ofReal_one_sub_sq_cpow, ← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  exact (Complex.intervalIntegrable_one_sub_sq_cpow ha).mul_continuousOn (by fun_prop)

/-- **The integral of the Bochner–Riesz function**: for `Re a > -1`,
`∫ m_a = π^{n/2} Γ(a + 1) / Γ(n/2 + a + 1)`, with `n = dim V`. -/
theorem integral_bochnerRiesz {a : ℂ} (ha : -1 < a.re) :
    ∫ x, bochnerRiesz (V := V) a x = (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) *
      Complex.Gamma (a + 1) / Complex.Gamma ((finrank ℝ V : ℂ) / 2 + a + 1) := by
  have hΓ : Complex.Gamma (a + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re]; linarith)
  rcases subsingleton_or_nontrivial V with hV | hV
  · have : Unique V := uniqueOfSubsingleton 0
    rw [integral_unique, measureReal_def, volume_eq_one_of_subsingleton univ_nonempty,
      finrank_zero_of_subsingleton, Subsingleton.elim (default : V) 0]
    simp [div_self hΓ]
  -- polar coordinates: `∫ m_a = n |B| ∫₀¹ (1 - r²)^a r^{n-1} dr`
  set n := finrank ℝ V with hn_def
  have hn : n ≠ 0 := finrank_pos.ne'
  have hm : ((n - 1 : ℕ) : ℂ) + 1 = n := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hn), Nat.cast_one, sub_add_cancel]
  rw [bochnerRiesz_def, integral_indicator measurableSet_ball,
    setIntegral_ball_fun_norm_addHaar fun r => ((1 - r ^ 2 : ℝ) : ℂ) ^ a,
    pow_smul_ofReal_one_sub_sq_cpow, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, Complex.integral_one_sub_sq_cpow_mul_pow ha,
    nsmul_eq_mul, volume_real_unitBall, Complex.real_smul, ← hn_def, hm]
  -- the volume `|B| = π^{n/2} / Γ(n/2 + 1)` of the unit ball, and `Γ(n/2 + 1) = (n/2) Γ(n/2)`
  have hhalf : (n : ℂ) / 2 ≠ 0 := by simp [hn]
  have hΓn : Complex.Gamma ((n : ℂ) / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos <| by
    simp only [Complex.div_ofNat_re, Complex.natCast_re]
    positivity
  rw [Complex.ofReal_div, Complex.ofReal_cpow Real.pi_pos.le, ← Complex.Gamma_ofReal]
  push_cast
  rw [Complex.Gamma_add_one _ hhalf, add_assoc]
  field_simp

/-- **The value at the origin of the Fourier transform of the Bochner–Riesz function**: for
`Re a > -1`, `𝓕 m_a(0) = ∫ m_a = π^{n/2} Γ(a + 1) / Γ(n/2 + a + 1)`, with `n = dim V`. For
`a = 0` this is the volume `π^{n/2} / Γ(n/2 + 1)` of the unit ball. -/
theorem fourier_bochnerRiesz_zero {a : ℂ} (ha : -1 < a.re) :
    𝓕 (bochnerRiesz (V := V) a) 0 = (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) *
      Complex.Gamma (a + 1) / Complex.Gamma ((finrank ℝ V : ℂ) / 2 + a + 1) := by
  rw [Real.fourier_apply_zero, integral_bochnerRiesz ha]

/-- In polar coordinates the Fourier transform of `m_a` on a space of dimension `n ≥ 1` is the
sphere area `2π^{n/2}/Γ(n/2)` times the integral in Sonine's first finite integral with
`μ = n/2 - 1` and `z = 2π‖ξ‖`. -/
private theorem fourier_bochnerRiesz_eq_intervalIntegral [Nontrivial V] {a : ℂ} (ha : -1 < a.re)
    (ξ : V) :
    𝓕 (bochnerRiesz (V := V) a) ξ =
      ((2 * π ^ ((finrank ℝ V : ℝ) / 2) / Real.Gamma ((finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
        ∫ r in (0 : ℝ)..1, (1 - (r : ℂ) ^ 2) ^ a *
          (r : ℂ) ^ (2 * ((finrank ℝ V : ℂ) / 2 - 1) + 1) *
            besselJNormalized ((finrank ℝ V : ℂ) / 2 - 1) ((2 * π * ‖ξ‖ : ℂ) * r) := by
  set n := finrank ℝ V with hn_def
  have hn : n ≠ 0 := finrank_pos.ne'
  set φ : ℝ → ℂ := (Iio (1 : ℝ)).indicator fun r => ((1 - r ^ 2 : ℝ) : ℂ) ^ a with hφ_def
  have hfun : bochnerRiesz (V := V) a = fun x => φ ‖x‖ :=
    funext (bochnerRiesz_eq_indicator_comp_norm a)
  have hφ : IntegrableOn (fun r : ℝ => φ r * r ^ (n - 1)) (Ioi 0) := by
    have h := (integrable_fun_norm_addHaar (volume : Measure V) (f := φ)).1
      (hfun ▸ integrable_bochnerRiesz ha)
    simpa only [Complex.real_smul, Complex.ofReal_pow, mul_comm] using h
  -- the zonal form of the radial transform, cut off at `r = 1`
  rw [hfun, fourier_radial_eq_integral_besselZonal φ hφ ξ, toSphere_volume_apply_univ,
    ENNReal.toReal_ofReal (by positivity), ← hn_def,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun r hr => by
        rw [hφ_def, indicator_of_notMem (fun h => hr.2 ⟨hr.1, (mem_Iio.1 h).le⟩), zero_mul,
          mul_zero],
    ← intervalIntegral.integral_of_le zero_le_one]
  -- on `(0, 1)` the zonal function is `𝔧_{n/2-1}` and `r^{n-1} = r^{2(n/2-1)+1}`
  refine congrArg _ (intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun r hr => ?_)
  have hpow : 2 * ((n : ℂ) / 2 - 1) + 1 = ((n - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hn), Nat.cast_one]
    ring
  have harg : ((2 * π * ‖ξ‖ : ℝ) : ℂ) * r = (2 * π : ℂ) * ((‖ξ‖ * r : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hφ_def, indicator_of_mem (mem_Iio.2 hr.2), hpow, Complex.cpow_natCast,
    ← besselJNormalized_natCast_div_two_sub_one, ← harg]
  push_cast
  ring

/-- **The Fourier transform of the Bochner–Riesz function, normalized form**: for `Re a > -1` and
every `ξ`, with `n = dim V`,
`𝓕 m_a(ξ) = π^{n/2} Γ(a + 1) / Γ(n/2 + a + 1) 𝔧_{n/2+a}(2π‖ξ‖)`,
where `𝔧_ν` is the normalized Bessel function `TauCeti.besselJNormalized`, an entire function
with `𝔧_ν(0) = 1`. At `ξ = 0` this is `TauCeti.fourier_bochnerRiesz_zero`. -/
theorem fourier_bochnerRiesz_eq_besselJNormalized {a : ℂ} (ha : -1 < a.re) (ξ : V) :
    𝓕 (bochnerRiesz (V := V) a) ξ = (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) *
      Complex.Gamma (a + 1) / Complex.Gamma ((finrank ℝ V : ℂ) / 2 + a + 1) *
        besselJNormalized ((finrank ℝ V : ℂ) / 2 + a) (2 * π * ‖ξ‖) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · have hΓ : Complex.Gamma ((finrank ℝ V : ℂ) / 2 + a + 1) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos <| by
        simp only [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re, Complex.one_re]
        linarith [(finrank ℝ V).cast_nonneg (α := ℝ)]
    rw [Subsingleton.elim ξ 0, fourier_bochnerRiesz_zero ha, norm_zero, Complex.ofReal_zero,
      mul_zero, besselJNormalized_zero_right hΓ, mul_one]
  set n := finrank ℝ V with hn_def
  have hn : n ≠ 0 := finrank_pos.ne'
  have hμ : -1 < ((n : ℂ) / 2 - 1).re := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.natCast_re, Complex.one_re]
    linarith
  -- Sonine's integral, after which the sphere area `2π^{n/2}/Γ(n/2)` cancels `Γ(n/2)` and `2`
  rw [fourier_bochnerRiesz_eq_intervalIntegral ha,
    integral_one_sub_sq_cpow_mul_cpow_mul_besselJNormalized hμ ha, ← hn_def]
  have hΓn : Complex.Gamma ((n : ℂ) / 2) ≠ 0 := Complex.Gamma_natCast_div_two_ne_zero hn
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_cpow Real.pi_pos.le,
    ← Complex.Gamma_ofReal]
  push_cast
  rw [show (n : ℂ) / 2 - 1 + 1 = n / 2 by ring,
    show (n : ℂ) / 2 - 1 + a + 2 = n / 2 + a + 1 by ring,
    show (n : ℂ) / 2 - 1 + a + 1 = n / 2 + a by ring]
  field_simp

/-- **The Fourier transform of the Bochner–Riesz function**: for `Re a > -1` and `ξ ≠ 0`, with
`n = dim V`, `𝓕 m_a(ξ) = Γ(a + 1) π^{-a} J_{n/2+a}(2π‖ξ‖) ‖ξ‖^{-n/2-a}`. For `a = 0` this is the
transform `J_{n/2}(2π‖ξ‖) / ‖ξ‖^{n/2}` of the indicator of the open unit ball. -/
theorem fourier_bochnerRiesz {a : ℂ} (ha : -1 < a.re) {ξ : V} (hξ : ξ ≠ 0) :
    𝓕 (bochnerRiesz (V := V) a) ξ = Complex.Gamma (a + 1) / (π : ℂ) ^ a *
      Complex.besselJ ((finrank ℝ V : ℂ) / 2 + a) (2 * π * ‖ξ‖) /
        (‖ξ‖ : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + a) := by
  set s : ℂ := (finrank ℝ V : ℂ) / 2 + a with hs
  have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hz : (2 * π * ‖ξ‖ : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 2 * π * ‖ξ‖ := by positivity
    exact_mod_cast this.ne'
  have hΓ : Complex.Gamma (s + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos <| by
    simp only [hs, Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re, Complex.one_re]
    linarith [(finrank ℝ V).cast_nonneg (α := ℝ)]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hnorm : (‖ξ‖ : ℂ) ^ s ≠ 0 :=
    Complex.cpow_ne_zero_iff.2 (Or.inl (Complex.ofReal_ne_zero.2 hξ0.ne'))
  rw [fourier_bochnerRiesz_eq_besselJNormalized ha, ← hs, besselJNormalized_eq_mul_besselJ _ hz]
  -- `(π‖ξ‖)^{-s} = π^{-s} ‖ξ‖^{-s}`, and `π^{n/2} π^{-s} = π^{-a}`
  have hsplit : (2 * π * ‖ξ‖ / 2 : ℂ) ^ (-s) = ((π : ℂ) ^ s)⁻¹ * ((‖ξ‖ : ℂ) ^ s)⁻¹ := by
    rw [show (2 * π * ‖ξ‖ / 2 : ℂ) = ((π : ℝ) : ℂ) * ((‖ξ‖ : ℝ) : ℂ) by ring,
      Complex.ofReal_mul_cpow Real.pi_pos.le, Complex.cpow_neg, Complex.cpow_neg]
  have hπs : (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) = (π : ℂ) ^ s * ((π : ℂ) ^ a)⁻¹ := by
    rw [← Complex.cpow_neg, ← Complex.cpow_add _ _ hπ, hs, add_neg_cancel_right]
  rw [hsplit, hπs]
  field_simp

end TauCeti
