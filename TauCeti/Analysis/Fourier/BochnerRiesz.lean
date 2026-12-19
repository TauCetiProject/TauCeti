/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.SpecialFunctions.Beta.OneSubSq
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Bochner–Riesz functions: integrability and the integral

For a complex exponent `a`, the Bochner–Riesz function on a finite-dimensional real inner product
space `V` of dimension `n` is `m_a(x) = (1 - ‖x‖²)^a` on the open unit ball and `0` outside it.
On the ball the base is a positive real, so the complex power is the principal one; for `a = 0` it
is the indicator of the open unit ball.

For `Re a > -1` the function `m_a` is integrable, and its integral, the value of its Fourier
transform at the origin, is

`𝓕 m_a(0) = ∫ m_a = π^{n/2} Γ(a + 1) / Γ(n/2 + a + 1)`.

In polar coordinates (`integral_fun_norm_addHaar`), `∫ m_a` is `n |B|` times the radial integral
`∫₀¹ (1 - r²)^a r^{n-1} dr = Γ(n/2) Γ(a + 1) / (2 Γ(n/2 + a + 1))`
(`Complex.integral_one_sub_sq_cpow_mul_pow`), where `|B| = π^{n/2} / Γ(n/2 + 1)` is the volume of
the unit ball. In dimension `0` both sides are `1`.

## Main definitions

* `TauCeti.bochnerRiesz a`: the Bochner–Riesz function `m_a`.

## Main results

* `TauCeti.bochnerRiesz_of_norm_lt_one`, `TauCeti.bochnerRiesz_of_one_le_norm`,
  `TauCeti.bochnerRiesz_apply_zero`, `TauCeti.bochnerRiesz_zero_left`: evaluation.
* `TauCeti.norm_bochnerRiesz_of_norm_lt_one`: `‖m_a(x)‖ = (1 - ‖x‖²)^{Re a}` on the open ball.
* `TauCeti.integrable_bochnerRiesz`: `m_a` is integrable for `Re a > -1`.
* `TauCeti.integral_bochnerRiesz`, `TauCeti.fourier_bochnerRiesz_zero`:
  `𝓕 m_a(0) = ∫ m_a = π^{n/2} Γ(a + 1) / Γ(n/2 + a + 1)` for `Re a > -1`.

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

/-- The radial integrand of `m_a` in polar coordinates of dimension `m + 1`, as the indicator of
`(-∞, 1)` applied to the integrand `(1 - r²)^a r^m` of the Beta moments. -/
private theorem pow_smul_indicator_eq (a : ℂ) (m : ℕ) :
    (fun y : ℝ => y ^ m • (Iio (1 : ℝ)).indicator (fun r => ((1 - r ^ 2 : ℝ) : ℂ) ^ a) y) =
      (Iio (1 : ℝ)).indicator fun t => (1 - (t : ℂ) ^ 2) ^ a * (t : ℂ) ^ m := by
  funext y
  by_cases hy : y < 1
  · rw [indicator_of_mem (mem_Iio.2 hy), indicator_of_mem (mem_Iio.2 hy), Complex.real_smul]
    push_cast
    ring
  · rw [indicator_of_notMem (by simpa using hy), indicator_of_notMem (by simpa using hy),
      smul_zero]

end Seminormed

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The radial integrand of `m_a` in polar coordinates of dimension `m + 1` is integrable on
`(0, ∞)` for `Re a > -1`. -/
private theorem integrableOn_pow_smul_indicator {a : ℂ} (ha : -1 < a.re) (m : ℕ) :
    IntegrableOn
      (fun y : ℝ => y ^ m • (Iio (1 : ℝ)).indicator (fun r => ((1 - r ^ 2 : ℝ) : ℂ) ^ a) y)
      (Ioi 0) := by
  rw [pow_smul_indicator_eq, integrableOn_indicator_iff measurableSet_Iio.nullMeasurableSet,
    Iio_inter_Ioi, ← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  exact (Complex.intervalIntegrable_one_sub_sq_cpow ha).mul_continuousOn (by fun_prop)

/-- The radial integral of `m_a` in polar coordinates of dimension `m + 1`, for `Re a > -1`:
`∫₀¹ (1 - r²)^a r^m dr = Γ((m + 1)/2) Γ(a + 1) / (2 Γ((m + 1)/2 + a + 1))`. -/
private theorem integral_pow_smul_indicator {a : ℂ} (ha : -1 < a.re) (m : ℕ) :
    ∫ y in Ioi (0 : ℝ), y ^ m • (Iio (1 : ℝ)).indicator (fun r => ((1 - r ^ 2 : ℝ) : ℂ) ^ a) y =
      Complex.Gamma ((m + 1) / 2) * Complex.Gamma (a + 1) /
        (2 * Complex.Gamma ((m + 1) / 2 + (a + 1))) := by
  rw [pow_smul_indicator_eq, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    Complex.integral_one_sub_sq_cpow_mul_pow ha]

/-- **Integrability of the Bochner–Riesz function** for `Re a > -1`. -/
theorem integrable_bochnerRiesz {a : ℂ} (ha : -1 < a.re) :
    Integrable (bochnerRiesz (V := V) a) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · have : IsFiniteMeasure (volume : Measure V) :=
      ⟨by rw [volume_eq_one_of_subsingleton univ_nonempty]; exact ENNReal.one_lt_top⟩
    exact .of_subsingleton
  rw [funext (bochnerRiesz_eq_indicator_comp_norm a), integrable_fun_norm_addHaar]
  exact integrableOn_pow_smul_indicator ha _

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
  rw [funext (bochnerRiesz_eq_indicator_comp_norm a), integral_fun_norm_addHaar,
    integral_pow_smul_indicator ha, nsmul_eq_mul, volume_real_unitBall, Complex.real_smul,
    ← hn_def, hm]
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

end TauCeti
