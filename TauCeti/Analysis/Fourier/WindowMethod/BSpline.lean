/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Periodization
public import TauCeti.Analysis.Fourier.WindowMethod.Adjoint
public import TauCeti.Analysis.Spline.BSpline.Centered
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Fourier.Dilation
import TauCeti.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.MeasureTheory.Measure.Haar.DistribChar

/-!
# The B-spline window of the nonequispaced fast Fourier transform

For a grid of `n'` points and `m ≥ 1`, the B-spline window is `φ(x) = M_{2m}(n' x / (2π))`
(`TauCeti.bsplineWindow`), with the centred cardinal B-spline `M_{2m}` of order `2m`
(`TauCeti.centeredBSpline (2 * m - 1)`); for `m = 0` the index `2 * m - 1` truncates to `0`
and the window is built from the indicator `M₁` of `[-1/2, 1/2)`. For `m ≥ 1` it vanishes where
`|n' x / (2π)| > m`, that is outside `|x| ≤ 2πm / n'` when `n' ≠ 0`, and its
`2π`-periodization `Φ = TauCeti.periodize (2 * π) φ` is continuous, with Fourier coefficients

`cₖ(Φ) = n'⁻¹ sinc (kπ / n')^{2m}`

on `[0, 2π]`. These are absolutely summable and do not vanish for `|k| < n'`. For `u = k / n'` with
`|u| < 1` and `r ≠ 0`, the ratio `c_{k + rn'}(Φ) / cₖ(Φ) = (u / (u + r))^{2m}` is at most
`(|u| / (1 - |u|))^{2m} / r²` (`Real.sinc_pi_mul_add_intCast_pow_le`), so the sum of these ratios
over `r ≠ 0` is at most `(π² / 3) (|u| / (1 - |u|))^{2m} ≤ 4 (|k| / (n' - |k|))^{2m}`. With the
aliasing error of a general window (`TauCeti.norm_sub_nfftApprox_le`) this gives the error bound of
the window method with the B-spline window: for `n < n'`, a trigonometric polynomial `f` on the
band `-n ≤ k < n` and every real `x`,

`|f(x) - s(x)| ≤ 4 (n / (n' - n))^{2m} ∑ₖ |f̂ₖ|`,

that is `4 / (2σ - 1)^{2m} ‖f̂‖₁` with the oversampling factor `σ = n' / (2n)`. The window is also
local: at every `x` at most `2m + 1` of the `n'` grid translates `Φ(x - 2πl/n')` are nonzero, so
that `s(x)` is a sum of at most `2m + 1` terms.

## Main definitions

* `TauCeti.bsplineWindow n' m`: the B-spline window `x ↦ M_{2m}(n' x / (2π))`.

## Main results

* `TauCeti.fourierCoeffOn_periodize_bsplineWindow`: the Fourier coefficients of the periodized
  window.
* `TauCeti.summable_norm_fourierCoeffOn_periodize_bsplineWindow`: they are absolutely summable.
* `TauCeti.fourierCoeffOn_periodize_bsplineWindow_ne_zero`: they do not vanish for `|k| < n'`.
* `TauCeti.tsum_norm_fourierCoeffOn_periodize_bsplineWindow_div_le`: the bound of the aliasing
  ratios `∑_{r ≠ 0} ‖c_{k + rn'}‖ / ‖cₖ‖` for `|k| < n'`.
* `TauCeti.tsum_norm_fourierCoeffOn_periodize_bsplineWindow_div_le_of_abs_le`: the resulting bound
  `4 (n / (n' - n))^{2m}`, uniform over the frequencies `|k| ≤ n`, for `n < n'`.
* `TauCeti.norm_sub_nfftAdjointApprox_bsplineWindow_le` gives the adjoint error bound for `|k| ≤ n`.
* `TauCeti.norm_sub_nfftApprox_bsplineWindow_le`: the error bound of the window method.
* `TauCeti.card_filter_periodize_bsplineWindow_ne_zero_le`: locality of the window.

## References

* G. Plonka, D. Potts, G. Steidl and M. Tasche, *Numerical Fourier Analysis*, Birkhäuser, 2018,
  §7.1, p. 380, and §7.2, (7.29), p. 388, (7.30)–(7.31) and Lemma 7.6, (7.32)–(7.34),
  pp. 389–390.
-/

public section

noncomputable section

open Complex MeasureTheory Finset
open scoped Real FourierTransform

namespace TauCeti

/-- The B-spline window `φ(x) = M_{2m}(n' x / (2π))` for a grid of `n'` points, with the centred
cardinal B-spline `M_{2m}` of order `2m` for `m ≥ 1`. For `m = 0` the index `2 * m - 1` truncates
to `0`, so the window is built from `M₁`, the indicator function of `[-1/2, 1/2)`. -/
def bsplineWindow (n' m : ℕ) (x : ℝ) : ℝ :=
  centeredBSpline (2 * m - 1) (n' * x / (2 * π))

/-- The defining formula of `bsplineWindow`. -/
theorem bsplineWindow_def (n' m : ℕ) (x : ℝ) :
    bsplineWindow n' m x = centeredBSpline (2 * m - 1) (n' * x / (2 * π)) :=
  (rfl)

/-- The B-spline window is nonnegative. -/
theorem bsplineWindow_nonneg (n' m : ℕ) (x : ℝ) : 0 ≤ bsplineWindow n' m x :=
  centeredBSpline_nonneg _ _

/-- The B-spline window of order `2m`, `m ≥ 1`, vanishes for `|n' x / (2π)| > m`, that is, when
`n' ≠ 0`, outside `|x| ≤ 2πm / n'`. -/
theorem bsplineWindow_eq_zero_of_lt_abs {n' m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : (m : ℝ) < |n' * x / (2 * π)|) : bsplineWindow n' m x = 0 := by
  refine centeredBSpline_eq_zero_of_lt_abs ?_
  rwa [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_one, sub_add_cancel, Nat.cast_ofNat,
    mul_div_cancel_left₀ _ two_ne_zero]

/-- The B-spline window of order `2m ≥ 2` is continuous. -/
theorem continuous_bsplineWindow (n' : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    Continuous (bsplineWindow n' m) :=
  (continuous_centeredBSpline (by omega)).comp (by fun_prop)

/-- The B-spline window on a nonempty grid is integrable. -/
theorem integrable_bsplineWindow {n' : ℕ} (hn' : n' ≠ 0) (m : ℕ) :
    Integrable (bsplineWindow n' m) := by
  have h : (n' / (2 * π) : ℝ) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.2 hn') (by positivity)
  convert Integrable.comp_mul_left' (integrable_centeredBSpline (2 * m - 1)) h using 2 with x
  rw [bsplineWindow_def, div_mul_eq_mul_div]

/-- The B-spline window on a nonempty grid has compact support. -/
theorem hasCompactSupport_bsplineWindow {n' : ℕ} (hn' : n' ≠ 0) (m : ℕ) :
    HasCompactSupport (bsplineWindow n' m) := by
  have h : (n' / (2 * π) : ℝ) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.2 hn') (by positivity)
  convert (hasCompactSupport_centeredBSpline (2 * m - 1)).comp_homeomorph
    (Homeomorph.mulLeft₀ _ h) using 1
  ext x
  simp [bsplineWindow_def, div_mul_eq_mul_div]

/-- The `2π`-periodization of the B-spline window of order `2m ≥ 2` on a nonempty grid is
continuous. It is `2π`-periodic by `TauCeti.periodic_periodize`. -/
theorem continuous_periodize_bsplineWindow {n' m : ℕ} (hn' : n' ≠ 0) (hm : 1 ≤ m) :
    Continuous (periodize (2 * π) fun x ↦ (bsplineWindow n' m x : ℂ)) :=
  continuous_periodize (continuous_ofReal.comp (continuous_bsplineWindow n' hm))
    ((hasCompactSupport_bsplineWindow hn' m).comp_left ofReal_zero) Real.two_pi_pos.ne'

/-- The Fourier transform of the B-spline window of order `2m ≥ 2` at `k / (2π)` is
`(2π / n') sinc (kπ / n')^{2m}`. -/
private theorem fourier_bsplineWindow {n' m : ℕ} (hn' : n' ≠ 0) (hm : 1 ≤ m) (k : ℤ) :
    𝓕 (fun x ↦ (bsplineWindow n' m x : ℂ)) (k / (2 * π)) =
      (2 * π / n' : ℝ) • (Real.sinc (k * π / n') : ℂ) ^ (2 * m) := by
  have ha : (n' / (2 * π) : ℝ) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.2 hn') (by positivity)
  -- the Fourier transform on `ℝ` is the one of `Fourier.fourierIntegral` for the character `𝐞`
  have he (f : ℝ → ℂ) (w : ℝ) : 𝓕 f w = Fourier.fourierIntegral 𝐞 volume f w :=
    Real.fourier_real_eq f w
  have h := Fourier.fourierIntegral_comp_mul_right 𝐞 volume
    (fun y ↦ (centeredBSpline (2 * m - 1) y : ℂ)) (Units.mk0 _ ha) (k / (2 * π))
  simp only [← he, Units.val_mk0, Units.val_inv_eq_inv_val, distribHaarChar_real_eq,
    Module.finrank_self, pow_one, fourier_centeredBSpline,
    Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)] at h
  simp only [bsplineWindow_def, mul_div_assoc', ← mul_comm (n' : ℝ)] at h ⊢
  rw [h]
  congr 1
  · rw [coe_nnNorm, Real.norm_of_nonneg (by positivity), inv_div]
  · congr 3
    field_simp

/-- **Fourier coefficients of the periodized B-spline window.** For `n' ≥ 1` and `m ≥ 1`, the
`2π`-periodization of the B-spline window `φ(x) = M_{2m}(n' x / (2π))` has the Fourier
coefficients `cₖ = n'⁻¹ sinc (kπ / n')^{2m}` on `[0, 2π]`. -/
theorem fourierCoeffOn_periodize_bsplineWindow {n' m : ℕ} (hn' : n' ≠ 0) (hm : 1 ≤ m) (k : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos
        (periodize (2 * π) fun x ↦ (bsplineWindow n' m x : ℂ)) k =
      (n' : ℂ)⁻¹ * (Real.sinc (k * π / n') : ℂ) ^ (2 * m) := by
  rw [fourierCoeffOn_periodize (integrable_bsplineWindow hn' m).ofReal Real.two_pi_pos,
    fourier_bsplineWindow hn' hm, smul_smul, Complex.real_smul]
  congr 1
  push_cast
  field_simp

/-- The modulus of the `k`-th Fourier coefficient of the periodized B-spline window is
`n'⁻¹ sinc (kπ / n')^{2m}`. -/
private theorem norm_fourierCoeffOn_periodize_bsplineWindow {n' m : ℕ} (hn' : n' ≠ 0)
    (hm : 1 ≤ m) (k : ℤ) :
    ‖AddCircle.fourierCoeffOn Real.two_pi_pos
        (periodize (2 * π) fun x ↦ (bsplineWindow n' m x : ℂ)) k‖ =
      (n' : ℝ)⁻¹ * Real.sinc (k * π / n') ^ (2 * m) := by
  rw [fourierCoeffOn_periodize_bsplineWindow hn' hm, norm_mul, norm_pow, norm_inv,
    Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, pow_mul, pow_mul, sq_abs]

/-- The Fourier coefficients of the periodized B-spline window are absolutely summable. -/
theorem summable_norm_fourierCoeffOn_periodize_bsplineWindow {n' m : ℕ} (hn' : n' ≠ 0)
    (hm : 1 ≤ m) :
    Summable fun k : ℤ ↦ ‖AddCircle.fourierCoeffOn Real.two_pi_pos
      (periodize (2 * π) fun x ↦ (bsplineWindow n' m x : ℂ)) k‖ := by
  refine Summable.of_norm_bounded_eventually
    (hasSum_int_inv_sq.summable.mul_left ((n' : ℝ)⁻¹ * (n' / π) ^ 2)) ?_
  filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with k hk
  have hk : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
  rw [norm_norm, norm_fourierCoeffOn_periodize_bsplineWindow hn' hm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Real.sinc_pow_two_mul_le_inv_sq hm
    (by positivity)).trans_eq ?_) (by positivity)
  field_simp

/-- The Fourier coefficients of the periodized B-spline window do not vanish for `|k| < n'`. -/
theorem fourierCoeffOn_periodize_bsplineWindow_ne_zero {n' m : ℕ} (hm : 1 ≤ m) {k : ℤ}
    (hk : |k| < n') :
    AddCircle.fourierCoeffOn Real.two_pi_pos
      (periodize (2 * π) fun x ↦ (bsplineWindow n' m x : ℂ)) k ≠ 0 := by
  have hn' : n' ≠ 0 := by rintro rfl; simp at hk; linarith [abs_nonneg k]
  have hn : (0 : ℝ) < n' := by positivity
  rw [fourierCoeffOn_periodize_bsplineWindow hn' hm]
  refine mul_ne_zero (by simpa using hn') (pow_ne_zero _ (Complex.ofReal_ne_zero.2
    (Real.sinc_pos ?_).ne'))
  rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hn, div_lt_iff₀ hn]
  have : |(k : ℝ)| < n' := by exact_mod_cast hk
  nlinarith [Real.pi_pos]

/-- **The aliasing ratios of the B-spline window.** For `n' ≥ 1`, `m ≥ 1` and `|k| < n'`, the
ratios `‖c_{k + rn'}‖ / ‖cₖ‖` of the Fourier coefficients of the periodized B-spline window sum,
over `r ≠ 0`, to at most `4 (|k| / (n' - |k|))^{2m}`. -/
theorem tsum_norm_fourierCoeffOn_periodize_bsplineWindow_div_le {n' m : ℕ} (hm : 1 ≤ m) {k : ℤ}
    (hk : |k| < n') :
    (∑' r : ℤ, if r = 0 then 0 else
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos
          (periodize (2 * π) fun x ↦ (bsplineWindow n' m x : ℂ)) (k + r * n')‖ /
        ‖AddCircle.fourierCoeffOn Real.two_pi_pos
          (periodize (2 * π) fun x ↦ (bsplineWindow n' m x : ℂ)) k‖) ≤
      4 * (|(k : ℝ)| / (n' - |(k : ℝ)|)) ^ (2 * m) := by
  have hn' : n' ≠ 0 := by rintro rfl; simp at hk; linarith [abs_nonneg k]
  have hn : (0 : ℝ) < n' := by positivity
  have hk' : |(k : ℝ)| < n' := by exact_mod_cast hk
  set u : ℝ := k / n'
  have habs : |u| = |(k : ℝ)| / n' := by rw [abs_div, abs_of_pos hn]
  have hu : |u| < 1 := by
    rw [habs, div_lt_one hn]
    exact hk'
  set A := (|u| / (1 - |u|)) ^ (2 * m)
  have hA : A = (|(k : ℝ)| / (n' - |(k : ℝ)|)) ^ (2 * m) := by
    simp only [A]
    congr 1
    rw [habs]
    have : (n' : ℝ) - |(k : ℝ)| ≠ 0 := by linarith
    field_simp
  have hpos : 0 < Real.sinc (π * u) ^ (2 * m) := by
    refine pow_pos (Real.sinc_pos ?_) _
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  -- each ratio is `sinc (π(u + r))^{2m} / sinc (πu)^{2m} ≤ A / r²`
  have hterm (r : ℤ) : (if r = 0 then 0 else
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos
          (periodize (2 * π) fun x ↦ (bsplineWindow n' m x : ℂ)) (k + r * n')‖ /
        ‖AddCircle.fourierCoeffOn Real.two_pi_pos
          (periodize (2 * π) fun x ↦ (bsplineWindow n' m x : ℂ)) k‖) ≤ A * ((r : ℝ) ^ 2)⁻¹ := by
    split_ifs with hr
    · simp [hr]
    have hkr : ((k + r * n' : ℤ) : ℝ) * π / n' = π * (u + r) := by
      simp only [u]
      push_cast
      field_simp
    have hk0 : (k : ℝ) * π / n' = π * u := by
      simp only [u]
      field_simp
    rw [norm_fourierCoeffOn_periodize_bsplineWindow hn' hm,
      norm_fourierCoeffOn_periodize_bsplineWindow hn' hm, hkr, hk0,
      mul_div_mul_left _ _ (by positivity), div_le_iff₀ hpos]
    exact Real.sinc_pi_mul_add_intCast_pow_le hu hr hm
  have hsum := hasSum_int_inv_sq.mul_left A
  have hpi : π ^ 2 / 3 ≤ 4 := by
    have : π ^ 2 < 3.15 ^ 2 := pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le two_ne_zero
    norm_num at this ⊢
    linarith
  calc _ ≤ ∑' r : ℤ, A * ((r : ℝ) ^ 2)⁻¹ :=
        Summable.tsum_le_tsum hterm (hsum.summable.of_nonneg_of_le (fun r ↦ by positivity) hterm)
          hsum.summable
    _ = A * (π ^ 2 / 3) := hsum.tsum_eq
    _ ≤ A * 4 := mul_le_mul_of_nonneg_left hpi ((even_two_mul m).pow_nonneg _)
    _ = 4 * (|(k : ℝ)| / (n' - |(k : ℝ)|)) ^ (2 * m) := by rw [mul_comm, hA]

/-- **The aliasing ratios of the B-spline window on a band.** For `m ≥ 1`, `n < n'` and
`|k| ≤ n`, the ratios `‖c_{k + rn'}‖ / ‖cₖ‖` of the Fourier coefficients of the periodized B-spline
window sum, over `r ≠ 0`, to at most `4 (n / (n' - n))^{2m}`, uniformly in `k`. -/
theorem tsum_norm_fourierCoeffOn_periodize_bsplineWindow_div_le_of_abs_le {n n' m : ℕ}
    (hn : n < n') (hm : 1 ≤ m) {k : ℤ} (hk : |k| ≤ n) :
    (∑' r : ℤ, if r = 0 then 0 else
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos
          (periodize (2 * π) fun x ↦ (bsplineWindow n' m x : ℂ)) (k + r * n')‖ /
        ‖AddCircle.fourierCoeffOn Real.two_pi_pos
          (periodize (2 * π) fun x ↦ (bsplineWindow n' m x : ℂ)) k‖) ≤
      4 * ((n : ℝ) / (n' - n)) ^ (2 * m) := by
  have hk' : |(k : ℝ)| ≤ n := by exact_mod_cast hk
  have hnn : (0 : ℝ) < n' - n := sub_pos.2 (by exact_mod_cast hn)
  refine (tsum_norm_fourierCoeffOn_periodize_bsplineWindow_div_le hm
    (hk.trans_lt (by exact_mod_cast hn))).trans ?_
  gcongr
  exact div_nonneg (abs_nonneg _) (by linarith)

/-- **Error of the window method with the B-spline window.** For `n < n'` and `m ≥ 1`, the
approximation `s` of the window method with the periodized B-spline window
`φ(x) = M_{2m}(n' x / (2π))` differs from the trigonometric polynomial
`f(x) = ∑ₖ aₖ e^{ikx}`, `aₖ = fh k`, on the band `-n ≤ k < n` by at most
`4 (n / (n' - n))^{2m} ∑ₖ ‖aₖ‖`, at every real `x`. In terms of the oversampling factor
`σ = n' / (2n)` the bound is `4 / (2σ - 1)^{2m} ∑ₖ ‖aₖ‖`. -/
theorem norm_sub_nfftApprox_bsplineWindow_le {n n' m : ℕ} (hn : n < n') (hm : 1 ≤ m)
    (fh : ℤ → ℂ) (x : ℝ) :
    ‖bandTrigPoly n fh x -
        nfftApprox n n' (periodize (2 * π) fun y ↦ (bsplineWindow n' m y : ℂ)) fh x‖ ≤
      4 * ((n : ℝ) / (n' - n)) ^ (2 * m) * ∑ k ∈ band n, ‖fh k‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp [bandTrigPoly_def]
  have hn' : n' ≠ 0 := by omega
  -- every frequency of the band satisfies `|k| ≤ n`, hence `|k| < n'`
  have hband {k : ℤ} (hk : k ∈ band n) : |k| ≤ n := by
    rw [mem_band] at hk
    rw [abs_le]
    omega
  refine (norm_sub_nfftApprox_le n n' (by omega) _
    (continuous_periodize_bsplineWindow hn' hm).continuousOn (periodic_periodize _ _)
    (summable_norm_fourierCoeffOn_periodize_bsplineWindow hn' hm)
    (fun k hk ↦ fourierCoeffOn_periodize_bsplineWindow_ne_zero hm
      ((hband hk).trans_lt (by omega))) fh x).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [mul_comm (‖fh k‖)]
  gcongr
  exact tsum_norm_fourierCoeffOn_periodize_bsplineWindow_div_le_of_abs_le hn hm (hband hk)

section

variable {ι : Type*} [Fintype ι]

/-- **Error of the adjoint window method with the B-spline window, at one frequency.** For `m ≥ 1`
and `|k| < n'`, the adjoint window method with the periodized B-spline window differs from
`∑ⱼ fⱼ e^{ikxⱼ}` by at most `4 (|k| / (n' - |k|))^{2m} ∑ⱼ ‖fⱼ‖`. -/
theorem norm_sub_nfftAdjointApprox_bsplineWindow_le_of_abs_lt {n' m : ℕ} (hm : 1 ≤ m) {k : ℤ}
    (hk : |k| < n') (x : ι → ℝ) (f : ι → ℂ) :
    ‖(∑ j, f j * cexp (k * x j * I)) -
        nfftAdjointApprox n' (periodize (2 * π) fun y ↦ (bsplineWindow n' m y : ℂ)) x f k‖ ≤
      4 * (|(k : ℝ)| / (n' - |(k : ℝ)|)) ^ (2 * m) * ∑ j, ‖f j‖ := by
  have hn' : 0 < n' := by exact_mod_cast (abs_nonneg k).trans_lt hk
  refine (norm_sub_nfftAdjointApprox_le hn'
    (continuous_periodize_bsplineWindow hn'.ne' hm).continuousOn (periodic_periodize _ _)
    (summable_norm_fourierCoeffOn_periodize_bsplineWindow hn'.ne' hm)
    (fourierCoeffOn_periodize_bsplineWindow_ne_zero hm hk) x f).trans ?_
  gcongr
  exact tsum_norm_fourierCoeffOn_periodize_bsplineWindow_div_le hm hk

/-- **Error of the adjoint window method with the B-spline window.** For `n < n'`, `m ≥ 1` and a
frequency `k` with `|k| ≤ n`, in particular for every `k` in the band `-n ≤ k < n`, the adjoint
window method with the periodized B-spline window `φ(x) = M_{2m}(n' x / (2π))` differs from
`∑ⱼ fⱼ e^{ikxⱼ}` by at most `4 (n / (n' - n))^{2m} ∑ⱼ ‖fⱼ‖`. -/
theorem norm_sub_nfftAdjointApprox_bsplineWindow_le {n n' m : ℕ} (hn : n < n') (hm : 1 ≤ m)
    {k : ℤ} (hk : |k| ≤ n) (x : ι → ℝ) (f : ι → ℂ) :
    ‖(∑ j, f j * cexp (k * x j * I)) -
        nfftAdjointApprox n' (periodize (2 * π) fun y ↦ (bsplineWindow n' m y : ℂ)) x f k‖ ≤
      4 * ((n : ℝ) / (n' - n)) ^ (2 * m) * ∑ j, ‖f j‖ := by
  have hn' : 0 < n' := by omega
  refine (norm_sub_nfftAdjointApprox_le hn'
    (continuous_periodize_bsplineWindow hn'.ne' hm).continuousOn (periodic_periodize _ _)
    (summable_norm_fourierCoeffOn_periodize_bsplineWindow hn'.ne' hm)
    (fourierCoeffOn_periodize_bsplineWindow_ne_zero hm (hk.trans_lt (by omega))) x f).trans ?_
  gcongr
  exact tsum_norm_fourierCoeffOn_periodize_bsplineWindow_div_le_of_abs_le hn hm hk

end

/-- **Locality of the B-spline window.** For every `x`, at most `2m + 1` of the `n'` grid
translates `Φ(x - 2πl/n')`, `l < n'`, of the periodized B-spline window are nonzero. -/
theorem card_filter_periodize_bsplineWindow_ne_zero_le (n' m : ℕ) (x : ℝ) :
    ((range n').filter fun l : ℕ ↦
      periodize (2 * π) (fun y ↦ (bsplineWindow n' m y : ℂ)) (x - 2 * π * l / n') ≠ 0).card ≤
      2 * m + 1 := by
  set t : ℝ := n' * x / (2 * π)
  set a : ℤ := ⌊t - m - 1 / 2⌋
  refine (card_le_card fun l hl ↦ ?_).trans ((card_image_le (s := Finset.Ioc a (a + (2 * m + 1)))
    (f := fun j : ℤ ↦ (j % n').toNat)).trans_eq (by simp [Int.card_Ioc]; omega))
  obtain ⟨hl, hne⟩ := mem_filter.1 hl
  have hn' : (n' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by rw [mem_range] at hl; omega)
  -- some translate is nonzero at the grid point
  obtain ⟨r, hr⟩ : ∃ r : ℤ, (bsplineWindow n' m (x - 2 * π * l / n' + r * (2 * π)) : ℂ) ≠ 0 := by
    by_contra! h
    exact hne (periodize_apply_eq_zero_of_forall h)
  have hy := mem_Ico_of_centeredBSpline_ne_zero (n := 2 * m - 1)
    (y := t - (l - r * n' : ℤ)) (by
      rw [ofReal_ne_zero, bsplineWindow_def] at hr
      convert hr using 2
      simp only [t]
      push_cast
      field_simp
      ring)
  rw [Set.mem_Ico] at hy
  have hm : ((2 * m - 1 : ℕ) : ℝ) ≤ 2 * m := by exact_mod_cast Nat.sub_le _ _
  refine mem_image.2 ⟨l - r * n', mem_Ioc.2 ⟨?_, ?_⟩, ?_⟩
  · rw [Int.floor_lt]
    push_cast at hy ⊢
    linarith
  · have : (l - r * n' : ℤ) - (2 * m + 1) ≤ a :=
      Int.le_floor.2 (by push_cast at hy ⊢; linarith)
    omega
  · rw [Int.sub_mul_emod_self_right, Int.emod_eq_of_lt (by positivity)
      (by rw [mem_range] at hl; omega), Int.toNat_natCast]

end TauCeti
