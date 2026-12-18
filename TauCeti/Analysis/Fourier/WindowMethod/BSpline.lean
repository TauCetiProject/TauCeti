/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Periodization
public import TauCeti.Analysis.Fourier.WindowMethod
public import TauCeti.Analysis.Spline.BSpline.Centered
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The B-spline window of the nonequispaced fast Fourier transform

For a grid of `n'` points and `m ≥ 1`, the B-spline window is `φ(x) = M_{2m}(n' x / (2π))`
(`TauCeti.bsplineWindow`), with the centred cardinal B-spline `M_{2m}` of order `2m`
(`TauCeti.centeredBSpline (2 * m - 1)`). It is supported in `|x| ≤ 2πm / n'`, and its
`2π`-periodization `Φ = TauCeti.periodize (2 * π) φ` is continuous, with Fourier coefficients

`cₖ(Φ) = n'⁻¹ sinc (kπ / n')^{2m}`

on `[0, 2π]`. These are absolutely summable and do not vanish for `|k| < n'`. For `u = k / n'` with
`|u| ≤ 1/2` and `r ≠ 0`, the ratio `c_{k + rn'}(Φ) / cₖ(Φ) = (u / (u + r))^{2m}` is at most
`(|u| / (1 - |u|))^{2m} / r²`, so the sum of these ratios over `r ≠ 0` is at most
`(π² / 3) (|u| / (1 - |u|))^{2m} ≤ 4 (|k| / (n' - |k|))^{2m}`. With the aliasing error of a general
window (`TauCeti.norm_sub_nfftApprox_le`) this gives the error bound of the window method with the
B-spline window: for `2n ≤ n'`, a trigonometric polynomial `f` on the band `-n ≤ k < n` and every
real `x`,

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
  ratios, which also bounds the error of the adjoint transform.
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
cardinal B-spline `M_{2m}` of order `2m`. -/
def bsplineWindow (n' m : ℕ) (x : ℝ) : ℝ :=
  centeredBSpline (2 * m - 1) (n' * x / (2 * π))

/-- The defining formula of `bsplineWindow`. -/
theorem bsplineWindow_def (n' m : ℕ) (x : ℝ) :
    bsplineWindow n' m x = centeredBSpline (2 * m - 1) (n' * x / (2 * π)) :=
  (rfl)

/-- The B-spline window is nonnegative. -/
theorem bsplineWindow_nonneg (n' m : ℕ) (x : ℝ) : 0 ≤ bsplineWindow n' m x :=
  centeredBSpline_nonneg _ _

/-- The B-spline window of order `2m`, `m ≥ 1`, vanishes for `|n' x / (2π)| > m`, that is outside
`|x| ≤ 2πm / n'`. -/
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
  have hn : (n' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn'
  set a : ℝ := n' / (2 * π)
  set G : ℝ → ℂ := fun y ↦ 𝐞 (-(y * (k / n'))) • (centeredBSpline (2 * m - 1) y : ℂ)
  have hG (v : ℝ) : 𝐞 (-(v * (k / (2 * π)))) • (bsplineWindow n' m v : ℂ) = G (a * v) := by
    simp only [G, a, bsplineWindow_def]
    congr 3
    · field_simp
    · field_simp
  rw [Real.fourier_real_eq]
  simp only [hG]
  rw [Measure.integral_comp_mul_left G a, ← Real.fourier_real_eq, fourier_centeredBSpline,
    Nat.sub_add_cancel (by omega)]
  congr 1
  · rw [inv_div, abs_of_pos (by positivity)]
  · congr 3
    ring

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

/-- The even powers of `sinc` decay like the inverse square: `sinc x ^ (2m) ≤ x⁻²` for `m ≥ 1` and
`x ≠ 0`. -/
private theorem sinc_pow_two_mul_le_inv_sq {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x ≠ 0) :
    Real.sinc x ^ (2 * m) ≤ (x ^ 2)⁻¹ := by
  have h1 : Real.sinc x ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one x)
  rw [pow_mul]
  refine (pow_le_of_le_one (sq_nonneg _) h1 (by omega)).trans ?_
  rw [Real.sinc_of_ne_zero hx, div_pow, div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (Real.sin_sq_le_one x)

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
  refine mul_le_mul_of_nonneg_left ((sinc_pow_two_mul_le_inv_sq hm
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

/-- For `|u| ≤ 1/2`, `r ≠ 0` and `m ≥ 1`, the aliased B-spline factor `sinc (π(u + r))^{2m}` is at
most `(|u| / (1 - |u|))^{2m} r⁻²` times `sinc (πu)^{2m}`. -/
private theorem sinc_pi_mul_add_intCast_pow_le {u : ℝ} (hu : |u| ≤ 1 / 2) {r : ℤ} (hr : r ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) :
    Real.sinc (π * (u + r)) ^ (2 * m) ≤
      (|u| / (1 - |u|)) ^ (2 * m) * ((r : ℝ) ^ 2)⁻¹ * Real.sinc (π * u) ^ (2 * m) := by
  have hr1 : (1 : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast Int.one_le_abs hr
  have hev : Even (2 * m) := even_two_mul m
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [zero_add, Real.sinc_pi_mul_intCast hr, abs_zero, zero_div, zero_pow (by omega), zero_mul,
      zero_mul]
  have hur : 0 < |u + r| := by
    refine abs_pos.2 fun h ↦ ?_
    have : |(r : ℝ)| = |u| := by rw [show (r : ℝ) = -u by linarith, abs_neg]
    linarith
  -- in absolute values, `|sinc (π(u + r))| = |sin (πu)| / (π|u + r|)`
  have hsinc (v : ℝ) (hv : v ≠ 0) : |Real.sinc (π * v)| = |Real.sin (π * v)| / (π * |v|) := by
    rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hv), abs_div, abs_mul,
      abs_of_pos Real.pi_pos]
  have hsin : |Real.sin (π * (u + r))| = |Real.sin (π * u)| := by
    rw [mul_add, mul_comm π (r : ℝ), Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg,
      abs_one, one_zpow, one_mul]
  rw [← hev.pow_abs, ← hev.pow_abs (Real.sinc (π * u)), hsinc _ (abs_pos.1 hur), hsinc _ hu0,
    hsin]
  -- the key inequality `(1 - |u|)|r| ≤ |u + r|`
  have hkey : (1 - |u|) * |(r : ℝ)| ≤ |u + r| := by
    have := abs_sub_abs_le_abs_sub (r : ℝ) (-u)
    rw [sub_neg_eq_add, abs_neg, add_comm (r : ℝ)] at this
    nlinarith [abs_nonneg u]
  have hu1 : 0 < 1 - |u| := by linarith
  set S := |Real.sin (π * u)|
  have hbase : S / (π * |u + r|) ≤ |u| / (1 - |u|) * (1 / |(r : ℝ)|) * (S / (π * |u|)) := by
    rw [show |u| / (1 - |u|) * (1 / |(r : ℝ)|) * (S / (π * |u|)) =
      S / (π * ((1 - |u|) * |(r : ℝ)|)) by field_simp]
    gcongr
  calc (S / (π * |u + r|)) ^ (2 * m)
      ≤ (|u| / (1 - |u|) * (1 / |(r : ℝ)|) * (S / (π * |u|))) ^ (2 * m) := by gcongr
    _ = (|u| / (1 - |u|)) ^ (2 * m) * (1 / |(r : ℝ)|) ^ (2 * m) * (S / (π * |u|)) ^ (2 * m) := by
        rw [mul_pow, mul_pow]
    _ ≤ (|u| / (1 - |u|)) ^ (2 * m) * ((r : ℝ) ^ 2)⁻¹ * (S / (π * |u|)) ^ (2 * m) := by
        gcongr
        rw [← sq_abs (r : ℝ), ← inv_pow, ← one_div]
        exact pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ hr1 (by positivity))
          (by omega)

/-- **The aliasing ratios of the B-spline window.** For `n' ≥ 1`, `m ≥ 1` and `2|k| ≤ n'`, the
ratios `‖c_{k + rn'}‖ / ‖cₖ‖` of the Fourier coefficients of the periodized B-spline window sum,
over `r ≠ 0`, to at most `4 (|k| / (n' - |k|))^{2m}`. -/
theorem tsum_norm_fourierCoeffOn_periodize_bsplineWindow_div_le {n' m : ℕ} (hn' : n' ≠ 0)
    (hm : 1 ≤ m) {k : ℤ} (hk : 2 * |k| ≤ n') :
    (∑' r : ℤ, if r = 0 then 0 else
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos
          (periodize (2 * π) fun x ↦ (bsplineWindow n' m x : ℂ)) (k + r * n')‖ /
        ‖AddCircle.fourierCoeffOn Real.two_pi_pos
          (periodize (2 * π) fun x ↦ (bsplineWindow n' m x : ℂ)) k‖) ≤
      4 * (|(k : ℝ)| / (n' - |(k : ℝ)|)) ^ (2 * m) := by
  have hn : (0 : ℝ) < n' := by positivity
  have hk' : 2 * |(k : ℝ)| ≤ n' := by exact_mod_cast hk
  set u : ℝ := k / n'
  have hu : |u| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
    linarith
  set A := (|u| / (1 - |u|)) ^ (2 * m)
  have hA : A = (|(k : ℝ)| / (n' - |(k : ℝ)|)) ^ (2 * m) := by
    simp only [A]
    congr 1
    rw [show |u| = |(k : ℝ)| / n' by rw [abs_div, abs_of_pos hn]]
    have : (n' : ℝ) - |(k : ℝ)| ≠ 0 := by linarith [abs_nonneg (k : ℝ)]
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
    rw [norm_fourierCoeffOn_periodize_bsplineWindow hn' hm,
      norm_fourierCoeffOn_periodize_bsplineWindow hn' hm,
      show ((k + r * n' : ℤ) : ℝ) * π / n' = π * (u + r) by simp only [u]; push_cast; field_simp,
      show (k : ℝ) * π / n' = π * u by simp only [u]; field_simp,
      mul_div_mul_left _ _ (by positivity), div_le_iff₀ hpos]
    exact sinc_pi_mul_add_intCast_pow_le hu hr hm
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

/-- **Error of the window method with the B-spline window.** For `2n ≤ n'` and `m ≥ 1`, the
approximation `s` of the window method with the periodized B-spline window
`φ(x) = M_{2m}(n' x / (2π))` differs from the trigonometric polynomial
`f(x) = ∑ₖ aₖ e^{ikx}`, `aₖ = fh k`, on the band `-n ≤ k < n` by at most
`4 (n / (n' - n))^{2m} ∑ₖ ‖aₖ‖`, at every real `x`. In terms of the oversampling factor
`σ = n' / (2n)` the bound is `4 / (2σ - 1)^{2m} ∑ₖ ‖aₖ‖`. -/
theorem norm_sub_nfftApprox_bsplineWindow_le {n n' m : ℕ} (hn : 2 * n ≤ n') (hm : 1 ≤ m)
    (fh : ℤ → ℂ) (x : ℝ) :
    ‖bandTrigPoly n fh x -
        nfftApprox n n' (periodize (2 * π) fun y ↦ (bsplineWindow n' m y : ℂ)) fh x‖ ≤
      4 * ((n : ℝ) / (n' - n)) ^ (2 * m) * ∑ k ∈ band n, ‖fh k‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp [bandTrigPoly_def]
  have hn' : n' ≠ 0 := by omega
  have hnn : (0 : ℝ) < n' - n := by
    have : (2 * n : ℝ) ≤ n' := by exact_mod_cast hn
    have : (0 : ℝ) < n := by exact_mod_cast hn0
    linarith
  -- every frequency of the band satisfies `2|k| ≤ n'` and `|k| ≤ n`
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
  have hk : |k| ≤ n := hband hk
  have hk' : |(k : ℝ)| ≤ n := by exact_mod_cast hk
  rw [mul_comm (‖fh k‖)]
  gcongr
  refine (tsum_norm_fourierCoeffOn_periodize_bsplineWindow_div_le hn' hm (by omega)).trans ?_
  gcongr
  exact div_nonneg (abs_nonneg _) (by linarith)

/-- Where the B-spline `M_{2m}` of the window does not vanish, its argument lies in
`[-(m + 1/2), m + 1/2)`. For `m ≥ 1` this follows from the support `[-m, m]`, and for `m = 0`
the window is the indicator function of `[-1/2, 1/2)`. -/
private theorem mem_Ico_of_centeredBSpline_two_mul_sub_one_ne_zero {m : ℕ} {y : ℝ}
    (hy : centeredBSpline (2 * m - 1) y ≠ 0) : y ∈ Set.Ico (-(m + 1 / 2 : ℝ)) (m + 1 / 2) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa [Set.indicator_apply] using hy
  have h : |y| ≤ m := by
    by_contra h
    refine hy (centeredBSpline_eq_zero_of_lt_abs ?_)
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  rw [abs_le] at h
  constructor <;> linarith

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
    exact hne (by simp [periodize_def, h])
  have hy := mem_Ico_of_centeredBSpline_two_mul_sub_one_ne_zero (m := m)
    (y := t - (l - r * n' : ℤ)) (by
      rw [ofReal_ne_zero, bsplineWindow_def] at hr
      convert hr using 2
      simp only [t]
      push_cast
      field_simp
      ring)
  rw [Set.mem_Ico] at hy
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
