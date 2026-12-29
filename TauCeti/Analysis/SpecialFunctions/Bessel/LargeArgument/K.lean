/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import TauCeti.Analysis.SpecialFunctions.Bessel.K.Basic
public import TauCeti.Analysis.SpecialFunctions.Bessel.PositiveAxisK
public import TauCeti.Analysis.SpecialFunctions.SchlafliIntegral.Amplitude
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.LaplaceTransform.BinomialKernel.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.K.Laplace
import TauCeti.Analysis.SpecialFunctions.Bessel.K.Schlafli

/-!
# Hankel's expansion of `K_ν` for large argument

For every complex order `ν`, every `N` and every `δ > 0`, as `z → ∞` in `|arg z| ≤ π - δ`,

`K_ν(z) = (π/(2z))^{1/2} e^{-z} (∑_{k < N} a_k(ν) z^{-k} + O(|z|^{-N}))`

(DLMF 10.40.2), with Hankel's coefficients

`a_k(ν) = (1/2 - ν)_k (1/2 + ν)_k / ((-2)^k k!)`

(DLMF 10.17.1, `TauCeti.hankelCoeff`), which are also those of the expansions of the Hankel
functions. They are even in `ν`, and vanish for `k > n` when `ν = n + 1/2`, where the expansion is
a finite closed form.

For `Re ν > -1/2` the expansion is that of the Laplace integral of `K_ν`
(`Complex.besselK_eq_integral_one_add_div`), whose kernel is a binomial. The remaining orders
follow from `K_{-ν} = K_ν`.

## Main results

* `Complex.isBigO_besselK_sub_sum`: the expansion.
* `Complex.isEquivalent_positiveAxisBesselK`: on the positive axis,
  `K_ν(x) ~ (π/(2x))^{1/2} e^{-x}` as `x → ∞`.
* `Complex.tendsto_sqrt_mul_exp_mul_positiveAxisBesselK`: the same as a limit, at every scale
  `c > 0`: `(2cy/π)^{1/2} e^{cy} K_ν(cy) → 1` as `y → ∞`.
* `Complex.exists_sqrt_mul_norm_positiveAxisBesselK_le`: for `v ≥ u` large, `√v |K_ν(v)|` is at most
  a constant times `e^{-(v - u)} √u |K_ν(u)|`.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997, Chapter 7, (8.04),
  p. 250.
* N. M. Temme, *Special Functions*, Wiley, 1996, (9.48)–(9.51), pp. 238–239.
* *NIST Digital Library of Mathematical Functions*, 10.17.1 and 10.40.2,
  <https://dlmf.nist.gov/10.17>, <https://dlmf.nist.gov/10.40>.
-/

public section

open Asymptotics Bornology Filter MeasureTheory Set TauCeti Topology
open scoped Real

namespace Complex

/-! ### The expansion -/

/-- The prefactor `(π/(2z))^{1/2} e^{-z}` is `O(|e^{-z}| |z|^{-1/2})`. -/
private theorem isBigO_prefactor (l : Filter ℂ) :
    (fun z : ℂ ↦ (π / (2 * z)) ^ (1 / 2 : ℂ) * cexp (-z)) =O[l]
      fun z ↦ ‖cexp (-z)‖ * ‖z‖ ^ (-(1 / 2) : ℝ) := by
  refine IsBigO.of_bound ((π / 2) ^ (1 / 2 : ℝ)) (Eventually.of_forall fun z ↦ ?_)
  have h : ‖((π : ℂ) / (2 * z)) ^ (1 / 2 : ℂ)‖ = (π / 2) ^ (1 / 2 : ℝ) * ‖z‖ ^ (-(1 / 2) : ℝ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, norm_cpow_real,
      Real.rpow_neg (norm_nonneg z), ← Real.inv_rpow (norm_nonneg z),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    simp only [norm_div, norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_two]
    ring
  rw [norm_mul, h, norm_mul, norm_norm, Real.norm_of_nonneg (by positivity)]
  exact le_of_eq (by ring)

/-- Hankel's expansion of `K_ν` when the Laplace integral converges. -/
private theorem isBigO_besselK_sub_sum_of_neg_half_lt {ν : ℂ} (hν : -(1 / 2) < ν.re) {δ : ℝ}
    (hδ : 0 < δ) (N : ℕ) :
    (fun z ↦ besselK ν z - (π / (2 * z)) ^ (1 / 2 : ℂ) * cexp (-z) *
        ∑ k ∈ Finset.range N, hankelCoeff ν k / z ^ k)
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ}]
      fun z ↦ ‖cexp (-z)‖ * ‖z‖ ^ (-(N : ℝ) - 1 / 2) := by
  have hre : 0 < (ν + 1 / 2).re := by simp; linarith
  have hint := (isBigO_integral_exp_neg_mul_cpow_mul_one_add_mul_cpow_sub_sum hre (ν - 1 / 2) N
    hδ).comp_tendsto (tendsto_inv_ofReal_mul_cobounded_sector two_pos (π - δ))
  rw [ofReal_ofNat] at hint
  have hpow : (fun z : ℂ ↦ (2 * z)⁻¹ ^ N) =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ}]
      fun z ↦ ‖z‖ ^ (-(N : ℝ)) := by
    refine IsBigO.of_bound (2⁻¹ ^ N) (Eventually.of_forall fun z ↦ le_of_eq ?_)
    simp only [Real.rpow_neg (norm_nonneg z), Real.rpow_natCast, norm_pow, norm_inv, norm_mul,
      Complex.norm_two, norm_norm]
    ring
  refine ((isBigO_prefactor _).mul ((hint.trans hpow).const_mul_left
    (Gamma (ν + 1 / 2))⁻¹)).congr' ?_ ?_
  · filter_upwards [mem_inf_of_left (eventually_ne_cobounded (0 : ℂ)),
      mem_inf_of_right (mem_principal_self _)] with z hz0 (hz : |arg z| ≤ π - δ)
    have hexp : ν + 1 / 2 - 1 = ν - 1 / 2 := by ring
    have hw (t : ℝ) : (2 * z)⁻¹ * t = t / (2 * z) := by ring
    rw [besselK_eq_integral_one_add_div hν (mem_slitPlane_of_abs_arg_le hδ hz hz0),
      sum_hankelCoeff_div_pow_eq (ne_neg_natCast_of_re_pos hre)]
    simp only [Function.comp_apply, hexp, hw]
    ring
  · filter_upwards [mem_inf_of_left (eventually_ne_cobounded (0 : ℂ))] with z hz0
    rw [mul_assoc, ← Real.rpow_add (norm_pos_iff.2 hz0)]
    congr 2
    ring

/-- **Hankel's expansion of `K_ν`** (DLMF 10.40.2): for every complex order `ν`, every `δ > 0` and
every `N`, as `z → ∞` in `|arg z| ≤ π - δ`,
`K_ν(z) - (π/(2z))^{1/2} e^{-z} ∑_{k < N} a_k(ν) z^{-k} = O(|e^{-z}| |z|^{-N - 1/2})`. -/
theorem isBigO_besselK_sub_sum (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (fun z ↦ besselK ν z - (π / (2 * z)) ^ (1 / 2 : ℂ) * cexp (-z) *
        ∑ k ∈ Finset.range N, hankelCoeff ν k / z ^ k)
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ}]
      fun z ↦ ‖cexp (-z)‖ * ‖z‖ ^ (-(N : ℝ) - 1 / 2) := by
  rcases lt_or_ge (-(1 / 2)) ν.re with hν | hν
  · exact isBigO_besselK_sub_sum_of_neg_half_lt hν hδ N
  · simpa only [besselK_neg, hankelCoeff_neg] using
      isBigO_besselK_sub_sum_of_neg_half_lt (ν := -ν) (by rw [neg_re]; linarith) hδ N

/-! ### The positive axis -/

/-- **The leading asymptotic of `K_ν` on the positive axis** (DLMF 10.40.2): for every complex order
`ν`, `K_ν(x) ~ (π/(2x))^{1/2} e^{-x}` as `x → ∞`. -/
theorem isEquivalent_positiveAxisBesselK (ν : ℂ) :
    positiveAxisBesselK ν ~[atTop] fun x : ℝ ↦ ((√(π / (2 * x)) * Real.exp (-x) : ℝ) : ℂ) := by
  have h := (isBigO_besselK_sub_sum ν Real.pi_pos 1).comp_tendsto
    (tendsto_ofReal_atTop_cobounded_sector le_rfl)
  have ho : (fun x : ℝ ↦ ‖cexp (-(x : ℂ))‖ * ‖(x : ℂ)‖ ^ (-((1 : ℕ) : ℝ) - 1 / 2)) =o[atTop]
      fun x : ℝ ↦ ((√(π / (2 * x)) * Real.exp (-x) : ℝ) : ℂ) := by
    have hinv : (fun x : ℝ ↦ x⁻¹) =o[atTop] fun _ ↦ (1 : ℝ) :=
      (isLittleO_one_iff ℝ).mpr tendsto_inv_atTop_zero
    have := (isBigO_refl (fun x : ℝ ↦ √(π / (2 * x)) * Real.exp (-x)) atTop).mul_isLittleO hinv
    refine IsLittleO.of_norm_right ((this.const_mul_left (√(π / 2))⁻¹).congr' ?_ ?_)
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have ha : √(π / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hs : √(π / (2 * x)) = √(π / 2) / √x := by
        rw [← Real.sqrt_div (by positivity), div_div]
      rw [hs, norm_exp, neg_re, ofReal_re, norm_real, Real.norm_of_nonneg hx.le,
        Real.rpow_sub hx, ← Real.sqrt_eq_rpow, Nat.cast_one, Real.rpow_neg_one]
      field_simp
    · exact .of_forall fun x ↦ by
        simp only [mul_one, norm_real, Real.norm_of_nonneg
          (mul_nonneg (Real.sqrt_nonneg (π / (2 * x))) (Real.exp_nonneg (-x)))]
  refine (h.trans_isLittleO ho).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hsqrt : ((π : ℂ) / (2 * x)) ^ (1 / 2 : ℂ) = (√(π / (2 * x)) : ℝ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]
    push_cast
    rfl
  simp [besselK_ofReal_eq_positiveAxisBesselK ν hx, -one_div, hsqrt]

/-- **The normalized limit of `K_ν` on the positive axis**: for every complex order `ν` and every
scale `c > 0`, `(2cy/π)^{1/2} e^{cy} K_ν(cy) → 1` as `y → ∞`. -/
theorem tendsto_sqrt_mul_exp_mul_positiveAxisBesselK (ν : ℂ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun y : ℝ ↦ ((√(2 * c * y / π) * Real.exp (c * y) : ℝ) : ℂ) *
      positiveAxisBesselK ν (c * y)) atTop (𝓝 1) := by
  have hne : ∀ᶠ x : ℝ in atTop, ((√(π / (2 * x)) * Real.exp (-x) : ℝ) : ℂ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact ofReal_ne_zero.mpr (by positivity)
  refine (((isEquivalent_iff_tendsto_one hne).mp (isEquivalent_positiveAxisBesselK ν)).comp
    (tendsto_id.const_mul_atTop hc)).congr fun y ↦ ?_
  rw [Function.comp_apply, Pi.div_apply, id, div_eq_inv_mul, ← ofReal_inv, mul_inv,
    ← Real.sqrt_inv, inv_div, Real.exp_neg, inv_inv, mul_assoc]

/-- **Exponential decay of `K_ν` relative to an earlier value**: for every complex order `ν` there
are `U > 0` and `C > 0` with `√v |K_ν(v)| ≤ C e^{-(v - u)} √u |K_ν(u)|` for `U ≤ u ≤ v`. -/
theorem exists_sqrt_mul_norm_positiveAxisBesselK_le (ν : ℂ) :
    ∃ U C : ℝ, 0 < U ∧ 0 < C ∧ ∀ u v : ℝ, U ≤ u → u ≤ v →
      √v * ‖positiveAxisBesselK ν v‖ ≤
        C * Real.exp (-(v - u)) * (√u * ‖positiveAxisBesselK ν u‖) := by
  have h := (tendsto_sqrt_mul_exp_mul_positiveAxisBesselK ν one_pos).norm
  rw [norm_one] at h
  -- `√(2/π) √u e^u |K_ν(u)|` lies between `1/2` and `2` for large `u`
  obtain ⟨U, hU⟩ := eventually_atTop.mp ((h.eventually_const_lt (u := 1 / 2) (by norm_num)).and
    (h.eventually_lt_const (u := 2) (by norm_num)))
  have hn {u : ℝ} (hu : 0 < u) :
      ‖((√(2 * 1 * u / π) * Real.exp (1 * u) : ℝ) : ℂ) * positiveAxisBesselK ν (1 * u)‖ =
        √(2 / π) * (Real.exp u * (√u * ‖positiveAxisBesselK ν u‖)) := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity), one_mul,
      show 2 * 1 * u / π = 2 / π * u by ring, Real.sqrt_mul (by positivity)]
    ring
  refine ⟨max U 1, 4, by positivity, by norm_num, fun u v hu huv ↦ ?_⟩
  have hu0 : 0 < u := (by positivity : (0 : ℝ) < max U 1).trans_le hu
  have h1 := (hU u ((le_max_left _ _).trans hu)).1
  have h2 := (hU v ((le_max_left _ _).trans (hu.trans huv))).2
  rw [hn hu0] at h1
  rw [hn (hu0.trans_le huv)] at h2
  have h3 : Real.exp v * (√v * ‖positiveAxisBesselK ν v‖) ≤
      4 * (Real.exp u * (√u * ‖positiveAxisBesselK ν u‖)) := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < √(2 / π))
    linarith
  calc √v * ‖positiveAxisBesselK ν v‖
      = Real.exp (-v) * (Real.exp v * (√v * ‖positiveAxisBesselK ν v‖)) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-v) * (4 * (Real.exp u * (√u * ‖positiveAxisBesselK ν u‖))) := by gcongr
    _ = _ := by rw [neg_sub, sub_eq_neg_add, Real.exp_add]; ring

end Complex
