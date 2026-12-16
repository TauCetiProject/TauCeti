/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.K.Basic
public import TauCeti.Analysis.SpecialFunctions.SchlafliIntegral.Amplitude
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.LaplaceTransform.BinomialKernel
import TauCeti.Analysis.SpecialFunctions.Bessel.K.Laplace
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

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
  have hΓ : Gamma (ν + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos hre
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
    have hsum : ∑ k ∈ Finset.range N, hankelCoeff ν k / z ^ k = (Gamma (ν + 1 / 2))⁻¹ *
        ∑ k ∈ Finset.range N, Ring.choose (ν - 1 / 2) k * Gamma (ν + 1 / 2 + k) *
          (2 * z)⁻¹ ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ringChoose_sub_half_mul_Gamma_add_half_add hν, mul_inv, mul_pow, inv_pow, inv_pow]
      generalize Gamma (ν + 1 / 2) = G at hΓ
      field_simp
    rw [besselK_eq_integral_one_add_div hν (mem_slitPlane_of_abs_arg_le hδ hz hz0), hsum]
    simp only [Function.comp_apply, div_eq_mul_inv, add_sub_assoc,
      show (1 : ℂ) * 2⁻¹ - 1 = -(1 * 2⁻¹) by norm_num, ← sub_eq_add_neg, mul_comm (2 * z)⁻¹]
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

end Complex
