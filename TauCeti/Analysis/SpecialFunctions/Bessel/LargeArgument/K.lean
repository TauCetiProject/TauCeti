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
import TauCeti.RingTheory.Binomial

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
open scoped Nat Real

namespace Complex

/-! ### The expansion -/

/-- The coefficients of the expansion of the Laplace integral of `K_ν` are Hankel's:
`(ν - 1/2 choose k) Γ(ν + 1/2 + k) = 2^k a_k(ν) Γ(ν + 1/2)`. -/
private theorem ringChoose_mul_Gamma_add {ν : ℂ} (hν : -(1 / 2) < ν.re) (k : ℕ) :
    Ring.choose (ν - 1 / 2) k * Gamma (ν + 1 / 2 + k) =
      2 ^ k * hankelCoeff ν k * Gamma (ν + 1 / 2) := by
  have hre : 0 < (ν + 1 / 2).re := by simp; linarith
  have hf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have hchoose := TauCeti.Ring.factorial_mul_choose_mul_neg_one_pow (ν - 1 / 2) k
  rw [neg_sub] at hchoose
  rw [Gamma_add_natCast_eq_ascPochhammer_eval_mul (ne_neg_natCast_of_re_pos hre),
    hankelCoeff_eq_ascPochhammer, ← hchoose, add_comm ν,
    show (-2 : ℂ) = -1 * 2 by norm_num, mul_pow]
  field_simp

/-- The prefactor `(π/(2z))^{1/2} e^{-z}` is `O(|e^{-z}| |z|^{-1/2})`. -/
private theorem isBigO_prefactor (l : Filter ℂ) :
    (fun z : ℂ ↦ (π / (2 * z)) ^ (1 / 2 : ℂ) * cexp (-z)) =O[l]
      fun z ↦ ‖cexp (-z)‖ * ‖z‖ ^ (-(1 / 2) : ℝ) := by
  refine IsBigO.of_bound ((π / 2) ^ (1 / 2 : ℝ)) (Eventually.of_forall fun z ↦ ?_)
  have h : ‖((π : ℂ) / (2 * z)) ^ (1 / 2 : ℂ)‖ = (π / 2) ^ (1 / 2 : ℝ) * ‖z‖ ^ (-(1 / 2) : ℝ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, norm_cpow_real, norm_div, norm_mul,
      norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_two, ← div_div,
      div_eq_mul_inv _ ‖z‖,
      Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (norm_nonneg z),
      Real.rpow_neg (norm_nonneg z)]
  rw [norm_mul, h, norm_mul, norm_norm, Real.norm_of_nonneg (by positivity)]
  exact le_of_eq (by ring)

/-- As `z → ∞` in the sector `|arg z| ≤ π - δ`, `(2z)⁻¹ → 0` in the same sector. -/
private theorem tendsto_inv_two_mul_sector (δ : ℝ) :
    Tendsto (fun z : ℂ ↦ (2 * z)⁻¹) (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ})
      (𝓝 0 ⊓ 𝓟 {w | |arg w| ≤ π - δ}) := by
  refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
  · have h := (tendsto_inv₀_cobounded (α := ℂ)).const_mul 2⁻¹
    simp only [mul_zero, ← mul_inv] at h
    exact h.mono_left inf_le_left
  · filter_upwards [mem_inf_of_right (mem_principal_self _)] with z (hz : |arg z| ≤ π - δ)
    have h2 : arg (2 * z) = arg z := by exact_mod_cast arg_ofReal_mul two_pos z
    change |arg (2 * z)⁻¹| ≤ π - δ
    rwa [abs_arg_inv, h2]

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
    hδ).comp_tendsto (tendsto_inv_two_mul_sector δ)
  have hpow : (fun z : ℂ ↦ (2 * z)⁻¹ ^ N) =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ}]
      fun z ↦ ‖z‖ ^ (-(N : ℝ)) := by
    refine IsBigO.of_bound (2⁻¹ ^ N) (Eventually.of_forall fun z ↦ le_of_eq ?_)
    rw [Real.rpow_neg (norm_nonneg z), Real.rpow_natCast, norm_pow, norm_inv, norm_mul,
      Complex.norm_two, norm_inv, norm_pow, norm_norm, mul_inv, mul_pow, inv_pow ‖z‖]
  refine ((isBigO_prefactor _).mul ((hint.trans hpow).const_mul_left
    (Gamma (ν + 1 / 2))⁻¹)).congr' ?_ ?_
  · filter_upwards [mem_inf_of_left (eventually_ne_cobounded (0 : ℂ)),
      mem_inf_of_right (mem_principal_self _)] with z hz0 (hz : |arg z| ≤ π - δ)
    have hsum : ∑ k ∈ Finset.range N, hankelCoeff ν k / z ^ k = (Gamma (ν + 1 / 2))⁻¹ *
        ∑ k ∈ Finset.range N, Ring.choose (ν - 1 / 2) k * Gamma (ν + 1 / 2 + k) *
          (2 * z)⁻¹ ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ringChoose_mul_Gamma_add hν, mul_inv, mul_pow, inv_pow, inv_pow]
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
