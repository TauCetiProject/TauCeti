/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Coefficients
public import TauCeti.Analysis.SpecialFunctions.Airy.Real
public import TauCeti.Analysis.SpecialFunctions.Airy.Zeta
public import TauCeti.Analysis.SpecialFunctions.SchlafliIntegral.Amplitude
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.LaplaceTransform.BinomialKernel.Basic
import TauCeti.Analysis.SpecialFunctions.Airy.LaplaceIntegral
import TauCeti.Analysis.SpecialFunctions.Pow.Sector

/-!
# The expansion of `Ai` for large argument

With `ζ = (2/3) z^{3/2}` (principal branch), Airy's function has the asymptotic expansion
(DLMF 9.7.5)

`Ai(z) = e^{-ζ} / (2√π z^{1/4}) (∑_{k < N} (-1)^k u_k ζ^{-k} + O(|ζ|^{-N}))`

as `z → ∞`, with the coefficients `u_k` of DLMF 9.7.2 (`TauCeti.airyU`). This file proves it in
every closed sector `|arg z| ≤ θ` with `θ < 2π/3`, the sectors in which `ζ` stays in a closed
subsector `|arg ζ| ≤ 3θ/2` of the slit plane.

In these sectors the Laplace integral of DLMF 9.5.8 (`TauCeti.airyAi_laplace_integral`) writes
`Ai(z)` as `e^{-ζ}/(2√π z^{1/4} Γ(5/6))` times

`∫₀^∞ e^{-t} t^{-1/6} (1 + t/(2ζ))^{-1/6} dt`,

the Laplace integral of a binomial kernel (`TauCeti.airyAi_eq_integral_one_add_mul`). Its
expansion in powers of `1/(2ζ)`
(`Complex.isBigO_integral_exp_neg_mul_cpow_mul_one_add_mul_cpow_sub_sum`) holds uniformly for
`|arg ζ| ≤ π - δ`, and its coefficients `(-1/6 choose k) Γ(k + 5/6)` are `2^k Γ(5/6)` times
Hankel's coefficients `a_k(1/3) = (1/6)_k (5/6)_k / ((-2)^k k!)`, the coefficients of the
expansion of `K_{1/3}`. These are `(-1)^k u_k` (`TauCeti.hankelCoeff_one_third`). The sectors
beyond `|arg z| = 2π/3`, where `ζ` crosses the negative axis, need the path of the Laplace
integral to be rotated and are not treated here.

On the positive axis the case `N = 1` gives `Ai(x) ∼ e^{-ζ}/(2√π x^{1/4})` as `x → ∞`
(`Real.isEquivalent_airyAi`).

## Main results

* `TauCeti.hankelCoeff_one_third`: `a_k(1/3) = (-1)^k u_k`.
* `TauCeti.isBigO_airyAi_sub_sum_of_lt_two_pi_div_three`: the expansion of `Ai` in the sector
  `|arg z| ≤ θ`, `θ < 2π/3`.
* `Real.isEquivalent_airyAi`: the leading behaviour on the positive axis.

## References

* *NIST Digital Library of Mathematical Functions*, 9.5.8, 9.7.2, 9.7.5 and 10.17.1,
  <https://dlmf.nist.gov/9.5>, <https://dlmf.nist.gov/9.7>, <https://dlmf.nist.gov/10.17>.
-/

public section

open Asymptotics Bornology Filter MeasureTheory Set Topology
open Complex hiding exp continuous_exp
open scoped Real

namespace TauCeti

/-- Hankel's coefficients of order `1/3` are the Airy coefficients up to sign:
`a_k(1/3) = (-1)^k u_k` (DLMF 9.7.2 and 10.17.1). -/
theorem hankelCoeff_one_third (k : ℕ) : hankelCoeff (1 / 3) k = (-1) ^ k * (airyU k : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hU : (airyU (k + 1) : ℂ) =
        (6 * k + 1) * (6 * k + 3) * (6 * k + 5) / ((2 * k + 1) * 216 * (k + 1)) * airyU k := by
      rw [Nat.airyU_succ]
      push_cast
      ring
    have h1 : (2 * k + 1 : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
    have h2 : (k + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero k
    rw [hankelCoeff_succ, ih, hU, pow_succ]
    field_simp
    ring

/-! ### The expansion -/

/-- As `z → ∞` in `|arg z| ≤ θ`, `ζ = (2/3) z^{3/2}` tends to `∞` in `|arg ζ| ≤ 3θ/2`. -/
private theorem tendsto_two_thirds_mul_cpow_cobounded_sector (θ : ℝ) :
    Tendsto (fun z : ℂ ↦ (2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ θ})
      (cobounded ℂ ⊓ 𝓟 {w | |arg w| ≤ 3 / 2 * θ}) := by
  have h := tendsto_cpow_cobounded_sector (r := 3 / 2) (by norm_num) θ
  push_cast at h
  refine (tendsto_const_mul_cobounded_sector (u := 2 / 3) (by norm_num) fun w hw _ ↦ ?_).comp h
  rwa [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring, arg_ofReal_mul (by norm_num)]

/-- **The expansion of `Ai` for large argument** (DLMF 9.7.5), in the sectors `|arg z| ≤ θ` with
`θ < 2π/3`. Writing `ζ = (2/3) z^{3/2}`, for every `N`, as `z → ∞` in the sector,
`Ai(z) - e^{-ζ}/(2√π z^{1/4}) ∑_{k < N} (-1)^k u_k ζ^{-k} = O(|e^{-ζ} / z^{1/4}| |ζ|^{-N})`. -/
theorem isBigO_airyAi_sub_sum_of_lt_two_pi_div_three {θ : ℝ} (hθ : θ < 2 * π / 3) (N : ℕ) :
    (fun z : ℂ ↦ airyAi z - cexp (-((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) / (2 * √π * z ^ (1 / 4 : ℂ)) *
        ∑ k ∈ Finset.range N, (-1) ^ k * (airyU k : ℂ) / ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) ^ k)
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ θ}]
      fun z ↦ ‖cexp (-((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) / z ^ (1 / 4 : ℂ)‖ /
        ‖(2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)‖ ^ N := by
  have hδ : 0 < π - 3 / 2 * θ := by linarith
  -- the expansion of the binomial kernel, at `w = 1/(2ζ)`
  have hint := (isBigO_integral_exp_neg_mul_cpow_mul_one_add_mul_cpow_sub_sum
    (a := 5 / 6) (by norm_num) (-(1 / 6)) N hδ)
  rw [sub_sub_cancel] at hint
  have hint := hint.comp_tendsto ((tendsto_inv_ofReal_mul_cobounded_sector two_pos _).comp
    (tendsto_two_thirds_mul_cpow_cobounded_sector θ))
  rw [ofReal_ofNat] at hint
  have hpre : (fun z ↦ cexp (-((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) / (2 * √π * z ^ (1 / 4 : ℂ)) /
      Complex.Gamma (5 / 6)) =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ θ}]
      fun z ↦ ‖cexp (-((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) / z ^ (1 / 4 : ℂ)‖ := by
    refine IsBigO.of_bound ‖(2 * √π * Complex.Gamma (5 / 6) : ℂ)⁻¹‖
      (Eventually.of_forall fun z ↦ le_of_eq ?_)
    rw [norm_norm, ← norm_mul]
    congr 1
    ring
  have hpow : (fun z ↦ (2 * ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)))⁻¹ ^ N)
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ θ}] fun z ↦ (‖(2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)‖ ^ N)⁻¹ := by
    refine IsBigO.of_bound (2⁻¹ ^ N) (Eventually.of_forall fun z ↦ le_of_eq ?_)
    simp only [norm_pow, norm_inv, norm_mul, Complex.norm_two, Real.norm_eq_abs, abs_norm]
    ring
  -- the coefficients `(-1/6 choose k) Γ(k + 5/6)` are `2^k Γ(5/6) (-1)^k u_k`
  have hsum (ζ : ℂ) : ∑ k ∈ Finset.range N, (-1) ^ k * (airyU k : ℂ) / ζ ^ k =
      (Complex.Gamma (5 / 6))⁻¹ * ∑ k ∈ Finset.range N,
        Ring.choose (-(1 / 6) : ℂ) k * Complex.Gamma (5 / 6 + k) * (2 * ζ)⁻¹ ^ k := by
    have e₁ : (1 / 3 : ℂ) - 1 / 2 = -(1 / 6) := by norm_num
    have e₂ : (1 / 3 : ℂ) + 1 / 2 = 5 / 6 := by norm_num
    simp_rw [← hankelCoeff_one_third]
    rw [sum_hankelCoeff_div_pow_eq (ne_neg_natCast_of_re_pos (by norm_num)), e₁, e₂]
  refine (hpre.mul (hint.trans hpow)).congr' ?_
    (Eventually.of_forall fun z ↦ (div_eq_mul_inv _ _).symm)
  filter_upwards [mem_inf_of_left (eventually_ne_cobounded (0 : ℂ)),
    mem_inf_of_right (mem_principal_self _)] with z hz0 (hz : |arg z| ≤ θ)
  rw [airyAi_eq_integral_one_add_mul hz0 (hz.trans_lt hθ), hsum]
  simp only [Function.comp_apply]
  ring

/-! ### The positive axis -/

/-- **Leading behaviour of `Ai` on the positive axis** (DLMF 9.7.5 with one term): as `x → ∞`,
`Ai(x) ∼ e^{-ζ} / (2√π x^{1/4})` with `ζ = (2/3) x^{3/2}`. -/
theorem _root_.Real.isEquivalent_airyAi :
    Real.airyAi ~[atTop] fun x ↦ Real.exp (-Real.airyZeta x) / (2 * √π * x ^ (1 / 4 : ℝ)) := by
  have h := ((isBigO_airyAi_sub_sum_of_lt_two_pi_div_three (θ := π - π)
    (by linarith [Real.pi_pos]) 1).comp_tendsto
      (tendsto_ofReal_atTop_cobounded_sector le_rfl)).norm_left
  -- on the positive axis every term of the expansion is real
  have hζ (x : ℝ) (hx : 0 < x) : (2 / 3 : ℂ) * (x : ℂ) ^ (3 / 2 : ℂ) = Real.airyZeta x :=
    (Real.ofReal_airyZeta hx.le).symm
  have hq (x : ℝ) (hx : 0 < x) : (x : ℂ) ^ (1 / 4 : ℂ) = ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by
    rw [ofReal_cpow hx.le]
    norm_num
  have h1 : (fun x ↦ Real.airyAi x - Real.exp (-Real.airyZeta x) / (2 * √π * x ^ (1 / 4 : ℝ)))
      =O[atTop] fun x ↦ Real.exp (-Real.airyZeta x) / x ^ (1 / 4 : ℝ) / Real.airyZeta x := by
    refine (h.congr' ?_ ?_).of_norm_left
    · filter_upwards [eventually_gt_atTop 0] with x hx
      simp only [Function.comp_apply, Finset.sum_range_one, pow_zero, airyU_zero, hζ x hx, hq x hx]
      rw [← Real.ofReal_real_airyAi, ← norm_real]
      congr 1
      push_cast
      ring
    · filter_upwards [eventually_gt_atTop 0] with x hx
      simp only [Function.comp_apply, hζ x hx, hq x hx, pow_one, ← ofReal_neg, ← ofReal_exp,
        ← ofReal_div, norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (Real.airyZeta_pos hx), abs_of_pos (by positivity)]
  have h2 : (fun x ↦ Real.exp (-Real.airyZeta x) / x ^ (1 / 4 : ℝ) / Real.airyZeta x) =o[atTop]
      fun x ↦ Real.exp (-Real.airyZeta x) / (2 * √π * x ^ (1 / 4 : ℝ)) := by
    have hπ : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    have ht : Tendsto (fun x ↦ 2 * √π * (Real.airyZeta x)⁻¹) atTop (𝓝 0) := by
      simpa using Real.tendsto_airyZeta_atTop.inv_tendsto_atTop.const_mul (2 * √π)
    refine ((isBigO_refl (fun x ↦ Real.exp (-Real.airyZeta x) / (2 * √π * x ^ (1 / 4 : ℝ)))
      atTop).mul_isLittleO ((isLittleO_one_iff ℝ).2 ht)).congr' (Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ mul_one _)
    field_simp
  exact (h1.trans_isLittleO h2).isEquivalent

end TauCeti
