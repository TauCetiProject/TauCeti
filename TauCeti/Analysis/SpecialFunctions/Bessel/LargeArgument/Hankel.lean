/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Hankel
public import TauCeti.Analysis.SpecialFunctions.SchlafliIntegral.Amplitude
import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.Rotation
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Bessel
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.LargeArgument
import TauCeti.Analysis.SpecialFunctions.Pow.TwoDivPi

/-!
# Hankel's expansions of `H⁽¹⁾_ν` and `H⁽²⁾_ν` for large argument

Put `ω = z - νπ/2 - π/4`. For every complex order `ν`, every `N` and every `δ > 0`, as `z → ∞`,

`H⁽¹⁾_ν(z) = (2/(πz))^{1/2} e^{iω} (∑_{k < N} iᵏ a_k(ν) z^{-k} + O(|z|^{-N}))`
in `-π + δ ≤ arg z < π`, and

`H⁽²⁾_ν(z) = (2/(πz))^{1/2} e^{-iω} (∑_{k < N} (-i)ᵏ a_k(ν) z^{-k} + O(|z|^{-N}))`
in `-π < arg z ≤ π - δ`

(DLMF 10.17.5 and 10.17.6), where `a_k(ν)` are Hankel's coefficients `TauCeti.hankelCoeff`. For
`δ ≤ π` both sectors contain the positive real axis, where the two functions are the outgoing and
the incoming cylindrical wave for the time factor `e^{-it}`.

The function `H⁽¹⁾_ν(z)` is an elementary factor times Tricomi's function `U(ν + 1/2, 2ν + 1, -2iz)`
at `ph(-2iz) = arg z - π/2` (`Complex.hankelH1_eq_kummerULog`, DLMF 10.16.6), so the first expansion
is that of `U` in `|ph| ≤ 3π/2 - min δ π` (`Complex.isBigO_kummerULog_sub_sum`, DLMF 13.7.3). For
`arg z ≤ -π/2` the point `-2iz` is reached across the cut of `U`, and of `K_ν`, which is why the
expansion of `K_ν(-iz)` alone covers only `-π/2 < arg z`. The expansion of `H⁽²⁾_ν` follows by
conjugation.

DLMF states the expansions in `-π + δ ≤ arg z ≤ 2π - δ` for `H⁽¹⁾_ν` and `-2π + δ ≤ arg z ≤ π - δ`
for `H⁽²⁾_ν`. For `0 < δ ≤ π` the sectors here are the parts of these on which the principal
branches are holomorphic.

Since `H⁽¹⁾_{ν+1}` has the leading term of `-i H⁽¹⁾_ν`, the derivative satisfies
`(H⁽¹⁾_ν)′(z) - i H⁽¹⁾_ν(z) = O(|e^{iω}| |z|^{-3/2})`, one order smaller than `H⁽¹⁾_ν` itself. On
the positive axis this is the Sommerfeld radiation condition for the outgoing cylindrical wave.

## Main results

* `Complex.isBigO_hankelH1_sub_sum`, `Complex.isBigO_hankelH2_sub_sum`: the expansions.
* `Complex.isBigO_deriv_hankelH1_sub`, `Complex.isBigO_deriv_hankelH2_add`: the derivatives to
  leading order.
* `Complex.isBigO_hankelH1_ofReal_sub_sum`, `Complex.isBigO_hankelH2_ofReal_sub_sum`,
  `Complex.isBigO_deriv_hankelH1_ofReal_sub`, `Complex.isBigO_deriv_hankelH2_ofReal_add`: the same
  on the positive axis, with the bounds as powers of `x`.
* `Complex.isBigO_hankelH1_ofReal`, `Complex.isBigO_hankelH2_ofReal`,
  `Complex.isBigO_besselJ_ofReal`: `H⁽¹⁾_ν(x)`, `H⁽²⁾_ν(x)` and `J_ν(x)` are `O(x^{-1/2})` as
  `x → +∞`.
* `Complex.isBigO_hankelH1_add_one_ofReal_add`, `Complex.isBigO_hankelH2_add_one_ofReal_sub`:
  `H⁽¹⁾_{ν+1}(x) + i H⁽¹⁾_ν(x)` and `H⁽²⁾_{ν+1}(x) - i H⁽²⁾_ν(x)` are `O(x^{-3/2})`.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997, Chapter 7, (4.03)–(4.04),
  p. 238.
* N. M. Temme, *Special Functions*, Wiley, 1996, (9.48)–(9.51), pp. 238–239.
* *NIST Digital Library of Mathematical Functions*, 10.7.8, 10.16.6, 10.17.5, 10.17.6 and
  13.7.3, <https://dlmf.nist.gov/10.7>, <https://dlmf.nist.gov/10.16>,
  <https://dlmf.nist.gov/10.17>, <https://dlmf.nist.gov/13.7>.
-/

public section

open Asymptotics Bornology Filter Set TauCeti Topology
open scoped ComplexConjugate Nat Real

namespace Complex

/-! ### The leading term -/

/-- The base `2/(πz)` of the prefactor of the Hankel functions has argument `-arg z` off the
negative real axis. -/
private theorem arg_two_div_pi_mul {z : ℂ} (hz : arg z ≠ π) : arg (2 / (π * z)) = -arg z := by
  have h : (2 : ℂ) / (π * z) = ((2 / π : ℝ) : ℂ) / z := by
    push_cast
    rw [div_div]
  rw [h, arg_ofReal_div _ (by positivity) hz]

/-- The factor in front of `U` in `Complex.hankelH1_eq_kummerULog`, times the leading term
`e^{-(ν + 1/2)ζ}` of `U` at `ζ = log (2z) - πi/2`, is the leading term of `H⁽¹⁾_ν`. -/
private theorem prefactor_mul_cexp_eq (ν : ℂ) {z : ℂ} (hz0 : z ≠ 0) (hz : arg z ≠ π) :
    -(2 * I / √π) * cexp (-(ν * π * I)) * (2 * z) ^ ν * cexp (I * z) *
        cexp (-((ν + 1 / 2) * (log (2 * z) - π / 2 * I))) =
      (2 / (π * z)) ^ (1 / 2 : ℂ) * cexp (I * (z - ν * π / 2 - π / 4)) := by
  have hI : -(2 * I / √π : ℂ) = 2 / √π * cexp (-π / 2 * I) := by
    rw [exp_neg_pi_div_two_mul_I]
    ring
  rw [two_div_pi_mul_cpow_one_half_eq_exp hz0 hz, hI,
    cpow_def_of_ne_zero (mul_ne_zero two_ne_zero hz0)]
  simp only [mul_assoc, ← exp_add]
  refine congrArg (2 / √π * cexp ·) ?_
  ring

/-- The remainder term of `U`, times the factor in front, is of the order of the bound. -/
private theorem isBigO_leading_mul (ν : ℂ) (N : ℕ) {l : Filter ℂ} (hl : ∀ᶠ z in l, z ≠ 0) :
    (fun z ↦ (2 / (π * z)) ^ (1 / 2 : ℂ) * cexp (I * (z - ν * π / 2 - π / 4)) *
        cexp (-(N * (log (2 * z) - π / 2 * I))))
      =O[l] fun z ↦ ‖cexp (I * (z - ν * π / 2 - π / 4))‖ * ‖z‖ ^ (-(N : ℝ) - 1 / 2) := by
  refine IsBigO.of_bound ((2 / π) ^ (1 / 2 : ℝ) * 2 ^ (-(N : ℝ)))
    (hl.mono fun z hz0 ↦ le_of_eq ?_)
  have hz : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hexp : ‖cexp (-(N * (log (2 * z) - π / 2 * I)))‖ = 2 ^ (-(N : ℝ)) * ‖z‖ ^ (-(N : ℝ)) := by
    rw [← Real.mul_rpow zero_le_two hz.le, Real.rpow_def_of_pos (by positivity), norm_exp]
    simp [log_re, mul_comm]
  rw [norm_mul, norm_mul, norm_two_div_pi_mul_cpow_one_half, hexp, norm_mul, norm_norm,
    Real.norm_of_nonneg (by positivity),
    show -(N : ℝ) - 1 / 2 = -(1 / 2) + -(N : ℝ) by ring, Real.rpow_add hz]
  ring

/-- The terms of the expansion of `U(ν + 1/2, 2ν + 1, ·)` at `ζ = log (2z) - πi/2` are those of the
expansion of `H⁽¹⁾_ν` at `z`. -/
private theorem ascPochhammer_mul_cexp_eq (ν : ℂ) (k : ℕ) {z : ℂ} (hz0 : z ≠ 0) :
    (ascPochhammer ℂ k).eval (ν + 1 / 2) *
          (ascPochhammer ℂ k).eval (ν + 1 / 2 - (2 * ν + 1) + 1) / k ! * (-1) ^ k *
        cexp (-(k * (log (2 * z) - π / 2 * I))) = I ^ k * hankelCoeff ν k / z ^ k := by
  have hexp : cexp (-(k * (log (2 * z) - π / 2 * I))) = (I / (2 * z)) ^ k := by
    rw [← mul_neg, exp_natCast_mul, neg_sub, exp_sub, exp_log (mul_ne_zero two_ne_zero hz0),
      exp_pi_div_two_mul_I]
  rw [hexp, hankelCoeff_eq_ascPochhammer, show ν + 1 / 2 - (2 * ν + 1) + 1 = 1 / 2 - ν by ring,
    add_comm ν, div_pow, mul_pow, neg_pow (2 : ℂ) k]
  simp only [div_eq_mul_inv, mul_inv, ← inv_pow, inv_neg_one]
  ring

/-! ### The expansions -/

/-- **Hankel's expansion of `H⁽¹⁾_ν`** (DLMF 10.17.5): for every complex order `ν`, every `δ > 0`
and every `N`, as `z → ∞` in `-π + δ ≤ arg z < π`, with `ω = z - νπ/2 - π/4`,
`H⁽¹⁾_ν(z) - (2/(πz))^{1/2} e^{iω} ∑_{k < N} iᵏ a_k(ν) z^{-k} = O(|e^{iω}| |z|^{-N - 1/2})`. -/
theorem isBigO_hankelH1_sub_sum (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (fun z ↦ hankelH1 ν z - (2 / (π * z)) ^ (1 / 2 : ℂ) * cexp (I * (z - ν * π / 2 - π / 4)) *
        ∑ k ∈ Finset.range N, I ^ k * hankelCoeff ν k / z ^ k)
      =O[cobounded ℂ ⊓ 𝓟 {z | -π + δ ≤ arg z ∧ arg z ≠ π}]
      fun z ↦ ‖cexp (I * (z - ν * π / 2 - π / 4))‖ * ‖z‖ ^ (-(N : ℝ) - 1 / 2) := by
  have hmem : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 {z | -π + δ ≤ arg z ∧ arg z ≠ π}, z ≠ 0 ∧ arg z ≠ π := by
    filter_upwards [mem_inf_of_left (eventually_ne_cobounded (0 : ℂ)),
      mem_inf_of_right (mem_principal_self _)] with z hz0 hz using ⟨hz0, hz.2⟩
  -- `log (2z) - πi/2` stays in the strip in which the expansion of `U` holds
  have hlim : Tendsto (fun z ↦ log (2 * z) - π / 2 * I)
      (cobounded ℂ ⊓ 𝓟 {z | -π + δ ≤ arg z ∧ arg z ≠ π})
      (comap re atTop ⊓ 𝓟 {w | |w.im| ≤ 3 * π / 2 - min δ π}) := by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
    · refine ((tendsto_comap_iff.1 (tendsto_log_cobounded.comp
        (tendsto_mul_left_cobounded two_ne_zero))).mono_left inf_le_left).congr fun z ↦ ?_
      simp
    · filter_upwards [mem_inf_of_right (mem_principal_self _)] with z ⟨hz, _⟩
      have h : (log (2 * z) - π / 2 * I).im = arg z - π / 2 := by simp [log_im]
      rw [h, abs_le]
      constructor <;> linarith [min_le_left δ π, min_le_right δ π, arg_le_pi z]
  refine (((isBigO_refl (fun z ↦ -(2 * I / √π) * cexp (-(ν * π * I)) * (2 * z) ^ ν *
    cexp (I * z)) _).mul ((isBigO_kummerULog_sub_sum (ν + 1 / 2) (2 * ν + 1)
      (lt_min hδ Real.pi_pos) N).comp_tendsto hlim)).congr' ?_ ?_).trans
        (isBigO_leading_mul ν N (hmem.mono fun _ h ↦ h.1))
  · filter_upwards [hmem] with z ⟨hz0, hz⟩
    rw [Function.comp_apply, mul_sub, ← hankelH1_eq_kummerULog ν hz0, ← mul_assoc,
      prefactor_mul_cexp_eq ν hz0 hz]
    simp only [ascPochhammer_mul_cexp_eq ν _ hz0]
  · filter_upwards [hmem] with z ⟨hz0, hz⟩
    rw [Function.comp_apply, ← prefactor_mul_cexp_eq ν hz0 hz, add_mul _ (N : ℂ), neg_add,
      exp_add, ← mul_assoc]

/-- **Hankel's expansion of `H⁽²⁾_ν`** (DLMF 10.17.6): for every complex order `ν`, every `δ > 0`
and every `N`, as `z → ∞` in `-π < arg z ≤ π - δ`, with `ω = z - νπ/2 - π/4`,
`H⁽²⁾_ν(z) - (2/(πz))^{1/2} e^{-iω} ∑_{k < N} (-i)ᵏ a_k(ν) z^{-k} = O(|e^{-iω}| |z|^{-N - 1/2})`. -/
theorem isBigO_hankelH2_sub_sum (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (fun z ↦ hankelH2 ν z - (2 / (π * z)) ^ (1 / 2 : ℂ) * cexp (-I * (z - ν * π / 2 - π / 4)) *
        ∑ k ∈ Finset.range N, (-I) ^ k * hankelCoeff ν k / z ^ k)
      =O[cobounded ℂ ⊓ 𝓟 {z | arg z ≤ π - δ}]
      fun z ↦ ‖cexp (-I * (z - ν * π / 2 - π / 4))‖ * ‖z‖ ^ (-(N : ℝ) - 1 / 2) := by
  have hπ {z : ℂ} (hz : arg z ≤ π - δ) : arg z ≠ π := by linarith [Real.pi_pos]
  have hconj : Tendsto conj (cobounded ℂ ⊓ 𝓟 {z | arg z ≤ π - δ})
      (cobounded ℂ ⊓ 𝓟 {z | -π + δ ≤ arg z ∧ arg z ≠ π}) := by
    refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
    · rw [← tendsto_norm_atTop_iff_cobounded]
      simpa only [norm_conj] using tendsto_norm_cobounded_atTop.mono_left inf_le_left
    · filter_upwards [mem_inf_of_right (mem_principal_self _)] with z (hz : arg z ≤ π - δ)
      have h : arg (conj z) = -arg z := by rw [arg_conj, ite_eq_right (hπ hz)]
      exact ⟨by rw [h]; linarith, by rw [h]; linarith [neg_pi_lt_arg z]⟩
  have hexp (z : ℂ) : cexp (I * (conj z - conj ν * π / 2 - π / 4)) =
      conj (cexp (-I * (z - ν * π / 2 - π / 4))) := by
    rw [← exp_conj]
    simp [map_ofNat]
  -- the expansion of `H⁽¹⁾` at the conjugate order and argument is the conjugate of the claim
  refine isBigO_norm_left.1 ((((isBigO_hankelH1_sub_sum (conj ν) hδ N).comp_tendsto
    hconj).norm_left).congr' ?_ (Eventually.of_forall fun z ↦ ?_))
  · filter_upwards [mem_inf_of_right (mem_principal_self _)] with z (hz : arg z ≤ π - δ)
    have hz' : arg (conj z) ≠ π := by
      rw [arg_conj, ite_eq_right (hπ hz)]
      linarith [neg_pi_lt_arg z]
    have hroot : (2 / (π * conj z)) ^ (1 / 2 : ℂ) = conj ((2 / (π * z)) ^ (1 / 2 : ℂ)) := by
      have h := cpow_conj (2 / (π * conj z)) (1 / 2) (by
        rw [arg_two_div_pi_mul hz']
        linarith [neg_pi_lt_arg (conj z)])
      simpa [map_ofNat] using h
    rw [Function.comp_apply, hankelH1_conj ν (hπ hz), hexp, hroot, ← norm_conj (hankelH2 ν z - _)]
    simp only [map_sub, map_mul, map_sum, map_div₀, map_pow, map_neg, conj_I, neg_neg,
      hankelCoeff_conj]
  · simp only [Function.comp_apply, hexp, norm_conj]

/-! ### The derivatives to leading order -/

/-- Combining the two leading terms in `(H_ν)′ = (ν/z) H_ν - H_{ν+1}`, when the leading term of
`g = H_{ν+1}` is `b` times the leading term `P e` of `f = H_ν`. -/
private theorem isBigO_div_mul_sub_add {l : Filter ℂ} {f g P e : ℂ → ℂ} (ν b : ℂ)
    (hf₀ : f =O[l] fun z ↦ ‖e z‖ * ‖z‖ ^ (-(1 / 2) : ℝ))
    (hf : (fun z ↦ f z - P z * e z) =O[l] fun z ↦ ‖e z‖ * ‖z‖ ^ (-(3 / 2) : ℝ))
    (hg : (fun z ↦ g z - P z * (b * e z)) =O[l] fun z ↦ ‖e z‖ * ‖z‖ ^ (-(3 / 2) : ℝ)) :
    (fun z ↦ ν / z * f z - g z + b * f z) =O[l] fun z ↦ ‖e z‖ * ‖z‖ ^ (-(3 / 2) : ℝ) := by
  have hν : (fun z : ℂ ↦ ν / z) =O[l] fun z ↦ ‖z‖⁻¹ :=
    IsBigO.of_bound ‖ν‖ (Eventually.of_forall fun z ↦ by simp [div_eq_mul_inv])
  have h₀ : (fun z ↦ ν / z * f z) =O[l] fun z ↦ ‖e z‖ * ‖z‖ ^ (-(3 / 2) : ℝ) := by
    refine (hν.mul hf₀).congr_right fun z ↦ ?_
    rw [show (-(3 / 2) : ℝ) = -1 + -(1 / 2) by norm_num,
      Real.rpow_add' (norm_nonneg z) (by norm_num), Real.rpow_neg_one]
    ring
  exact ((h₀.sub hg).add (hf.const_mul_left b)).congr_left fun z ↦ by ring

/-- **The derivative of `H⁽¹⁾_ν` to leading order**: for every `δ > 0`, as `z → ∞` in
`-π + δ ≤ arg z < π`, with `ω = z - νπ/2 - π/4`,
`(H⁽¹⁾_ν)′(z) - i H⁽¹⁾_ν(z) = O(|e^{iω}| |z|^{-3/2})`. -/
theorem isBigO_deriv_hankelH1_sub (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    (fun z ↦ deriv (hankelH1 ν) z - I * hankelH1 ν z)
      =O[cobounded ℂ ⊓ 𝓟 {z | -π + δ ≤ arg z ∧ arg z ≠ π}]
      fun z ↦ ‖cexp (I * (z - ν * π / 2 - π / 4))‖ * ‖z‖ ^ (-(3 / 2) : ℝ) := by
  have hexp (z : ℂ) : cexp (I * (z - (ν + 1) * π / 2 - π / 4)) =
      -I * cexp (I * (z - ν * π / 2 - π / 4)) := by
    rw [← exp_neg_pi_div_two_mul_I, ← exp_add]
    congr 1
    ring
  refine (isBigO_div_mul_sub_add (f := hankelH1 ν) (g := hankelH1 (ν + 1))
    (P := fun z ↦ (2 / (π * z)) ^ (1 / 2 : ℂ)) (e := fun z ↦ cexp (I * (z - ν * π / 2 - π / 4)))
    ν (-I)
    ((isBigO_hankelH1_sub_sum ν hδ 0).congr (fun z ↦ by simp) (fun z ↦ by norm_num))
    ((isBigO_hankelH1_sub_sum ν hδ 1).congr (fun z ↦ by simp) (fun z ↦ by norm_num))
    ((isBigO_hankelH1_sub_sum (ν + 1) hδ 1).congr (fun z ↦ by simp [hexp])
      (fun z ↦ by norm_num [hexp]))).congr' ?_ .rfl
  filter_upwards [mem_inf_of_left (eventually_ne_cobounded (0 : ℂ)),
    mem_inf_of_right (mem_principal_self _)] with z hz0 ⟨_, hzπ⟩
  rw [deriv_hankelH1 ν (mem_slitPlane_iff_arg.2 ⟨hzπ, hz0⟩)]
  ring

/-- **The derivative of `H⁽²⁾_ν` to leading order**: for every `δ > 0`, as `z → ∞` in
`-π < arg z ≤ π - δ`, with `ω = z - νπ/2 - π/4`,
`(H⁽²⁾_ν)′(z) + i H⁽²⁾_ν(z) = O(|e^{-iω}| |z|^{-3/2})`. -/
theorem isBigO_deriv_hankelH2_add (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    (fun z ↦ deriv (hankelH2 ν) z + I * hankelH2 ν z)
      =O[cobounded ℂ ⊓ 𝓟 {z | arg z ≤ π - δ}]
      fun z ↦ ‖cexp (-I * (z - ν * π / 2 - π / 4))‖ * ‖z‖ ^ (-(3 / 2) : ℝ) := by
  have hexp (z : ℂ) : cexp (-I * (z - (ν + 1) * π / 2 - π / 4)) =
      I * cexp (-I * (z - ν * π / 2 - π / 4)) := by
    nth_rw 2 [← exp_pi_div_two_mul_I]
    rw [← exp_add]
    congr 1
    ring
  refine (isBigO_div_mul_sub_add (f := hankelH2 ν) (g := hankelH2 (ν + 1))
    (P := fun z ↦ (2 / (π * z)) ^ (1 / 2 : ℂ)) (e := fun z ↦ cexp (-I * (z - ν * π / 2 - π / 4)))
    ν I
    ((isBigO_hankelH2_sub_sum ν hδ 0).congr (fun z ↦ by simp) (fun z ↦ by norm_num))
    ((isBigO_hankelH2_sub_sum ν hδ 1).congr (fun z ↦ by simp) (fun z ↦ by norm_num))
    ((isBigO_hankelH2_sub_sum (ν + 1) hδ 1).congr (fun z ↦ by rw [hexp]; simp)
      (fun z ↦ by rw [hexp, norm_mul, norm_I, one_mul]; norm_num))).congr' ?_ .rfl
  filter_upwards [mem_inf_of_left (eventually_ne_cobounded (0 : ℂ)),
    mem_inf_of_right (mem_principal_self _)] with z hz0 (hz : arg z ≤ π - δ)
  rw [deriv_hankelH2 ν (mem_slitPlane_iff_arg.2 ⟨by linarith [Real.pi_pos], hz0⟩)]

/-! ### The positive real axis -/

/-- Hankel's expansion of `H⁽¹⁾_ν` on the positive axis (DLMF 10.17.5): as `x → +∞`,
`H⁽¹⁾_ν(x) - (2/(πx))^{1/2} e^{iω} ∑_{k < N} iᵏ a_k(ν) x^{-k} = O(x^{-N - 1/2})` with
`ω = x - νπ/2 - π/4`. -/
theorem isBigO_hankelH1_ofReal_sub_sum (ν : ℂ) (N : ℕ) :
    (fun x : ℝ ↦ hankelH1 ν x -
        (2 / (π * x)) ^ (1 / 2 : ℂ) * cexp (I * (x - ν * π / 2 - π / 4)) *
          ∑ k ∈ Finset.range N, I ^ k * hankelCoeff ν k / x ^ k)
      =O[atTop] fun x ↦ x ^ (-(N : ℝ) - 1 / 2) :=
  IsBigO.comp_ofReal_of_norm_cexp_mul_rpow (a := ν * π / 2 + π / 4)
    ((isBigO_hankelH1_sub_sum ν (by positivity : 0 < π / 2) N).congr_right
      fun z ↦ by rw [sub_sub])
    I_re ((eventually_ge_atTop 0).mono fun x hx ↦ by
      simp [arg_ofReal_of_nonneg hx, Real.pi_pos.ne, Real.pi_pos.le])

/-- Hankel's expansion of `H⁽²⁾_ν` on the positive axis (DLMF 10.17.6): as `x → +∞`,
`H⁽²⁾_ν(x) - (2/(πx))^{1/2} e^{-iω} ∑_{k < N} (-i)ᵏ a_k(ν) x^{-k} = O(x^{-N - 1/2})` with
`ω = x - νπ/2 - π/4`. -/
theorem isBigO_hankelH2_ofReal_sub_sum (ν : ℂ) (N : ℕ) :
    (fun x : ℝ ↦ hankelH2 ν x -
        (2 / (π * x)) ^ (1 / 2 : ℂ) * cexp (-I * (x - ν * π / 2 - π / 4)) *
          ∑ k ∈ Finset.range N, (-I) ^ k * hankelCoeff ν k / x ^ k)
      =O[atTop] fun x ↦ x ^ (-(N : ℝ) - 1 / 2) :=
  IsBigO.comp_ofReal_of_norm_cexp_mul_rpow (a := ν * π / 2 + π / 4)
    ((isBigO_hankelH2_sub_sum ν (by positivity : 0 < π / 2) N).congr_right
      fun z ↦ by rw [sub_sub])
    (by simp) ((eventually_ge_atTop 0).mono fun x hx ↦ by
      simp [arg_ofReal_of_nonneg hx, Real.pi_pos.le])

/-- **`H⁽¹⁾_ν` is outgoing**: `(H⁽¹⁾_ν)′(x) - i H⁽¹⁾_ν(x) = O(x^{-3/2})` as `x → +∞`, while `H⁽¹⁾_ν`
itself is of the order `x^{-1/2}`. -/
theorem isBigO_deriv_hankelH1_ofReal_sub (ν : ℂ) :
    (fun x : ℝ ↦ deriv (hankelH1 ν) x - I * hankelH1 ν x)
      =O[atTop] fun x ↦ x ^ (-(3 / 2) : ℝ) :=
  IsBigO.comp_ofReal_of_norm_cexp_mul_rpow (a := ν * π / 2 + π / 4)
    ((isBigO_deriv_hankelH1_sub ν (by positivity : 0 < π / 2)).congr_right
      fun z ↦ by rw [sub_sub])
    I_re ((eventually_ge_atTop 0).mono fun x hx ↦ by
      simp [arg_ofReal_of_nonneg hx, Real.pi_pos.ne, Real.pi_pos.le])

/-- **`H⁽²⁾_ν` is incoming**: `(H⁽²⁾_ν)′(x) + i H⁽²⁾_ν(x) = O(x^{-3/2})` as `x → +∞`, while `H⁽²⁾_ν`
itself is of the order `x^{-1/2}`. -/
theorem isBigO_deriv_hankelH2_ofReal_add (ν : ℂ) :
    (fun x : ℝ ↦ deriv (hankelH2 ν) x + I * hankelH2 ν x)
      =O[atTop] fun x ↦ x ^ (-(3 / 2) : ℝ) :=
  IsBigO.comp_ofReal_of_norm_cexp_mul_rpow (a := ν * π / 2 + π / 4)
    ((isBigO_deriv_hankelH2_add ν (by positivity : 0 < π / 2)).congr_right
      fun z ↦ by rw [sub_sub])
    (by simp) ((eventually_ge_atTop 0).mono fun x hx ↦ by
      simp [arg_ofReal_of_nonneg hx, Real.pi_pos.le])

/-- **Decay of `H⁽¹⁾_ν` on the positive axis**: `H⁽¹⁾_ν(x) = O(x^{-1/2})` as `x → +∞`, for every
complex order `ν`. -/
theorem isBigO_hankelH1_ofReal (ν : ℂ) :
    (fun x : ℝ ↦ hankelH1 ν x) =O[atTop] fun x ↦ x ^ (-(1 / 2) : ℝ) := by
  simpa using isBigO_hankelH1_ofReal_sub_sum ν 0

/-- **Decay of `H⁽²⁾_ν` on the positive axis**: `H⁽²⁾_ν(x) = O(x^{-1/2})` as `x → +∞`, for every
complex order `ν`. -/
theorem isBigO_hankelH2_ofReal (ν : ℂ) :
    (fun x : ℝ ↦ hankelH2 ν x) =O[atTop] fun x ↦ x ^ (-(1 / 2) : ℝ) := by
  simpa using isBigO_hankelH2_ofReal_sub_sum ν 0

/-- **The outgoing combination of consecutive orders**: since the leading term of `H⁽¹⁾_{ν+1}` is
that of `-i H⁽¹⁾_ν`, `H⁽¹⁾_{ν+1}(x) + i H⁽¹⁾_ν(x) = O(x^{-3/2})` as `x → +∞`. -/
theorem isBigO_hankelH1_add_one_ofReal_add (ν : ℂ) :
    (fun x : ℝ ↦ hankelH1 (ν + 1) x + I * hankelH1 ν x) =O[atTop] fun x ↦ x ^ (-(3 / 2) : ℝ) := by
  -- `H⁽¹⁾_{ν+1} = (ν/x) H⁽¹⁾_ν - (H⁽¹⁾_ν)′`
  refine ((((isBigO_hankelH1_ofReal ν).const_div_ofReal_smul ν).congr_right
    fun x ↦ by norm_num).sub
    (isBigO_deriv_hankelH1_ofReal_sub ν)).congr' ?_ .rfl
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [deriv_hankelH1 ν (ofReal_mem_slitPlane.2 hx), smul_eq_mul]
  ring

/-- **The incoming combination of consecutive orders**: since the leading term of `H⁽²⁾_{ν+1}` is
that of `i H⁽²⁾_ν`, `H⁽²⁾_{ν+1}(x) - i H⁽²⁾_ν(x) = O(x^{-3/2})` as `x → +∞`. -/
theorem isBigO_hankelH2_add_one_ofReal_sub (ν : ℂ) :
    (fun x : ℝ ↦ hankelH2 (ν + 1) x - I * hankelH2 ν x) =O[atTop] fun x ↦ x ^ (-(3 / 2) : ℝ) := by
  -- `H⁽²⁾_{ν+1} = (ν/x) H⁽²⁾_ν - (H⁽²⁾_ν)′`
  refine ((((isBigO_hankelH2_ofReal ν).const_div_ofReal_smul ν).congr_right
    fun x ↦ by norm_num).sub
    (isBigO_deriv_hankelH2_ofReal_add ν)).congr' ?_ .rfl
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [deriv_hankelH2 ν (ofReal_mem_slitPlane.2 hx), smul_eq_mul]
  ring

/-- **Decay of `J_ν` on the positive axis**: `J_ν(x) = O(x^{-1/2})` as `x → +∞`, for every complex
order `ν`. This is the upper bound implied by the asymptotic form DLMF 10.7.8. -/
theorem isBigO_besselJ_ofReal (ν : ℂ) :
    (fun x : ℝ ↦ besselJ ν x) =O[atTop] fun x ↦ x ^ (-(1 / 2) : ℝ) := by
  refine (((isBigO_hankelH1_ofReal ν).add (isBigO_hankelH2_ofReal ν)).const_mul_left
    (1 / 2)).congr_left fun x ↦ ?_
  rw [hankelH1_add_hankelH2]
  ring

end Complex

open Complex

namespace TauCeti

/-! ### The kernel bound -/

/-- **The kernel bound** of the Hankel transform: for complex `ν` with `Re ν ≥ −1/2`, the function
`x ↦ x^{1/2} |J_ν(x)|` is bounded on `(0, ∞)` (Sneddon (5-2-8), p. 301, for real `ν`). -/
theorem exists_sqrt_mul_norm_besselJ_le {ν : ℂ} (hν : -1 / 2 ≤ ν.re) :
    ∃ A : ℝ, ∀ x : ℝ, 0 < x → √x * ‖besselJ ν (x : ℂ)‖ ≤ A := by
  -- Beyond `X`, `|J_ν(x)| ≤ C x^{−1/2}`.
  obtain ⟨C, hC⟩ := (isBigO_besselJ_ofReal ν).bound
  obtain ⟨X, hX⟩ := eventually_atTop.1 hC
  -- On `(0, X)`, `J_ν(x) = x^ν E_ν(x²)` with the entire function `E_ν` bounded by `M`.
  obtain ⟨M, hM, hsmall⟩ := exists_norm_besselJ_le_norm_cpow_mul ν X
  refine ⟨max C (X ^ (ν.re + 1 / 2) * M), fun x hx ↦ ?_⟩
  rcases le_or_gt X x with hxX | hxX
  · refine le_max_of_le_left ?_
    have h := hX x hxX
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)] at h
    calc √x * ‖besselJ ν (x : ℂ)‖ ≤ √x * (C * x ^ (-(1 / 2) : ℝ)) :=
          mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg x)
      _ = C := by
          rw [Real.sqrt_eq_rpow, mul_left_comm, ← Real.rpow_add hx]
          norm_num
  · refine le_max_of_le_right ?_
    have h := hsmall x (by simpa only [norm_real, Real.norm_of_nonneg hx.le] using hxX.le)
    rw [norm_cpow_eq_rpow_re_of_pos hx] at h
    refine (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg x)).trans ?_
    rw [← mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hx, add_comm (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.le hxX.le (by linarith)) hM

/-- The kernel bound with a nonnegative constant: any bound for `x^{1/2} |J_ν(x)|` on `(0, ∞)` is
already nonnegative, being at least `1^{1/2} |J_ν(1)|`. -/
theorem exists_nonneg_sqrt_mul_norm_besselJ_le {ν : ℂ} (hν : -1 / 2 ≤ ν.re) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, 0 < x → √x * ‖besselJ ν (x : ℂ)‖ ≤ A := by
  obtain ⟨A, hA⟩ := exists_sqrt_mul_norm_besselJ_le hν
  exact ⟨A, (mul_nonneg (Real.sqrt_nonneg 1) (norm_nonneg _)).trans (hA 1 one_pos), hA⟩

/-- **A bound for every order.** For every complex `ν` there is `A ≥ 0` with
`|J_ν(x)| ≤ A (x^{Re ν} + 1)` for `x ≥ 0`. -/
private theorem exists_norm_besselJ_le_of_nonneg (ν : ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, 0 ≤ x → ‖besselJ ν (x : ℂ)‖ ≤ A * (x ^ ν.re + 1) := by
  obtain ⟨C, hC⟩ := (isBigO_besselJ_ofReal ν).bound
  obtain ⟨X, hX⟩ := eventually_atTop.1 (hC.and (eventually_ge_atTop 1))
  obtain ⟨M, hM, hsmall⟩ := exists_norm_besselJ_le_norm_cpow_mul ν X
  refine ⟨max |C| M, le_max_of_le_left (abs_nonneg C), fun x hx ↦ ?_⟩
  have hxν := Real.rpow_nonneg hx ν.re
  rcases le_or_gt X x with hxX | hxX
  · obtain ⟨h, h1⟩ := hX x hxX
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx _)] at h
    calc ‖besselJ ν (x : ℂ)‖ ≤ |C| * 1 := h.trans (mul_le_mul (le_abs_self C)
          (Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)) (Real.rpow_nonneg hx _)
          (abs_nonneg C))
      _ ≤ max |C| M * (x ^ ν.re + 1) := by
          gcongr
          · exact le_max_left _ _
          · linarith
  · have h := hsmall x (by simpa only [norm_real, Real.norm_of_nonneg hx] using hxX.le)
    have hp : ‖(x : ℂ) ^ ν‖ ≤ x ^ ν.re := by
      simpa only [norm_real, Real.norm_of_nonneg hx, arg_ofReal_of_nonneg hx, zero_mul,
        Real.exp_zero, div_one] using norm_cpow_le (x : ℂ) ν
    refine h.trans ((mul_le_mul_of_nonneg_right hp hM).trans ?_)
    rw [mul_comm]
    exact mul_le_mul (le_max_right _ _) (by linarith) hxν
      (le_max_of_le_left (abs_nonneg C))

/-- For every real argument, `|J_ν(x)| ≤ A (|x|^(Re ν) + 1)` for a constant depending on `ν`. -/
theorem exists_norm_besselJ_le (ν : ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, ‖besselJ ν (x : ℂ)‖ ≤ A * (|x| ^ ν.re + 1) := by
  obtain ⟨A, hA, h⟩ := exists_norm_besselJ_le_of_nonneg ν
  let C := ‖Complex.exp (ν * Real.pi * I)‖
  refine ⟨max A (C * A), le_max_of_le_left hA, fun x ↦ ?_⟩
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact (h x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have he : (x : ℂ) = -↑|x| := by rw [abs_of_neg hx, ofReal_neg, neg_neg]
    rw [he, besselJ_neg_of_arg_nonpos ν (arg_ofReal_of_nonneg (abs_nonneg x)).le, norm_mul]
    refine (mul_le_mul_of_nonneg_left (h |x| (abs_nonneg x)) (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- `K J_μ(K) F(K)` tends to `0` as `K → ∞` if `F(K) = o(K^{-1/2})`. -/
theorem tendsto_mul_besselJ_mul (μ : ℂ) {F : ℝ → ℂ}
    (hF : F =o[atTop] fun K : ℝ ↦ K ^ (-(1 / 2) : ℝ)) :
    Tendsto (fun K : ℝ ↦ (K : ℂ) * (besselJ μ K * F K)) atTop (𝓝 0) := by
  have h1 : (fun K : ℝ ↦ (K : ℂ)) =O[atTop] fun K : ℝ ↦ K := isBigO_ofReal_left.2 (isBigO_refl _ _)
  refine (isLittleO_one_iff ℝ).1 ((h1.mul_isLittleO
    ((isBigO_besselJ_ofReal μ).mul_isLittleO hF)).congr' .rfl ?_)
  filter_upwards [eventually_gt_atTop 0] with K hK
  calc K * (K ^ (-(1 / 2) : ℝ) * K ^ (-(1 / 2) : ℝ))
      = K ^ ((-(1 / 2) + -(1 / 2)) + 1 : ℝ) := by
        rw [Real.rpow_add_one hK.ne', Real.rpow_add hK, mul_comm]
    _ = 1 := by norm_num

end TauCeti
