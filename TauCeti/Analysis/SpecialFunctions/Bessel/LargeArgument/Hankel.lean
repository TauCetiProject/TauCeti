/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Hankel
public import TauCeti.Analysis.SpecialFunctions.Bessel.LargeArgument.K
import Mathlib.Analysis.SpecificLimits.RCLike
import TauCeti.Analysis.SpecialFunctions.Bessel.K.Hankel
import TauCeti.Analysis.SpecialFunctions.Bessel.Rotation
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Hankel's expansions of `H⁽¹⁾_ν` and `H⁽²⁾_ν` for large argument

Put `ω = z - νπ/2 - π/4`. For every complex order `ν`, every `N` and every `δ > 0`, as `z → ∞`,

`H⁽¹⁾_ν(z) = (2/(πz))^{1/2} e^{iω} (∑_{k < N} iᵏ a_k(ν) z^{-k} + O(|z|^{-N}))`
in `-π/2 + δ ≤ arg z < π`, and

`H⁽²⁾_ν(z) = (2/(πz))^{1/2} e^{-iω} (∑_{k < N} (-i)ᵏ a_k(ν) z^{-k} + O(|z|^{-N}))`
in `-π < arg z ≤ π/2 - δ`

(DLMF 10.17.5 and 10.17.6), where `a_k(ν)` are Hankel's coefficients `TauCeti.hankelCoeff`. Both
sectors contain the positive real axis, where the two functions are the outgoing and the incoming
cylindrical wave for the time factor `e^{-it}`.

By the connection formula `K_ν(-iz) = (πi/2) e^{νπi/2} H⁽¹⁾_ν(z)` (DLMF 10.27.8), the first is the
expansion of `K_ν(w)` in the sector `|arg w| ≤ π - δ` at `w = -iz`, which is why its sector is not
symmetric about the positive axis. The second follows by conjugation. DLMF states the expansions in
larger sectors, `-π + δ ≤ arg z ≤ 2π - δ` for `H⁽¹⁾_ν`; the rest of those sectors corresponds to
arguments of `K_ν` beyond its cut.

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

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997, Chapter 7, (4.03)–(4.04),
  p. 238.
* N. M. Temme, *Special Functions*, Wiley, 1996, (9.48)–(9.51), pp. 238–239.
* *NIST Digital Library of Mathematical Functions*, 10.17.5, 10.17.6 and 10.27.8,
  <https://dlmf.nist.gov/10.17>, <https://dlmf.nist.gov/10.27>.
-/

public section

open Asymptotics Bornology Filter Set TauCeti Topology
open scoped ComplexConjugate Real

namespace Complex

/-! ### Rotation to `K_ν` -/

/-- `π/(2(uz)) = ū (π/2)² (2/(πz))` for `|u| = 1`, as square roots: the prefactor of the expansion
of `K_ν` at `uz` is `(π/2) u^{-1/2}` times that of the Hankel functions at `z`. -/
private theorem pi_div_two_mul_mul_cpow_half {u v z : ℂ} (huv : v * u = 1)
    (harg : arg v + arg (2 / (π * z)) ∈ Ioc (-π) π) :
    ((π : ℂ) / (2 * (u * z))) ^ (1 / 2 : ℂ) =
      π / 2 * (v ^ (1 / 2 : ℂ) * (2 / (π * z)) ^ (1 / 2 : ℂ)) := by
  have hu : u ≠ 0 := right_ne_zero_of_mul_eq_one huv
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hsplit : (π : ℂ) / (2 * (u * z)) = (((π / 2) ^ 2 : ℝ) : ℂ) * (v * (2 / (π * z))) := by
    rw [eq_inv_of_mul_eq_one_left huv]
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    push_cast
    field_simp
  have hroot : (((π / 2) ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = π / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← ofReal_cpow (by positivity),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    push_cast
    rfl
  rw [hsplit, ofReal_mul_cpow (by positivity), hroot, mul_cpow harg]

/-- The constant of `H⁽¹⁾_ν(z) = (2/(πi)) e^{-νπi/2} K_ν(-iz)` times that of the prefactor of `K_ν`
is the constant part `e^{-i(νπ/2 + π/4)}` of `e^{iω}`. -/
private theorem two_div_pi_mul_I_mul_cpow_half (ν : ℂ) :
    2 / (π * I) * cexp (-(ν * π * I / 2)) * (π / 2 * I ^ (1 / 2 : ℂ)) =
      cexp (-(ν * π * I / 2)) * cexp (-(π * I / 4)) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h4 : I ^ (1 / 2 : ℂ) = I * cexp (-(π * I / 4)) := by
    have h := exp_add (π / 2 * I) (-(π * I / 4))
    rw [exp_pi_div_two_mul_I] at h
    rw [I_cpow, ← h]
    congr 1
    ring
  rw [h4]
  field_simp

/-- For `z` off the cut, `arg (2/(πz)) = -arg z`. -/
private theorem arg_two_div_pi_mul {z : ℂ} (hz : arg z ≠ π) : arg (2 / (π * z)) = -arg z := by
  have h : (2 : ℂ) / (π * z) = ((2 / π : ℝ) : ℂ) * z⁻¹ := by
    push_cast
    rw [div_mul_eq_div_div, div_eq_mul_inv]
  rw [h, arg_ofReal_mul (by positivity), arg_inv, ite_eq_right hz]

/-- Rotation by a unit `u` carries the filter at infinity along a set `S` to that of the sector
`|arg w| ≤ π - δ`, when it carries `S` into the sector. -/
private theorem tendsto_mul_sector {u : ℂ} (hu : u ≠ 0) {S : Set ℂ} {δ : ℝ}
    (hS : ∀ z ∈ S, z ≠ 0 → |arg (u * z)| ≤ π - δ) :
    Tendsto (fun z ↦ u * z) (cobounded ℂ ⊓ 𝓟 S) (cobounded ℂ ⊓ 𝓟 {w | |arg w| ≤ π - δ}) := by
  refine tendsto_inf.2 ⟨(tendsto_mul_left_cobounded hu).mono_left inf_le_left,
    tendsto_principal.2 ?_⟩
  filter_upwards [mem_inf_of_left (eventually_ne_cobounded (0 : ℂ)),
    mem_inf_of_right (mem_principal_self S)] with z hz0 hz
  exact hS z hz hz0

/-! ### The expansions -/

/-- **Hankel's expansion of `H⁽¹⁾_ν`** (DLMF 10.17.5): for every complex order `ν`, every `δ > 0`
and every `N`, as `z → ∞` in `-π/2 + δ ≤ arg z < π`, with `ω = z - νπ/2 - π/4`,
`H⁽¹⁾_ν(z) - (2/(πz))^{1/2} e^{iω} ∑_{k < N} iᵏ a_k(ν) z^{-k} = O(|e^{iω}| |z|^{-N - 1/2})`. -/
theorem isBigO_hankelH1_sub_sum (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (fun z ↦ hankelH1 ν z - (2 / (π * z)) ^ (1 / 2 : ℂ) * cexp (I * (z - ν * π / 2 - π / 4)) *
        ∑ k ∈ Finset.range N, I ^ k * hankelCoeff ν k / z ^ k)
      =O[cobounded ℂ ⊓ 𝓟 {z | -(π / 2) + δ ≤ arg z ∧ arg z ≠ π}]
      fun z ↦ ‖cexp (I * (z - ν * π / 2 - π / 4))‖ * ‖z‖ ^ (-(N : ℝ) - 1 / 2) := by
  have hε : 0 < min δ (π / 2) := lt_min hδ (by positivity)
  have hK := (isBigO_besselK_sub_sum ν hε N).comp_tendsto (tendsto_mul_sector
    (neg_ne_zero.2 I_ne_zero) (S := {z | -(π / 2) + δ ≤ arg z ∧ arg z ≠ π}) fun z hz hz0 ↦ by
      rw [arg_neg_I_mul hz0 (by linarith [hz.1])]
      exact abs_le.2 ⟨by linarith [hz.1, min_le_left δ (π / 2)],
        by linarith [arg_le_pi z, min_le_right δ (π / 2)]⟩)
  have hexp (z : ℂ) : cexp (I * (z - ν * π / 2 - π / 4)) =
      cexp (-(ν * π * I / 2)) * cexp (-(π * I / 4)) * cexp (-(-I * z)) := by
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  refine ((hK.const_mul_left (2 / (π * I) * cexp (-(ν * π * I / 2)))).trans (IsBigO.of_bound
    ‖(cexp (-(ν * π * I / 2)) * cexp (-(π * I / 4)))⁻¹‖ (Eventually.of_forall fun z ↦ ?_))).congr'
      ?_ .rfl
  · rw [hexp, Function.comp_apply, norm_mul, norm_mul _ (‖z‖ ^ _), norm_norm, norm_norm,
      norm_mul _ (cexp (-(-I * z))), ← mul_assoc, ← mul_assoc, ← norm_mul,
      inv_mul_cancel₀ (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)), norm_one, one_mul, norm_mul,
      norm_neg, norm_I, one_mul]
  · filter_upwards [mem_inf_of_left (eventually_ne_cobounded (0 : ℂ)),
      mem_inf_of_right (mem_principal_self _)] with z hz0 ⟨hz, hzπ⟩
    have hroot := pi_div_two_mul_mul_cpow_half (u := -I) (v := I) (z := z) (by simp) (by
      rw [arg_I, arg_two_div_pi_mul hzπ]
      exact ⟨by linarith [(arg_le_pi z).lt_of_ne hzπ], by linarith⟩)
    have hsum : ∑ k ∈ Finset.range N, hankelCoeff ν k / (-I * z) ^ k =
        ∑ k ∈ Finset.range N, I ^ k * hankelCoeff ν k / z ^ k :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_pow, div_mul_eq_div_div, div_eq_mul_inv _ ((-I) ^ k), ← inv_pow, inv_neg, inv_I,
          neg_neg, mul_comm (I ^ k)]
    simp only [Function.comp_apply]
    rw [hankelH1_eq_besselK ν hz0 (by linarith), hroot, hsum, hexp,
      ← two_div_pi_mul_I_mul_cpow_half]
    ring

/-- **Hankel's expansion of `H⁽²⁾_ν`** (DLMF 10.17.6): for every complex order `ν`, every `δ > 0`
and every `N`, as `z → ∞` in `-π < arg z ≤ π/2 - δ`, with `ω = z - νπ/2 - π/4`,
`H⁽²⁾_ν(z) - (2/(πz))^{1/2} e^{-iω} ∑_{k < N} (-i)ᵏ a_k(ν) z^{-k} = O(|e^{-iω}| |z|^{-N - 1/2})`. -/
theorem isBigO_hankelH2_sub_sum (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (fun z ↦ hankelH2 ν z - (2 / (π * z)) ^ (1 / 2 : ℂ) * cexp (-I * (z - ν * π / 2 - π / 4)) *
        ∑ k ∈ Finset.range N, (-I) ^ k * hankelCoeff ν k / z ^ k)
      =O[cobounded ℂ ⊓ 𝓟 {z | arg z ≤ π / 2 - δ}]
      fun z ↦ ‖cexp (-I * (z - ν * π / 2 - π / 4))‖ * ‖z‖ ^ (-(N : ℝ) - 1 / 2) := by
  have hπ {z : ℂ} (hz : arg z ≤ π / 2 - δ) : arg z ≠ π := by linarith [Real.pi_pos]
  have hconj : Tendsto conj (cobounded ℂ ⊓ 𝓟 {z | arg z ≤ π / 2 - δ})
      (cobounded ℂ ⊓ 𝓟 {z | -(π / 2) + δ ≤ arg z ∧ arg z ≠ π}) := by
    refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
    · rw [← tendsto_norm_atTop_iff_cobounded]
      simpa only [norm_conj] using tendsto_norm_cobounded_atTop.mono_left inf_le_left
    · filter_upwards [mem_inf_of_right (mem_principal_self _)] with z (hz : arg z ≤ π / 2 - δ)
      have h : arg (conj z) = -arg z := by rw [arg_conj, ite_eq_right (hπ hz)]
      exact ⟨by rw [h]; linarith, by rw [h]; linarith [neg_pi_lt_arg z]⟩
  have hexp (z : ℂ) : cexp (I * (conj z - conj ν * π / 2 - π / 4)) =
      conj (cexp (-I * (z - ν * π / 2 - π / 4))) := by
    rw [← exp_conj]
    simp [map_ofNat]
  -- the expansion of `H⁽¹⁾` at the conjugate order and argument is the conjugate of the claim
  refine isBigO_norm_left.1 ((((isBigO_hankelH1_sub_sum (conj ν) hδ N).comp_tendsto
    hconj).norm_left).congr' ?_ (Eventually.of_forall fun z ↦ ?_))
  · filter_upwards [mem_inf_of_right (mem_principal_self _)] with z (hz : arg z ≤ π / 2 - δ)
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
    (hl : l ≤ cobounded ℂ) (hf₀ : f =O[l] fun z ↦ ‖e z‖ * ‖z‖ ^ (-(1 / 2) : ℝ))
    (hf : (fun z ↦ f z - P z * e z) =O[l] fun z ↦ ‖e z‖ * ‖z‖ ^ (-(3 / 2) : ℝ))
    (hg : (fun z ↦ g z - P z * (b * e z)) =O[l] fun z ↦ ‖e z‖ * ‖z‖ ^ (-(3 / 2) : ℝ)) :
    (fun z ↦ ν / z * f z - g z + b * f z) =O[l] fun z ↦ ‖e z‖ * ‖z‖ ^ (-(3 / 2) : ℝ) := by
  have hν : (fun z : ℂ ↦ ν / z) =O[l] fun z ↦ ‖z‖⁻¹ :=
    IsBigO.of_bound ‖ν‖ (Eventually.of_forall fun z ↦ by simp [div_eq_mul_inv])
  have h₀ : (fun z ↦ ν / z * f z) =O[l] fun z ↦ ‖e z‖ * ‖z‖ ^ (-(3 / 2) : ℝ) := by
    refine (hν.mul hf₀).congr' .rfl ?_
    filter_upwards [hl (eventually_ne_cobounded (0 : ℂ))] with z hz
    rw [show (-(3 / 2) : ℝ) = -1 + -(1 / 2) by norm_num, Real.rpow_add (norm_pos_iff.2 hz),
      Real.rpow_neg_one]
    ring
  exact ((h₀.sub hg).add (hf.const_mul_left b)).congr_left fun z ↦ by ring

/-- **The derivative of `H⁽¹⁾_ν` to leading order**: for every `δ > 0`, as `z → ∞` in
`-π/2 + δ ≤ arg z < π`, with `ω = z - νπ/2 - π/4`,
`(H⁽¹⁾_ν)′(z) - i H⁽¹⁾_ν(z) = O(|e^{iω}| |z|^{-3/2})`. -/
theorem isBigO_deriv_hankelH1_sub (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    (fun z ↦ deriv (hankelH1 ν) z - I * hankelH1 ν z)
      =O[cobounded ℂ ⊓ 𝓟 {z | -(π / 2) + δ ≤ arg z ∧ arg z ≠ π}]
      fun z ↦ ‖cexp (I * (z - ν * π / 2 - π / 4))‖ * ‖z‖ ^ (-(3 / 2) : ℝ) := by
  have hexp (z : ℂ) : cexp (I * (z - (ν + 1) * π / 2 - π / 4)) =
      -I * cexp (I * (z - ν * π / 2 - π / 4)) := by
    rw [← exp_neg_pi_div_two_mul_I, ← exp_add]
    congr 1
    ring
  refine (isBigO_div_mul_sub_add (f := hankelH1 ν) (g := hankelH1 (ν + 1))
    (P := fun z ↦ (2 / (π * z)) ^ (1 / 2 : ℂ)) (e := fun z ↦ cexp (I * (z - ν * π / 2 - π / 4)))
    ν (-I) inf_le_left
    ((isBigO_hankelH1_sub_sum ν hδ 0).congr (fun z ↦ by simp) (fun z ↦ by norm_num))
    ((isBigO_hankelH1_sub_sum ν hδ 1).congr (fun z ↦ by simp) (fun z ↦ by norm_num))
    ((isBigO_hankelH1_sub_sum (ν + 1) hδ 1).congr (fun z ↦ by simp [hexp])
      (fun z ↦ by norm_num [hexp]))).congr' ?_ .rfl
  filter_upwards [mem_inf_of_left (eventually_ne_cobounded (0 : ℂ)),
    mem_inf_of_right (mem_principal_self _)] with z hz0 ⟨_, hzπ⟩
  rw [deriv_hankelH1 ν (mem_slitPlane_iff_arg.2 ⟨hzπ, hz0⟩)]
  ring

/-- **The derivative of `H⁽²⁾_ν` to leading order**: for every `δ > 0`, as `z → ∞` in
`-π < arg z ≤ π/2 - δ`, with `ω = z - νπ/2 - π/4`,
`(H⁽²⁾_ν)′(z) + i H⁽²⁾_ν(z) = O(|e^{-iω}| |z|^{-3/2})`. -/
theorem isBigO_deriv_hankelH2_add (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    (fun z ↦ deriv (hankelH2 ν) z + I * hankelH2 ν z)
      =O[cobounded ℂ ⊓ 𝓟 {z | arg z ≤ π / 2 - δ}]
      fun z ↦ ‖cexp (-I * (z - ν * π / 2 - π / 4))‖ * ‖z‖ ^ (-(3 / 2) : ℝ) := by
  have hexp (z : ℂ) : cexp (-I * (z - (ν + 1) * π / 2 - π / 4)) =
      I * cexp (-I * (z - ν * π / 2 - π / 4)) := by
    nth_rw 2 [← exp_pi_div_two_mul_I]
    rw [← exp_add]
    congr 1
    ring
  refine (isBigO_div_mul_sub_add (f := hankelH2 ν) (g := hankelH2 (ν + 1))
    (P := fun z ↦ (2 / (π * z)) ^ (1 / 2 : ℂ)) (e := fun z ↦ cexp (-I * (z - ν * π / 2 - π / 4)))
    ν (I) inf_le_left
    ((isBigO_hankelH2_sub_sum ν hδ 0).congr (fun z ↦ by simp) (fun z ↦ by norm_num))
    ((isBigO_hankelH2_sub_sum ν hδ 1).congr (fun z ↦ by simp) (fun z ↦ by norm_num))
    ((isBigO_hankelH2_sub_sum (ν + 1) hδ 1).congr (fun z ↦ by rw [hexp]; simp)
      (fun z ↦ by rw [hexp, norm_mul, norm_I, one_mul]; norm_num))).congr' ?_ .rfl
  filter_upwards [mem_inf_of_left (eventually_ne_cobounded (0 : ℂ)),
    mem_inf_of_right (mem_principal_self _)] with z hz0 (hz : arg z ≤ π / 2 - δ)
  rw [deriv_hankelH2 ν (mem_slitPlane_iff_arg.2 ⟨by linarith [Real.pi_pos], hz0⟩)]

/-! ### The positive real axis -/

/-- Restriction to the positive axis: there `|e^{±iω}|` is constant, so the bounds of this file
become powers of `x`. The set `S` is one of the two sectors, and contains the positive axis. -/
private theorem isBigO_ofReal_of_isBigO {f : ℂ → ℂ} {s a : ℂ} {p : ℝ} {S : Set ℂ} (hs : s.re = 0)
    (hS : ∀ x : ℝ, 0 < x → (x : ℂ) ∈ S)
    (h : f =O[cobounded ℂ ⊓ 𝓟 S] fun z ↦ ‖cexp (s * (z - a - π / 4))‖ * ‖z‖ ^ p) :
    (fun x : ℝ ↦ f x) =O[atTop] fun x ↦ x ^ p := by
  have hlim : Tendsto (fun x : ℝ ↦ (x : ℂ)) atTop (cobounded ℂ ⊓ 𝓟 S) :=
    tendsto_inf.2 ⟨RCLike.tendsto_ofReal_atTop_cobounded ℂ,
      tendsto_principal.2 ((eventually_gt_atTop 0).mono hS)⟩
  refine (h.comp_tendsto hlim).trans (IsBigO.of_bound (Real.exp (s.im * a.im)) ?_)
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hre : (s * (x - a - π / 4)).re = s.im * a.im := by
    simp [mul_re, hs]
  rw [Function.comp_apply, norm_mul, norm_norm, norm_exp, hre, norm_real,
    Real.norm_of_nonneg hx.le]

/-- Hankel's expansion of `H⁽¹⁾_ν` on the positive axis (DLMF 10.17.5): as `x → +∞`,
`H⁽¹⁾_ν(x) - (2/(πx))^{1/2} e^{iω} ∑_{k < N} iᵏ a_k(ν) x^{-k} = O(x^{-N - 1/2})` with
`ω = x - νπ/2 - π/4`. -/
theorem isBigO_hankelH1_ofReal_sub_sum (ν : ℂ) (N : ℕ) :
    (fun x : ℝ ↦ hankelH1 ν x -
        (2 / (π * x)) ^ (1 / 2 : ℂ) * cexp (I * (x - ν * π / 2 - π / 4)) *
          ∑ k ∈ Finset.range N, I ^ k * hankelCoeff ν k / x ^ k)
      =O[atTop] fun x ↦ x ^ (-(N : ℝ) - 1 / 2) :=
  isBigO_ofReal_of_isBigO I_re (fun x hx ↦ by simp [arg_ofReal_of_nonneg hx.le, Real.pi_pos.ne])
    (isBigO_hankelH1_sub_sum ν (by positivity : 0 < π / 2) N)

/-- Hankel's expansion of `H⁽²⁾_ν` on the positive axis (DLMF 10.17.6): as `x → +∞`,
`H⁽²⁾_ν(x) - (2/(πx))^{1/2} e^{-iω} ∑_{k < N} (-i)ᵏ a_k(ν) x^{-k} = O(x^{-N - 1/2})` with
`ω = x - νπ/2 - π/4`. -/
theorem isBigO_hankelH2_ofReal_sub_sum (ν : ℂ) (N : ℕ) :
    (fun x : ℝ ↦ hankelH2 ν x -
        (2 / (π * x)) ^ (1 / 2 : ℂ) * cexp (-I * (x - ν * π / 2 - π / 4)) *
          ∑ k ∈ Finset.range N, (-I) ^ k * hankelCoeff ν k / x ^ k)
      =O[atTop] fun x ↦ x ^ (-(N : ℝ) - 1 / 2) :=
  isBigO_ofReal_of_isBigO (by simp) (fun x hx ↦ by simp [arg_ofReal_of_nonneg hx.le])
    (isBigO_hankelH2_sub_sum ν (by positivity : 0 < π / 2) N)

/-- **`H⁽¹⁾_ν` is outgoing**: `(H⁽¹⁾_ν)′(x) - i H⁽¹⁾_ν(x) = O(x^{-3/2})` as `x → +∞`, while `H⁽¹⁾_ν`
itself is of the order `x^{-1/2}`. -/
theorem isBigO_deriv_hankelH1_ofReal_sub (ν : ℂ) :
    (fun x : ℝ ↦ deriv (hankelH1 ν) x - I * hankelH1 ν x)
      =O[atTop] fun x ↦ x ^ (-(3 / 2) : ℝ) :=
  isBigO_ofReal_of_isBigO I_re (fun x hx ↦ by simp [arg_ofReal_of_nonneg hx.le, Real.pi_pos.ne])
    (isBigO_deriv_hankelH1_sub ν (by positivity : 0 < π / 2))

/-- **`H⁽²⁾_ν` is incoming**: `(H⁽²⁾_ν)′(x) + i H⁽²⁾_ν(x) = O(x^{-3/2})` as `x → +∞`, while `H⁽²⁾_ν`
itself is of the order `x^{-1/2}`. -/
theorem isBigO_deriv_hankelH2_ofReal_add (ν : ℂ) :
    (fun x : ℝ ↦ deriv (hankelH2 ν) x + I * hankelH2 ν x)
      =O[atTop] fun x ↦ x ^ (-(3 / 2) : ℝ) :=
  isBigO_ofReal_of_isBigO (by simp) (fun x hx ↦ by simp [arg_ofReal_of_nonneg hx.le])
    (isBigO_deriv_hankelH2_add ν (by positivity : 0 < π / 2))

end Complex
