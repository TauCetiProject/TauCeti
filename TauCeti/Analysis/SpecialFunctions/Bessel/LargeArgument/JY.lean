/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.LargeArgument.Hankel
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.SpecialFunctions.Exp.ImaginaryGrowth
import TauCeti.Analysis.SpecialFunctions.Pow.TwoDivPi

/-!
# Hankel's expansions of `J_ν` and `Y_ν` for large argument

Put `ω = z - νπ/2 - π/4` and let `a_k(ν)` be Hankel's coefficients `TauCeti.hankelCoeff ν k`.
For every complex order `ν`, every `δ > 0` and all `r` and `s`, as `z → ∞` in `|arg z| ≤ π - δ`,

```text
J_ν(z) = (2/(πz))^{1/2} (cos ω ∑_{k < r} (-1)ᵏ a_{2k}(ν) z^{-2k}
            - sin ω ∑_{k < s} (-1)ᵏ a_{2k+1}(ν) z^{-2k-1}) + O(e^{|Im z|} |z|^{-N-1/2}),
Y_ν(z) = (2/(πz))^{1/2} (sin ω ∑_{k < r} (-1)ᵏ a_{2k}(ν) z^{-2k}
            + cos ω ∑_{k < s} (-1)ᵏ a_{2k+1}(ν) z^{-2k-1}) + O(e^{|Im z|} |z|^{-N-1/2})
```

(DLMF 10.17.3 and 10.17.4), where `N = min(2r, 2s + 1)` is the index of the first coefficient that
one of the two sums omits. The expansions follow
from those of the Hankel functions, `Complex.isBigO_hankelH1_sub_sum` and
`Complex.isBigO_hankelH2_sub_sum`, by the connection formulas `J_ν = (H⁽¹⁾_ν + H⁽²⁾_ν)/2` and
`Y_ν = (H⁽¹⁾_ν - H⁽²⁾_ν)/(2i)` (DLMF 10.4.4). The sector is the intersection of the sectors of
the two Hankel expansions. The envelope `e^{|Im z|}` dominates both `|e^{iω}|` and `|e^{-iω}|` up
to the constant factor `e^{π |Im ν|/2}`.

On the positive axis the two sums are taken with `r = (N+1)/2` and `s = N/2`, which hold the first
`N` coefficients, the bound is `O(x^{-N-1/2})`, and `N = 1` gives the leading forms
`J_ν(x) = (2/(πx))^{1/2} cos ω + O(x^{-3/2})` and `Y_ν(x) = (2/(πx))^{1/2} sin ω + O(x^{-3/2})`
as `x → +∞` (DLMF 10.7.8).

## Main results

* `Complex.isBigO_besselJ_sub_sum`, `Complex.isBigO_besselY_sub_sum`: the expansions in
  `|arg z| ≤ π - δ` (DLMF 10.17.3, 10.17.4).
* `Complex.isBigO_besselJ_ofReal_sub_sum`, `Complex.isBigO_besselY_ofReal_sub_sum`: the same on
  the positive axis, with the bounds as powers of `x`.
* `Complex.isBigO_besselJ_ofReal_sub_cos`, `Complex.isBigO_besselY_ofReal_sub_sin`: the leading
  forms (DLMF 10.7.8).

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997, Chapter 7, (4.07),
  pp. 238–239.
* N. M. Temme, *Special Functions*, Wiley, 1996, (9.52)–(9.55), pp. 239–240.
* *NIST Digital Library of Mathematical Functions*, 10.4.4, 10.7.8, 10.17.3 and 10.17.4,
  <https://dlmf.nist.gov/10.17>.
-/

public section

open Asymptotics Bornology Filter Finset TauCeti Topology
open scoped Real

namespace Complex

/-! ### The algebra of the two Hankel sums -/

/-- The truncated Hankel sum with the weights `uᵏ`, `u² = -1`, splits into the even and the odd
coefficients, `∑_{k < N} uᵏ a_k z^{-k} = ∑_{k < (N+1)/2} (-1)ᵏ a_{2k} z^{-2k}
+ u ∑_{k < N/2} (-1)ᵏ a_{2k+1} z^{-2k-1}`. -/
private theorem sum_pow_mul_hankelCoeff {u : ℂ} (hu : u ^ 2 = -1) (ν z : ℂ) (N : ℕ) :
    ∑ k ∈ range N, u ^ k * hankelCoeff ν k / z ^ k =
      ∑ k ∈ range ((N + 1) / 2), (-1) ^ k * hankelCoeff ν (2 * k) / z ^ (2 * k) +
        u * ∑ k ∈ range (N / 2), (-1) ^ k * hankelCoeff ν (2 * k + 1) / z ^ (2 * k + 1) := by
  have hpow (k : ℕ) : u ^ (2 * k) = (-1) ^ k := by rw [pow_mul, hu]
  obtain ⟨M, rfl | rfl⟩ := Nat.even_or_odd' N
  · rw [sum_range_two_mul, show (2 * M + 1) / 2 = M by omega, show 2 * M / 2 = M by omega,
      mul_sum]
    simp only [hpow, pow_succ]
    congr 1
    exact sum_congr rfl fun k _ ↦ by ring
  · rw [sum_range_two_mul_add_one, show (2 * M + 1 + 1) / 2 = M + 1 by omega,
      show (2 * M + 1) / 2 = M by omega, mul_sum]
    simp only [hpow, pow_succ]
    congr 1
    exact sum_congr rfl fun k _ ↦ by ring

/-- The combination of the two Hankel expansions that gives the expansion of `J_ν`. -/
private theorem besselJ_sub_eq (ν z : ℂ) (N : ℕ) :
    besselJ ν z - (2 / (π * z)) ^ (1 / 2 : ℂ) *
        (cos (z - ν * π / 2 - π / 4) *
            ∑ k ∈ range ((N + 1) / 2), (-1) ^ k * hankelCoeff ν (2 * k) / z ^ (2 * k) -
          sin (z - ν * π / 2 - π / 4) *
            ∑ k ∈ range (N / 2), (-1) ^ k * hankelCoeff ν (2 * k + 1) / z ^ (2 * k + 1)) =
      2⁻¹ * ((hankelH1 ν z - (2 / (π * z)) ^ (1 / 2 : ℂ) * cexp (I * (z - ν * π / 2 - π / 4)) *
          ∑ k ∈ range N, I ^ k * hankelCoeff ν k / z ^ k) +
        (hankelH2 ν z - (2 / (π * z)) ^ (1 / 2 : ℂ) * cexp (-I * (z - ν * π / 2 - π / 4)) *
          ∑ k ∈ range N, (-I) ^ k * hankelCoeff ν k / z ^ k)) := by
  have hJ := hankelH1_add_hankelH2 ν z
  rw [sum_pow_mul_hankelCoeff I_sq, sum_pow_mul_hankelCoeff (by rw [neg_sq, I_sq]),
    mul_comm I, show -I * (z - ν * π / 2 - π / 4) = -(z - ν * π / 2 - π / 4) * I by ring,
    exp_mul_I, exp_mul_I, cos_neg, sin_neg]
  linear_combination (-(1 : ℂ) / 2) * hJ + (2 / (π * z)) ^ (1 / 2 : ℂ) *
    sin (z - ν * π / 2 - π / 4) *
      (∑ k ∈ range (N / 2), (-1) ^ k * hankelCoeff ν (2 * k + 1) / z ^ (2 * k + 1)) * I_sq

/-- The combination of the two Hankel expansions that gives the expansion of `Y_ν`. -/
private theorem besselY_sub_eq (ν z : ℂ) (N : ℕ) :
    besselY ν z - (2 / (π * z)) ^ (1 / 2 : ℂ) *
        (sin (z - ν * π / 2 - π / 4) *
            ∑ k ∈ range ((N + 1) / 2), (-1) ^ k * hankelCoeff ν (2 * k) / z ^ (2 * k) +
          cos (z - ν * π / 2 - π / 4) *
            ∑ k ∈ range (N / 2), (-1) ^ k * hankelCoeff ν (2 * k + 1) / z ^ (2 * k + 1)) =
      (2 * I)⁻¹ * ((hankelH1 ν z - (2 / (π * z)) ^ (1 / 2 : ℂ) *
          cexp (I * (z - ν * π / 2 - π / 4)) * ∑ k ∈ range N, I ^ k * hankelCoeff ν k / z ^ k) -
        (hankelH2 ν z - (2 / (π * z)) ^ (1 / 2 : ℂ) * cexp (-I * (z - ν * π / 2 - π / 4)) *
          ∑ k ∈ range N, (-I) ^ k * hankelCoeff ν k / z ^ k)) := by
  have hY := hankelH1_sub_hankelH2 ν z
  rw [sum_pow_mul_hankelCoeff I_sq, sum_pow_mul_hankelCoeff (by rw [neg_sq, I_sq]),
    mul_comm I, show -I * (z - ν * π / 2 - π / 4) = -(z - ν * π / 2 - π / 4) * I by ring,
    exp_mul_I, exp_mul_I, cos_neg, sin_neg]
  field_simp
  linear_combination (-(1 : ℂ)) * hY

/-! ### The further terms -/

/-- Passing from the balanced truncation at `N = min(2r, 2s + 1)` to arbitrary orders `r` and `s`
of the two sums: the further terms are of the order of the remainder when their multipliers `f`
and `g` are `O(e^{|Im z|})`. -/
private theorem isBigO_sub_prefactor_mul_add (ν : ℂ) {l : Filter ℂ} (hl : l ≤ cobounded ℂ)
    {F f g : ℂ → ℂ} (hf : f =O[l] fun z ↦ Real.exp |z.im|)
    (hg : g =O[l] fun z ↦ Real.exp |z.im|) (r s : ℕ)
    (h : (fun z ↦ F z - (2 / (π * z)) ^ (1 / 2 : ℂ) *
        (f z * ∑ k ∈ range ((min (2 * r) (2 * s + 1) + 1) / 2),
            (-1) ^ k * hankelCoeff ν (2 * k) / z ^ (2 * k) +
          g z * ∑ k ∈ range (min (2 * r) (2 * s + 1) / 2),
            (-1) ^ k * hankelCoeff ν (2 * k + 1) / z ^ (2 * k + 1)))
      =O[l] fun z ↦ Real.exp |z.im| * ‖z‖ ^ (-((min (2 * r) (2 * s + 1) : ℕ) : ℝ) - 1 / 2)) :
    (fun z ↦ F z - (2 / (π * z)) ^ (1 / 2 : ℂ) *
        (f z * ∑ k ∈ range r, (-1) ^ k * hankelCoeff ν (2 * k) / z ^ (2 * k) +
          g z * ∑ k ∈ range s, (-1) ^ k * hankelCoeff ν (2 * k + 1) / z ^ (2 * k + 1)))
      =O[l] fun z ↦ Real.exp |z.im| * ‖z‖ ^ (-((min (2 * r) (2 * s + 1) : ℕ) : ℝ) - 1 / 2) := by
  set N := min (2 * r) (2 * s + 1) with _hN
  have hr : (N + 1) / 2 ≤ r := by omega
  have hs : N / 2 ≤ s := by omega
  have hP : (fun z : ℂ ↦ (2 / (π * z)) ^ (1 / 2 : ℂ)) =O[l] fun z ↦ ‖z‖ ^ (-(1 / 2) : ℝ) :=
    IsBigO.of_bound ((2 / π) ^ (1 / 2 : ℝ)) (Eventually.of_forall fun z ↦ by
      rw [norm_two_div_pi_mul_cpow_one_half, Real.norm_of_nonneg (by positivity)])
  have hS := (isBigO_sum_div_pow_cobounded (c := fun k ↦ (-1) ^ k * hankelCoeff ν (2 * k))
    (e := fun k ↦ 2 * k) (t := Ico ((N + 1) / 2) r) (N := N)
    fun k hk ↦ by have := (mem_Ico.1 hk).1; omega).mono hl
  have hT := (isBigO_sum_div_pow_cobounded (c := fun k ↦ (-1) ^ k * hankelCoeff ν (2 * k + 1))
    (e := fun k ↦ 2 * k + 1) (t := Ico (N / 2) s) (N := N)
    fun k hk ↦ by have := (mem_Ico.1 hk).1; omega).mono hl
  refine (h.sub ((hP.mul ((hf.mul hS).add (hg.mul hT))).congr' .rfl ?_)).congr_left fun z ↦ ?_
  · filter_upwards [hl (eventually_ne_cobounded (0 : ℂ))] with z hz
    rw [show -(N : ℝ) - 1 / 2 = -(1 / 2) + -(N : ℝ) by ring,
      Real.rpow_add (norm_pos_iff.2 hz)]
    ring
  · rw [← sum_range_add_sum_Ico _ hr, ← sum_range_add_sum_Ico _ hs]
    ring

/-! ### The expansions in the sector -/

/-- The two Hankel expansions, both bounded by the envelope `e^{|Im z|} |z|^{-N-1/2}` in
`|arg z| ≤ π - δ`. -/
private theorem isBigO_hankelH1_hankelH2_sub_sum (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ((fun z ↦ hankelH1 ν z - (2 / (π * z)) ^ (1 / 2 : ℂ) * cexp (I * (z - ν * π / 2 - π / 4)) *
        ∑ k ∈ range N, I ^ k * hankelCoeff ν k / z ^ k)
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ}]
      fun z ↦ Real.exp |z.im| * ‖z‖ ^ (-(N : ℝ) - 1 / 2)) ∧
    ((fun z ↦ hankelH2 ν z - (2 / (π * z)) ^ (1 / 2 : ℂ) * cexp (-I * (z - ν * π / 2 - π / 4)) *
        ∑ k ∈ range N, (-I) ^ k * hankelCoeff ν k / z ^ k)
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ}]
      fun z ↦ Real.exp |z.im| * ‖z‖ ^ (-(N : ℝ) - 1 / 2)) := by
  have hsub (s : ℂ) (z : ℂ) : s * (z - ν * π / 2 - π / 4) = s * (z - (ν * π / 2 + π / 4)) := by
    rw [sub_sub]
  refine ⟨((isBigO_hankelH1_sub_sum ν hδ N).mono (inf_le_inf_left _ (principal_mono.2 ?_))).trans
    ?_, ((isBigO_hankelH2_sub_sum ν hδ N).mono (inf_le_inf_left _ (principal_mono.2 ?_))).trans ?_⟩
  · intro z (hz : |arg z| ≤ π - δ)
    have := abs_le.1 hz
    exact ⟨by linarith, by linarith [Real.pi_pos]⟩
  · simpa only [hsub, I_im, abs_one, one_mul] using
      (isBigO_cexp_mul_sub (s := I) I_re _).norm_left.mul (isBigO_refl _ _)
  · intro z (hz : |arg z| ≤ π - δ)
    exact (abs_le.1 hz).2
  · simpa only [hsub, neg_im, I_im, abs_neg, abs_one, one_mul] using
      (isBigO_cexp_mul_sub (s := -I) (by simp) _).norm_left.mul (isBigO_refl _ _)

/-- **Hankel's expansion of `J_ν`** (DLMF 10.17.3): for every complex order `ν`, every `δ > 0`
and all truncation orders `r` and `s` of the two sums, as `z → ∞` in `|arg z| ≤ π - δ`, with
`ω = z - νπ/2 - π/4`,
`J_ν(z) - (2/(πz))^{1/2} (cos ω ∑_{k < r} (-1)ᵏ a_{2k}(ν) z^{-2k}
- sin ω ∑_{k < s} (-1)ᵏ a_{2k+1}(ν) z^{-2k-1}) = O(e^{|Im z|} |z|^{-min(2r, 2s+1)-1/2})`. -/
theorem isBigO_besselJ_sub_sum (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (r s : ℕ) :
    (fun z ↦ besselJ ν z - (2 / (π * z)) ^ (1 / 2 : ℂ) *
        (cos (z - ν * π / 2 - π / 4) *
            ∑ k ∈ range r, (-1) ^ k * hankelCoeff ν (2 * k) / z ^ (2 * k) -
          sin (z - ν * π / 2 - π / 4) *
            ∑ k ∈ range s, (-1) ^ k * hankelCoeff ν (2 * k + 1) / z ^ (2 * k + 1)))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ}]
      fun z ↦ Real.exp |z.im| * ‖z‖ ^ (-((min (2 * r) (2 * s + 1) : ℕ) : ℝ) - 1 / 2) := by
  obtain ⟨h₁, h₂⟩ := isBigO_hankelH1_hankelH2_sub_sum ν hδ (min (2 * r) (2 * s + 1))
  have h : (fun z ↦ besselJ ν z - (2 / (π * z)) ^ (1 / 2 : ℂ) *
      (cos (z - ν * π / 2 - π / 4) *
          ∑ k ∈ range ((min (2 * r) (2 * s + 1) + 1) / 2),
            (-1) ^ k * hankelCoeff ν (2 * k) / z ^ (2 * k) -
        sin (z - ν * π / 2 - π / 4) *
          ∑ k ∈ range (min (2 * r) (2 * s + 1) / 2),
            (-1) ^ k * hankelCoeff ν (2 * k + 1) / z ^ (2 * k + 1)))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ}]
      fun z ↦ Real.exp |z.im| * ‖z‖ ^ (-((min (2 * r) (2 * s + 1) : ℕ) : ℝ) - 1 / 2) := by
    simpa only [besselJ_sub_eq] using (h₁.add h₂).const_mul_left 2⁻¹
  have hcos : (fun z ↦ cos (z - ν * π / 2 - π / 4))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ}] fun z ↦ Real.exp |z.im| := by
    simpa only [sub_sub] using isBigO_cos_sub (ν * π / 2 + π / 4)
  have hsin : (fun z ↦ sin (z - ν * π / 2 - π / 4))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ}] fun z ↦ Real.exp |z.im| := by
    simpa only [sub_sub] using isBigO_sin_sub (ν * π / 2 + π / 4)
  simpa only [neg_mul, ← sub_eq_add_neg] using
    isBigO_sub_prefactor_mul_add ν inf_le_left hcos hsin.neg_left r s
      (by simpa only [neg_mul, ← sub_eq_add_neg] using h)

/-- **Hankel's expansion of `Y_ν`** (DLMF 10.17.4): for every complex order `ν`, every `δ > 0`
and all truncation orders `r` and `s` of the two sums, as `z → ∞` in `|arg z| ≤ π - δ`, with
`ω = z - νπ/2 - π/4`,
`Y_ν(z) - (2/(πz))^{1/2} (sin ω ∑_{k < r} (-1)ᵏ a_{2k}(ν) z^{-2k}
+ cos ω ∑_{k < s} (-1)ᵏ a_{2k+1}(ν) z^{-2k-1}) = O(e^{|Im z|} |z|^{-min(2r, 2s+1)-1/2})`. -/
theorem isBigO_besselY_sub_sum (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (r s : ℕ) :
    (fun z ↦ besselY ν z - (2 / (π * z)) ^ (1 / 2 : ℂ) *
        (sin (z - ν * π / 2 - π / 4) *
            ∑ k ∈ range r, (-1) ^ k * hankelCoeff ν (2 * k) / z ^ (2 * k) +
          cos (z - ν * π / 2 - π / 4) *
            ∑ k ∈ range s, (-1) ^ k * hankelCoeff ν (2 * k + 1) / z ^ (2 * k + 1)))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ}]
      fun z ↦ Real.exp |z.im| * ‖z‖ ^ (-((min (2 * r) (2 * s + 1) : ℕ) : ℝ) - 1 / 2) := by
  obtain ⟨h₁, h₂⟩ := isBigO_hankelH1_hankelH2_sub_sum ν hδ (min (2 * r) (2 * s + 1))
  have h : (fun z ↦ besselY ν z - (2 / (π * z)) ^ (1 / 2 : ℂ) *
      (sin (z - ν * π / 2 - π / 4) *
          ∑ k ∈ range ((min (2 * r) (2 * s + 1) + 1) / 2),
            (-1) ^ k * hankelCoeff ν (2 * k) / z ^ (2 * k) +
        cos (z - ν * π / 2 - π / 4) *
          ∑ k ∈ range (min (2 * r) (2 * s + 1) / 2),
            (-1) ^ k * hankelCoeff ν (2 * k + 1) / z ^ (2 * k + 1)))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ}]
      fun z ↦ Real.exp |z.im| * ‖z‖ ^ (-((min (2 * r) (2 * s + 1) : ℕ) : ℝ) - 1 / 2) := by
    simpa only [besselY_sub_eq] using (h₁.sub h₂).const_mul_left (2 * I)⁻¹
  have hcos : (fun z ↦ cos (z - ν * π / 2 - π / 4))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ}] fun z ↦ Real.exp |z.im| := by
    simpa only [sub_sub] using isBigO_cos_sub (ν * π / 2 + π / 4)
  have hsin : (fun z ↦ sin (z - ν * π / 2 - π / 4))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ}] fun z ↦ Real.exp |z.im| := by
    simpa only [sub_sub] using isBigO_sin_sub (ν * π / 2 + π / 4)
  exact isBigO_sub_prefactor_mul_add ν inf_le_left hsin hcos r s h

/-! ### The positive real axis -/

/-- Hankel's expansion of `J_ν` on the positive axis (DLMF 10.17.3): as `x → +∞`, with
`ω = x - νπ/2 - π/4`,
`J_ν(x) - (2/(πx))^{1/2} (cos ω ∑_{k < (N+1)/2} (-1)ᵏ a_{2k}(ν) x^{-2k}
- sin ω ∑_{k < N/2} (-1)ᵏ a_{2k+1}(ν) x^{-2k-1}) = O(x^{-N-1/2})`. -/
theorem isBigO_besselJ_ofReal_sub_sum (ν : ℂ) (N : ℕ) :
    (fun x : ℝ ↦ besselJ ν x - (2 / (π * x)) ^ (1 / 2 : ℂ) *
        (cos (x - ν * π / 2 - π / 4) *
            ∑ k ∈ range ((N + 1) / 2), (-1) ^ k * hankelCoeff ν (2 * k) / (x : ℂ) ^ (2 * k) -
          sin (x - ν * π / 2 - π / 4) *
            ∑ k ∈ range (N / 2), (-1) ^ k * hankelCoeff ν (2 * k + 1) / (x : ℂ) ^ (2 * k + 1)))
      =O[atTop] fun x ↦ x ^ (-(N : ℝ) - 1 / 2) := by
  simpa only [besselJ_sub_eq] using ((isBigO_hankelH1_ofReal_sub_sum ν N).add
    (isBigO_hankelH2_ofReal_sub_sum ν N)).const_mul_left 2⁻¹

/-- Hankel's expansion of `Y_ν` on the positive axis (DLMF 10.17.4): as `x → +∞`, with
`ω = x - νπ/2 - π/4`,
`Y_ν(x) - (2/(πx))^{1/2} (sin ω ∑_{k < (N+1)/2} (-1)ᵏ a_{2k}(ν) x^{-2k}
+ cos ω ∑_{k < N/2} (-1)ᵏ a_{2k+1}(ν) x^{-2k-1}) = O(x^{-N-1/2})`. -/
theorem isBigO_besselY_ofReal_sub_sum (ν : ℂ) (N : ℕ) :
    (fun x : ℝ ↦ besselY ν x - (2 / (π * x)) ^ (1 / 2 : ℂ) *
        (sin (x - ν * π / 2 - π / 4) *
            ∑ k ∈ range ((N + 1) / 2), (-1) ^ k * hankelCoeff ν (2 * k) / (x : ℂ) ^ (2 * k) +
          cos (x - ν * π / 2 - π / 4) *
            ∑ k ∈ range (N / 2), (-1) ^ k * hankelCoeff ν (2 * k + 1) / (x : ℂ) ^ (2 * k + 1)))
      =O[atTop] fun x ↦ x ^ (-(N : ℝ) - 1 / 2) := by
  simpa only [besselY_sub_eq] using ((isBigO_hankelH1_ofReal_sub_sum ν N).sub
    (isBigO_hankelH2_ofReal_sub_sum ν N)).const_mul_left (2 * I)⁻¹

/-- **The leading form of `J_ν`** (DLMF 10.7.8): as `x → +∞`,
`J_ν(x) = (2/(πx))^{1/2} cos(x - νπ/2 - π/4) + O(x^{-3/2})`, for every complex order `ν`. -/
theorem isBigO_besselJ_ofReal_sub_cos (ν : ℂ) :
    (fun x : ℝ ↦ besselJ ν x - (2 / (π * x)) ^ (1 / 2 : ℂ) * cos (x - ν * π / 2 - π / 4))
      =O[atTop] fun x ↦ x ^ (-(3 / 2) : ℝ) := by
  simpa [show (-1 - 2⁻¹ : ℝ) = -(3 / 2) by norm_num] using isBigO_besselJ_ofReal_sub_sum ν 1

/-- **The leading form of `Y_ν`** (DLMF 10.7.8): as `x → +∞`,
`Y_ν(x) = (2/(πx))^{1/2} sin(x - νπ/2 - π/4) + O(x^{-3/2})`, for every complex order `ν`. -/
theorem isBigO_besselY_ofReal_sub_sin (ν : ℂ) :
    (fun x : ℝ ↦ besselY ν x - (2 / (π * x)) ^ (1 / 2 : ℂ) * sin (x - ν * π / 2 - π / 4))
      =O[atTop] fun x ↦ x ^ (-(3 / 2) : ℝ) := by
  simpa [show (-1 - 2⁻¹ : ℝ) = -(3 / 2) by norm_num] using isBigO_besselY_ofReal_sub_sum ν 1

end Complex
