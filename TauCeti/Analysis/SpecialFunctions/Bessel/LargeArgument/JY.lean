/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.LargeArgument.Hankel
import TauCeti.Algebra.BigOperators.Finset.Range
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

/-! ### The envelope and the further terms -/

/-- `cos (z - a)` and `sin (z - a)` are `O(e^{|Im z|})`. -/
private theorem isBigO_cos_sin_sub (a : ℂ) (l : Filter ℂ) :
    (fun z ↦ cos (z - a)) =O[l] (fun z ↦ Real.exp |z.im|) ∧
      (fun z ↦ sin (z - a)) =O[l] fun z ↦ Real.exp |z.im| := by
  have h₁ : (fun z ↦ cexp ((z - a) * I)) =O[l] fun z ↦ Real.exp |z.im| := by
    simpa only [mul_comm I, I_im, abs_one, one_mul] using
      isBigO_cexp_mul_sub (l := l) (s := I) I_re a
  have h₂ : (fun z ↦ cexp (-(z - a) * I)) =O[l] fun z ↦ Real.exp |z.im| := by
    simpa only [neg_mul, mul_comm I, neg_im, I_im, abs_neg, abs_one, one_mul] using
      isBigO_cexp_mul_sub (l := l) (s := -I) (by simp) a
  refine ⟨((h₁.add h₂).const_mul_left 2⁻¹).congr_left fun z ↦ ?_,
    ((h₂.sub h₁).const_mul_left (I / 2)).congr_left fun z ↦ ?_⟩
  · rw [Complex.cos]
    ring
  · rw [Complex.sin]
    ring

/-- A finite sum of terms `c_k z^{-e_k}` with every `e_k ≥ N` is `O(|z|^{-N})` at infinity. -/
private theorem isBigO_sum_div_pow (c : ℕ → ℂ) (e : ℕ → ℕ) {N : ℕ} (t : Finset ℕ)
    (he : ∀ k ∈ t, N ≤ e k) :
    (fun z : ℂ ↦ ∑ k ∈ t, c k / z ^ e k) =O[cobounded ℂ] fun z ↦ ‖z‖ ^ (-(N : ℝ)) := by
  refine IsBigO.fun_sum fun k hk ↦ ?_
  refine IsBigO.of_bound ‖c k‖ ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with z hz
  rw [norm_div, norm_pow, Real.norm_of_nonneg (by positivity), Real.rpow_neg (norm_nonneg z),
    Real.rpow_natCast, div_eq_mul_inv]
  gcongr
  exact he k hk

/-- The prefactor times a combination of `cos ω` and `sin ω` with the sums of the further terms is
of the order of the remainder. -/
private theorem isBigO_prefactor_mul_add {l : Filter ℂ} (hl : l ≤ cobounded ℂ) {f g S T : ℂ → ℂ}
    {N : ℕ} (hf : f =O[l] fun z ↦ Real.exp |z.im|) (hg : g =O[l] fun z ↦ Real.exp |z.im|)
    (hS : S =O[cobounded ℂ] fun z ↦ ‖z‖ ^ (-(N : ℝ)))
    (hT : T =O[cobounded ℂ] fun z ↦ ‖z‖ ^ (-(N : ℝ))) :
    (fun z ↦ (2 / (π * z)) ^ (1 / 2 : ℂ) * (f z * S z + g z * T z))
      =O[l] fun z ↦ Real.exp |z.im| * ‖z‖ ^ (-(N : ℝ) - 1 / 2) := by
  have hP : (fun z : ℂ ↦ (2 / (π * z)) ^ (1 / 2 : ℂ)) =O[l] fun z ↦ ‖z‖ ^ (-(1 / 2) : ℝ) :=
    IsBigO.of_bound ((2 / π) ^ (1 / 2 : ℝ)) (Eventually.of_forall fun z ↦ by
      rw [norm_two_div_pi_mul_cpow_one_half, Real.norm_of_nonneg (by positivity)])
  refine (hP.mul ((hf.mul (hS.mono hl)).add (hg.mul (hT.mono hl)))).congr' .rfl ?_
  filter_upwards [hl (eventually_ne_cobounded (0 : ℂ))] with z hz
  rw [show -(N : ℝ) - 1 / 2 = -(1 / 2) + -(N : ℝ) by ring,
    Real.rpow_add (norm_pos_iff.2 hz)]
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
  set N := min (2 * r) (2 * s + 1) with _hN
  have hr : (N + 1) / 2 ≤ r := by omega
  have hs : N / 2 ≤ s := by omega
  obtain ⟨h₁, h₂⟩ := isBigO_hankelH1_hankelH2_sub_sum ν hδ N
  have h : (fun z ↦ besselJ ν z - (2 / (π * z)) ^ (1 / 2 : ℂ) *
      (cos (z - ν * π / 2 - π / 4) *
          ∑ k ∈ range ((N + 1) / 2), (-1) ^ k * hankelCoeff ν (2 * k) / z ^ (2 * k) -
        sin (z - ν * π / 2 - π / 4) *
          ∑ k ∈ range (N / 2), (-1) ^ k * hankelCoeff ν (2 * k + 1) / z ^ (2 * k + 1)))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ}]
      fun z ↦ Real.exp |z.im| * ‖z‖ ^ (-(N : ℝ) - 1 / 2) := by
    simpa only [besselJ_sub_eq] using (h₁.add h₂).const_mul_left 2⁻¹
  have hcs := isBigO_cos_sin_sub (ν * π / 2 + π / 4) (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ})
  simp only [← sub_sub] at hcs
  refine (h.sub (isBigO_prefactor_mul_add (N := N) inf_le_left hcs.1 hcs.2.neg_left
    (isBigO_sum_div_pow (fun k ↦ (-1) ^ k * hankelCoeff ν (2 * k)) (fun k ↦ 2 * k)
      (Ico ((N + 1) / 2) r) fun k hk ↦ by have := (mem_Ico.1 hk).1; omega)
    (isBigO_sum_div_pow (fun k ↦ (-1) ^ k * hankelCoeff ν (2 * k + 1)) (fun k ↦ 2 * k + 1)
      (Ico (N / 2) s) fun k hk ↦ by have := (mem_Ico.1 hk).1; omega))).congr_left fun z ↦ ?_
  rw [← sum_range_add_sum_Ico _ hr, ← sum_range_add_sum_Ico _ hs]
  ring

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
  set N := min (2 * r) (2 * s + 1) with _hN
  have hr : (N + 1) / 2 ≤ r := by omega
  have hs : N / 2 ≤ s := by omega
  obtain ⟨h₁, h₂⟩ := isBigO_hankelH1_hankelH2_sub_sum ν hδ N
  have h : (fun z ↦ besselY ν z - (2 / (π * z)) ^ (1 / 2 : ℂ) *
      (sin (z - ν * π / 2 - π / 4) *
          ∑ k ∈ range ((N + 1) / 2), (-1) ^ k * hankelCoeff ν (2 * k) / z ^ (2 * k) +
        cos (z - ν * π / 2 - π / 4) *
          ∑ k ∈ range (N / 2), (-1) ^ k * hankelCoeff ν (2 * k + 1) / z ^ (2 * k + 1)))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ}]
      fun z ↦ Real.exp |z.im| * ‖z‖ ^ (-(N : ℝ) - 1 / 2) := by
    simpa only [besselY_sub_eq] using (h₁.sub h₂).const_mul_left (2 * I)⁻¹
  have hcs := isBigO_cos_sin_sub (ν * π / 2 + π / 4) (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ})
  simp only [← sub_sub] at hcs
  refine (h.sub (isBigO_prefactor_mul_add (N := N) inf_le_left hcs.2 hcs.1
    (isBigO_sum_div_pow (fun k ↦ (-1) ^ k * hankelCoeff ν (2 * k)) (fun k ↦ 2 * k)
      (Ico ((N + 1) / 2) r) fun k hk ↦ by have := (mem_Ico.1 hk).1; omega)
    (isBigO_sum_div_pow (fun k ↦ (-1) ^ k * hankelCoeff ν (2 * k + 1)) (fun k ↦ 2 * k + 1)
      (Ico (N / 2) s) fun k hk ↦ by have := (mem_Ico.1 hk).1; omega))).congr_left fun z ↦ ?_
  rw [← sum_range_add_sum_Ico _ hr, ← sum_range_add_sum_Ico _ hs]
  ring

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
