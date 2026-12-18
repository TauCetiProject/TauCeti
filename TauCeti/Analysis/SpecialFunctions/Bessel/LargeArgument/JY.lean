/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.LargeArgument.Hankel
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Hankel's expansions of `J_ν` and `Y_ν` for large argument

Put `ω = z - νπ/2 - π/4` and let `a_k(ν)` be Hankel's coefficients `TauCeti.hankelCoeff ν k`.
For every complex order `ν`, every `N` and every `δ > 0`, as `z → ∞` in `|arg z| ≤ π/2 - δ`,

```text
J_ν(z) = (2/(πz))^{1/2} (cos ω ∑_{k < (N+1)/2} (-1)ᵏ a_{2k}(ν) z^{-2k}
            - sin ω ∑_{k < N/2} (-1)ᵏ a_{2k+1}(ν) z^{-2k-1}) + O(e^{|Im z|} |z|^{-N-1/2}),
Y_ν(z) = (2/(πz))^{1/2} (sin ω ∑_{k < (N+1)/2} (-1)ᵏ a_{2k}(ν) z^{-2k}
            + cos ω ∑_{k < N/2} (-1)ᵏ a_{2k+1}(ν) z^{-2k-1}) + O(e^{|Im z|} |z|^{-N-1/2})
```

(DLMF 10.17.3 and 10.17.4). The two sums together hold the first `N` coefficients `a_0, …,
a_{N-1}`, the even ones in the first sum and the odd ones in the second. The expansions follow
from those of the Hankel functions, `Complex.isBigO_hankelH1_sub_sum` and
`Complex.isBigO_hankelH2_sub_sum`, by the connection formulas `J_ν = (H⁽¹⁾_ν + H⁽²⁾_ν)/2` and
`Y_ν = (H⁽¹⁾_ν - H⁽²⁾_ν)/(2i)` (DLMF 10.4.4). The sector is the intersection of the sectors of
the two Hankel expansions available here; DLMF states the expansions in `|ph z| ≤ π - δ`. The
envelope `e^{|Im z|}` dominates both `|e^{iω}|` and `|e^{-iω}|` up to the constant factor
`e^{π |Im ν|/2}`.

On the positive axis the bound is `O(x^{-N-1/2})`, and `N = 1` gives the leading forms
`J_ν(x) = (2/(πx))^{1/2} cos ω + O(x^{-3/2})` and `Y_ν(x) = (2/(πx))^{1/2} sin ω + O(x^{-3/2})`
as `x → +∞` (DLMF 10.7.8).

## Main results

* `Complex.isBigO_besselJ_sub_sum`, `Complex.isBigO_besselY_sub_sum`: the expansions in
  `|arg z| ≤ π/2 - δ` (DLMF 10.17.3, 10.17.4).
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

/-- Euler's formula for the two exponentials `e^{±iω}` of the Hankel expansions. -/
private theorem cexp_I_mul_and_cexp_neg_I_mul (w : ℂ) :
    cexp (I * w) = cos w + sin w * I ∧ cexp (-I * w) = cos w - sin w * I := by
  refine ⟨by rw [mul_comm, exp_mul_I], ?_⟩
  rw [show -I * w = -w * I by ring, exp_mul_I, cos_neg, sin_neg, neg_mul, sub_eq_add_neg]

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
    (cexp_I_mul_and_cexp_neg_I_mul _).1, (cexp_I_mul_and_cexp_neg_I_mul _).2]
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
    (cexp_I_mul_and_cexp_neg_I_mul _).1, (cexp_I_mul_and_cexp_neg_I_mul _).2]
  field_simp
  linear_combination (-(1 : ℂ)) * hY

/-! ### The expansions in the sector -/

/-- For purely imaginary `s` with `|Im s| ≤ 1`, the envelope `|e^{s (z - a)}| |z|^p` of an
oscillatory expansion is `O(e^{|Im z|} |z|^p)`, along any filter. -/
private theorem isBigO_norm_cexp_mul_rpow {l : Filter ℂ} {s : ℂ} (a : ℂ) (hs : s.re = 0)
    (hs1 : |s.im| ≤ 1) (p : ℝ) :
    (fun z ↦ ‖cexp (s * (z - a))‖ * ‖z‖ ^ p) =O[l] fun z ↦ Real.exp |z.im| * ‖z‖ ^ p := by
  refine IsBigO.of_bound (Real.exp |s.im * a.im|) (Eventually.of_forall fun z ↦ ?_)
  have hre : (s * (z - a)).re = -(s.im * z.im) + s.im * a.im := by
    simp only [mul_re, hs, sub_re, sub_im, zero_mul, zero_sub]
    ring
  have h₁ : -(s.im * z.im) ≤ |z.im| := (neg_le_abs _).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hs1)
  have hp : 0 ≤ ‖z‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
  rw [norm_mul, norm_mul, norm_norm, norm_exp, hre, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg hp, ← mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith [le_abs_self (s.im * a.im)]))
    hp

/-- The two Hankel expansions, both bounded by the envelope `e^{|Im z|} |z|^{-N-1/2}` in
`|arg z| ≤ π/2 - δ`. -/
private theorem isBigO_hankelH1_hankelH2_sub_sum (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ((fun z ↦ hankelH1 ν z - (2 / (π * z)) ^ (1 / 2 : ℂ) * cexp (I * (z - ν * π / 2 - π / 4)) *
        ∑ k ∈ range N, I ^ k * hankelCoeff ν k / z ^ k)
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 2 - δ}]
      fun z ↦ Real.exp |z.im| * ‖z‖ ^ (-(N : ℝ) - 1 / 2)) ∧
    ((fun z ↦ hankelH2 ν z - (2 / (π * z)) ^ (1 / 2 : ℂ) * cexp (-I * (z - ν * π / 2 - π / 4)) *
        ∑ k ∈ range N, (-I) ^ k * hankelCoeff ν k / z ^ k)
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 2 - δ}]
      fun z ↦ Real.exp |z.im| * ‖z‖ ^ (-(N : ℝ) - 1 / 2)) := by
  have hsub (s : ℂ) (z : ℂ) : s * (z - ν * π / 2 - π / 4) = s * (z - (ν * π / 2 + π / 4)) := by
    rw [sub_sub]
  refine ⟨((isBigO_hankelH1_sub_sum ν hδ N).mono (inf_le_inf_left _ (principal_mono.2 ?_))).trans
    ?_, ((isBigO_hankelH2_sub_sum ν hδ N).mono (inf_le_inf_left _ (principal_mono.2 ?_))).trans ?_⟩
  · intro z (hz : |arg z| ≤ π / 2 - δ)
    have := abs_le.1 hz
    exact ⟨by linarith, by linarith [Real.pi_pos]⟩
  · simpa only [hsub] using isBigO_norm_cexp_mul_rpow (s := I) _ I_re (by simp) _
  · intro z (hz : |arg z| ≤ π / 2 - δ)
    exact (abs_le.1 hz).2
  · simpa only [hsub] using isBigO_norm_cexp_mul_rpow (s := -I) _ (by simp) (by simp) _

/-- **Hankel's expansion of `J_ν`** (DLMF 10.17.3): for every complex order `ν`, every `δ > 0`
and every `N`, as `z → ∞` in `|arg z| ≤ π/2 - δ`, with `ω = z - νπ/2 - π/4`,
`J_ν(z) - (2/(πz))^{1/2} (cos ω ∑_{k < (N+1)/2} (-1)ᵏ a_{2k}(ν) z^{-2k}
- sin ω ∑_{k < N/2} (-1)ᵏ a_{2k+1}(ν) z^{-2k-1}) = O(e^{|Im z|} |z|^{-N-1/2})`. -/
theorem isBigO_besselJ_sub_sum (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (fun z ↦ besselJ ν z - (2 / (π * z)) ^ (1 / 2 : ℂ) *
        (cos (z - ν * π / 2 - π / 4) *
            ∑ k ∈ range ((N + 1) / 2), (-1) ^ k * hankelCoeff ν (2 * k) / z ^ (2 * k) -
          sin (z - ν * π / 2 - π / 4) *
            ∑ k ∈ range (N / 2), (-1) ^ k * hankelCoeff ν (2 * k + 1) / z ^ (2 * k + 1)))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 2 - δ}]
      fun z ↦ Real.exp |z.im| * ‖z‖ ^ (-(N : ℝ) - 1 / 2) := by
  obtain ⟨h₁, h₂⟩ := isBigO_hankelH1_hankelH2_sub_sum ν hδ N
  simpa only [besselJ_sub_eq] using (h₁.add h₂).const_mul_left 2⁻¹

/-- **Hankel's expansion of `Y_ν`** (DLMF 10.17.4): for every complex order `ν`, every `δ > 0`
and every `N`, as `z → ∞` in `|arg z| ≤ π/2 - δ`, with `ω = z - νπ/2 - π/4`,
`Y_ν(z) - (2/(πz))^{1/2} (sin ω ∑_{k < (N+1)/2} (-1)ᵏ a_{2k}(ν) z^{-2k}
+ cos ω ∑_{k < N/2} (-1)ᵏ a_{2k+1}(ν) z^{-2k-1}) = O(e^{|Im z|} |z|^{-N-1/2})`. -/
theorem isBigO_besselY_sub_sum (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (fun z ↦ besselY ν z - (2 / (π * z)) ^ (1 / 2 : ℂ) *
        (sin (z - ν * π / 2 - π / 4) *
            ∑ k ∈ range ((N + 1) / 2), (-1) ^ k * hankelCoeff ν (2 * k) / z ^ (2 * k) +
          cos (z - ν * π / 2 - π / 4) *
            ∑ k ∈ range (N / 2), (-1) ^ k * hankelCoeff ν (2 * k + 1) / z ^ (2 * k + 1)))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 2 - δ}]
      fun z ↦ Real.exp |z.im| * ‖z‖ ^ (-(N : ℝ) - 1 / 2) := by
  obtain ⟨h₁, h₂⟩ := isBigO_hankelH1_hankelH2_sub_sum ν hδ N
  simpa only [besselY_sub_eq] using (h₁.sub h₂).const_mul_left (2 * I)⁻¹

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
