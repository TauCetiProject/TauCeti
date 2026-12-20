/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Noise.Stability
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Fourier.BooleanCube.Hypercontractivity
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The theorem of Kahn, Kalai and Linial

The theorem of Kahn, Kalai and Linial says that a sign-valued function `f` on the cube
`ι → ZMod 2` of dimension `n ≥ 1` has a coordinate of influence at least
`(1/5) * variance f * log n / n`. It is proved in two steps. The *edge-isoperimetric form* gives a
coordinate of influence at least `(9 / r ^ 2) * 9 ^ (-r)`, where
`r = totalInfluence f / variance f`; it combines the hypercontractive bound
`noiseStability (1/3) (cubeDeriv i f) ≤ influence i f ^ (3/2)` for each coordinate (O'Donnell,
Corollary 9.25) with a lower bound on the sum of these noise stabilities. The logarithmic form
follows by comparing `(9 / r ^ 2) * 9 ^ (-r)` with `log n / (5 * n)` when `r` is small, and by
averaging the influences when `r` is large.

The *spectral ingredient* is the lower bound on the noise stabilities of the derivatives. For
`0 ≤ ρ`, their sum is `∑ S, #S * ρ ^ (#S - 1) * walshCoeff f S ^ 2`, and by Jensen's inequality for
`t ↦ ρ ^ t` with the weights `walshCoeff f S ^ 2` on the nonempty sets,
`variance f * ρ ^ r ≤ ρ * ∑ i, noiseStability ρ (cubeDeriv i f)`. At `ρ = 1/3` this is the bound
`3 * variance f * 3 ^ (-r) ≤ ∑ i, noiseStability (1/3) (cubeDeriv i f)` of the edge-isoperimetric
form. Since the influences add up to `totalInfluence f`, some coordinate `i` of positive influence
receives at least its share of this bound:
`variance f * ρ ^ r * influence i f ≤ ρ * totalInfluence f * noiseStability ρ (cubeDeriv i f)`.
Bounding the right side by the hypercontractive bound and dividing by `influence i f` gives the
edge-isoperimetric form.

The *numerical ingredient* is the inequality `log x / (5 * x) ≤ (9 / r ^ 2) * 9 ^ (-r)` for
`0 < r` with `5 * r ≤ log x`. It rests on `(log x) ^ 3 ≤ 1125 * x ^ (2/5)` for `1 ≤ x`, a
consequence of `u ^ 3 / 3! ≤ exp u` for `0 ≤ u`, and on `9 ≤ exp 3`.

## Main results

* `TauCeti.variance_mul_rpow_le_mul_sum_noiseStability_cubeDeriv`: for `0 ≤ ρ`,
  `variance f * ρ ^ (totalInfluence f / variance f) ≤ ρ * ∑ i, noiseStability ρ (cubeDeriv i f)`.
* `TauCeti.exists_variance_mul_rpow_mul_influence_le`: for `0 ≤ ρ` and `variance f ≠ 0`, some
  coordinate `i` with `0 < influence i f` has
  `variance f * ρ ^ r * influence i f ≤ ρ * totalInfluence f * noiseStability ρ (cubeDeriv i f)`.
* `TauCeti.log_div_five_mul_le_nine_div_sq_mul_rpow_neg`: for `0 < r` with `5 * r ≤ log x`,
  `log x / (5 * x) ≤ 9 / r ^ 2 * 9 ^ (-r)`.
* `TauCeti.sum_pow_mul_sq_walshCoeff_le_influence_rpow`: for sign-valued functions and
  `0 ≤ ρ ≤ 1`, the damped Fourier weight above `i` is at most `influence i f ^ (2 / (1 + ρ))`.
* `TauCeti.noiseStability_one_third_cubeDeriv_le`: for sign-valued `f`, the noise stability of
  `cubeDeriv i f` at `1/3` is at most `Real.sqrt (influence i f) * influence i f`.
* `TauCeti.exists_nine_div_sq_mul_rpow_neg_le_influence`: the edge-isoperimetric form of KKL
  for sign-valued functions of nonzero variance.
* `TauCeti.exists_log_div_le_influence`: the logarithmic KKL bound for sign-valued functions
  in positive dimension.

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014
  (arXiv:2105.10386), Corollaries 9.12 and 9.25, Section 9.6 (KKL Edge-Isoperimetric Theorem and KKL
  Theorem) and Exercise 9.29.
* J. Kahn, G. Kalai and N. Linial, *The influence of variables on Boolean functions*, Proceedings
  of the 29th Annual Symposium on Foundations of Computer Science (1988), 68–80.
-/

public section

open Finset
open scoped BigOperators

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The spectral ingredient -/

/-- For `0 ≤ ρ`, `ρ` times the sum of the noise stabilities at `ρ` of the derivatives of `f` is at
least `variance f * ρ ^ (totalInfluence f / variance f)`. At `ρ = 1/3` this is the lower bound
`3 * variance f * 3 ^ (-r) ≤ ∑ i, noiseStability (1/3) (cubeDeriv i f)`, with
`r = totalInfluence f / variance f`, of the edge-isoperimetric form of the theorem of Kahn, Kalai
and Linial. -/
theorem variance_mul_rpow_le_mul_sum_noiseStability_cubeDeriv {ρ : ℝ} (hρ : 0 ≤ ρ)
    (f : (ι → ZMod 2) → ℝ) :
    variance f * ρ ^ (totalInfluence f / variance f) ≤
      ρ * ∑ i, noiseStability ρ (cubeDeriv i f) := by
  refine (variance_mul_rpow_le_noiseStability_sub_sq hρ f).trans ?_
  rw [noiseStability_eq_sq_expect_add_sum, add_sub_cancel_left, sum_noiseStability_cubeDeriv,
    mul_sum]
  refine (sum_le_sum fun S hS ↦ ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity)
  -- For a nonempty `S`, `ρ * (#S * ρ ^ (#S - 1)) = #S * ρ ^ #S` and `1 ≤ #S`.
  have hcard : 1 ≤ #S := (mem_filter.1 hS).2.card_pos
  have hpow : ρ * ρ ^ (#S - 1) = ρ ^ #S := by rw [← pow_succ', Nat.sub_add_cancel hcard]
  calc ρ ^ #S * walshCoeff f S ^ 2 ≤ (#S : ℝ) * (ρ ^ #S * walshCoeff f S ^ 2) :=
        le_mul_of_one_le_left (by positivity) (by exact_mod_cast hcard)
    _ = ρ * ((#S : ℝ) * ρ ^ (#S - 1) * walshCoeff f S ^ 2) := by
        rw [← hpow]
        ring

/-- For `0 ≤ ρ` and `variance f ≠ 0`, some coordinate `i` of positive influence has
`variance f * ρ ^ r * influence i f ≤ ρ * totalInfluence f * noiseStability ρ (cubeDeriv i f)`,
where `r = totalInfluence f / variance f`: the derivative in direction `i` has at least its share,
in proportion to `influence i f`, of the lower bound
`variance f * ρ ^ r ≤ ρ * ∑ i, noiseStability ρ (cubeDeriv i f)`.

Combined with the hypercontractive bound
`noiseStability (1/3) (cubeDeriv i f) ≤ influence i f ^ (3/2)` for a sign-valued `f` and divided by
`influence i f`, this gives `3 * 3 ^ (-r) / r ≤ influence i f ^ (1/2)`, the edge-isoperimetric form
of the theorem of Kahn, Kalai and Linial. -/
theorem exists_variance_mul_rpow_mul_influence_le {ρ : ℝ} (hρ : 0 ≤ ρ)
    {f : (ι → ZMod 2) → ℝ} (hf : variance f ≠ 0) :
    ∃ i, 0 < influence i f ∧
      variance f * ρ ^ (totalInfluence f / variance f) * influence i f ≤
        ρ * totalInfluence f * noiseStability ρ (cubeDeriv i f) := by
  set s : Finset ι := {i | 0 < influence i f}
  have hzero (i : ι) (hi : i ∉ s) : influence i f = 0 :=
    le_antisymm (not_lt.1 (by simpa [s] using hi)) (influence_nonneg i f)
  -- Both sums may be restricted to the coordinates of positive influence.
  have hsI : ∑ i ∈ s, influence i f = totalInfluence f := by
    rw [totalInfluence_def]
    exact sum_subset (subset_univ _) fun i _ hi ↦ hzero i hi
  have hsS : ∑ i ∈ s, noiseStability ρ (cubeDeriv i f) =
      ∑ i, noiseStability ρ (cubeDeriv i f) :=
    sum_subset (subset_univ _) fun i _ hi ↦ by
      simp [(cubeDeriv_eq_zero_iff i f).2 (hzero i hi), noiseStability_def]
  have hI : 0 < totalInfluence f :=
    ((variance_nonneg f).lt_of_ne' hf).trans_le (variance_le_totalInfluence f)
  have hs : s.Nonempty := nonempty_of_sum_ne_zero (hsI ▸ hI.ne')
  obtain ⟨i, hi, hle⟩ := exists_le_of_sum_le hs (f := fun i ↦
      variance f * ρ ^ (totalInfluence f / variance f) * influence i f)
    (g := fun i ↦ ρ * totalInfluence f * noiseStability ρ (cubeDeriv i f)) (by
      rw [← mul_sum, ← mul_sum, hsI, hsS]
      linear_combination totalInfluence f *
        variance_mul_rpow_le_mul_sum_noiseStability_cubeDeriv hρ f)
  exact ⟨i, (mem_filter.1 hi).2, hle⟩

/-! ### The numerical ingredient -/

/-- The case `r = L / 5` of `log_div_five_mul_le_nine_div_sq_mul_rpow_neg`, written with
`x = exp L`. Since `9 ≤ exp 3`, the right side is at least `(225 / L ^ 2) * exp (-(3 * L / 5))`,
and the comparison with that is `L ^ 3 ≤ 1125 * exp (2 * L / 5)`. -/
private lemma div_five_mul_exp_le {L : ℝ} (hL : 0 < L) :
    L / (5 * Real.exp L) ≤ 9 / (L / 5) ^ 2 * (9 : ℝ) ^ (-(L / 5)) := by
  have h9 : (9 : ℝ) ≤ Real.exp 3 := by
    have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3
    rw [Real.exp_one_pow] at h
    norm_num at h
    linarith
  have hexp : Real.exp (-(3 * L / 5)) ≤ (9 : ℝ) ^ (-(L / 5)) := by
    rw [Real.rpow_neg (by norm_num), show -(3 * L / 5) = -(3 * (L / 5)) by ring, Real.exp_neg,
      Real.exp_mul]
    gcongr
  have he : Real.exp L = Real.exp (2 * L / 5) * Real.exp (3 * L / 5) := by
    rw [← Real.exp_add]
    ring_nf
  have hE : 225 / L ^ 2 * (Real.exp (3 * L / 5))⁻¹ *
      (5 * (Real.exp (2 * L / 5) * Real.exp (3 * L / 5))) =
        1125 * Real.exp (2 * L / 5) / L ^ 2 := by
    field_simp
    ring
  -- `(2 * L / 5) ^ 3 / 3! ≤ exp (2 * L / 5)` gives `L ^ 3 ≤ (375 / 4) * exp (2 * L / 5)`.
  have h3 := Real.pow_div_factorial_le_exp (x := 2 * L / 5) (by positivity) 3
  norm_num [Nat.factorial] at h3
  calc L / (5 * Real.exp L) ≤ 225 / L ^ 2 * Real.exp (-(3 * L / 5)) := by
        rw [div_le_iff₀ (by positivity), he, Real.exp_neg, hE, le_div_iff₀ (by positivity)]
        nlinarith [pow_pos hL 3]
    _ ≤ 225 / L ^ 2 * (9 : ℝ) ^ (-(L / 5)) := by gcongr
    _ = 9 / (L / 5) ^ 2 * (9 : ℝ) ^ (-(L / 5)) := by
        congr 1
        field_simp
        norm_num

/-- The numerical comparison behind the logarithmic form of the theorem of Kahn, Kalai and
Linial: for `0 < r` with `5 * r ≤ log x`, `log x / (5 * x) ≤ (9 / r ^ 2) * 9 ^ (-r)`. Applied with
`x = n` the dimension of the cube and `r = totalInfluence f / variance f`, it turns the bound
`(9 / r ^ 2) * 9 ^ (-r)` on the largest influence into the bound `log n / (5 * n)`. -/
theorem log_div_five_mul_le_nine_div_sq_mul_rpow_neg {x r : ℝ} (hr : 0 < r)
    (hrx : 5 * r ≤ Real.log x) :
    Real.log x / (5 * x) ≤ 9 / r ^ 2 * (9 : ℝ) ^ (-r) := by
  have hL : 0 < Real.log x := by linarith
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hL
  rcases hx.lt_or_gt with hx | hx
  · -- For `x < 0` the left side is negative.
    exact (div_neg_of_pos_of_neg hL (by linarith)).le.trans (by positivity)
  -- The function `r ↦ (9 / r ^ 2) * 9 ^ (-r)` decreases, so it is at least its value at
  -- `log x / 5`.
  have hrL : r ≤ Real.log x / 5 := by linarith
  calc Real.log x / (5 * x) = Real.log x / (5 * Real.exp (Real.log x)) := by
        rw [Real.exp_log hx]
    _ ≤ 9 / (Real.log x / 5) ^ 2 * (9 : ℝ) ^ (-(Real.log x / 5)) := div_five_mul_exp_le hL
    _ ≤ 9 / r ^ 2 * (9 : ℝ) ^ (-r) := by
        gcongr
        norm_num

/-- The Fourier weight on sets containing `i`, damped by `ρ` for each other coordinate,
is at most the influence of `i` raised to the power `2 / (1 + ρ)`. -/
theorem sum_pow_mul_sq_walshCoeff_le_influence_rpow {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    {f : (ι → ZMod 2) → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) (i : ι) :
    ∑ S with i ∈ S, ρ ^ (#S - 1) * walshCoeff f S ^ 2 ≤
      influence i f ^ (2 / (1 + ρ)) := by
  rw [← noiseStability_cubeDeriv, ← expect_abs_cubeDeriv i hf]
  refine noiseStability_le_rpow hρ₀ hρ₁ (abs_cubeDeriv_le i ?_)
  intro x
  rcases hf x with h | h <;> simp [h]

/-- For sign-valued `f`, the noise stability of `cubeDeriv i f` at `1/3` is at most the
three-halves power of the influence of `i` on `f`, even when that influence is zero. -/
theorem noiseStability_one_third_cubeDeriv_le {f : (ι → ZMod 2) → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) (i : ι) :
    noiseStability (1 / 3) (cubeDeriv i f) ≤ Real.sqrt (influence i f) * influence i f := by
  rw [noiseStability_cubeDeriv]
  refine (sum_pow_mul_sq_walshCoeff_le_influence_rpow (ρ := 1 / 3) (by norm_num)
    (by norm_num) hf i).trans_eq ?_
  norm_num [Real.rpow_three_div_two_eq_mul_sqrt, mul_comm]

/-- **Edge-isoperimetric Kahn–Kalai–Linial theorem.** For a sign-valued function of
nonzero variance, some coordinate has influence at least `(9 / r²) * 9^(-r)`, where
`r` is the ratio of total influence to variance. -/
theorem exists_nine_div_sq_mul_rpow_neg_le_influence {f : (ι → ZMod 2) → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) (hvar : variance f ≠ 0) :
    ∃ i : ι, 9 / (totalInfluence f / variance f) ^ 2 *
      (9 : ℝ) ^ (-(totalInfluence f / variance f)) ≤ influence i f := by
  have hv := (variance_nonneg f).lt_of_ne' hvar
  have ht := hv.trans_le (variance_le_totalInfluence f)
  obtain ⟨i, hi, h⟩ := exists_variance_mul_rpow_mul_influence_le
    (ρ := 1 / 3) (by norm_num) hvar
  refine ⟨i, ?_⟩
  have hb := noiseStability_one_third_cubeDeriv_le hf i
  -- Cancel the positive influence before squaring.
  set r := totalInfluence f / variance f
  have hs : 3 / r * (1 / 3 : ℝ) ^ r ≤ Real.sqrt (influence i f) := by
    have hc := h.trans (mul_le_mul_of_nonneg_left hb (by positivity))
    rw [← mul_assoc _ _ (influence i f), mul_le_mul_iff_left₀ hi] at hc
    dsimp only [r] at hc ⊢
    field_simp at hc ⊢
    linarith only [hc]
  have hp : ((1 / 3 : ℝ) ^ r) ^ 2 = (9 : ℝ) ^ (-r) := by
    rw [Real.rpow_pow_comm (by norm_num), Real.rpow_neg_eq_inv_rpow]
    norm_num
  have hs' := pow_le_pow_left₀ (by positivity) hs 2
  rw [mul_pow, div_pow, (by norm_num : (3 : ℝ) ^ 2 = 9), hp, Real.sq_sqrt hi.le] at hs'
  exact hs'

/-- **Kahn–Kalai–Linial theorem.** On a cube of positive dimension `n`, every sign-valued
function has a coordinate of influence at least `variance f * log n / (5 * n)`. -/
theorem exists_log_div_le_influence [Nonempty ι] {f : (ι → ZMod 2) → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) :
    ∃ i : ι, 1 / 5 * variance f * Real.log (Fintype.card ι) / Fintype.card ι ≤
      influence i f := by
  let n : ℝ := Fintype.card ι
  by_cases h : 1 / 5 * variance f * Real.log n ≤ totalInfluence f
  · obtain ⟨i, -, hi⟩ := exists_le_of_le_expect (univ_nonempty (α := ι))
      (le_refl (𝔼 i, influence i f))
    rw [Fintype.expect_eq_sum_div_card, ← totalInfluence_def] at hi
    exact ⟨i, (div_le_div_of_nonneg_right h (by positivity)).trans hi⟩
  have ht := totalInfluence_nonneg f
  have hv : 0 < variance f := (variance_nonneg f).lt_of_ne fun hz ↦ by
    simp [← hz, ht] at h
  have hr : 0 < totalInfluence f / variance f :=
    div_pos (hv.trans_le (variance_le_totalInfluence f)) hv
  have hl : 5 * (totalInfluence f / variance f) ≤ Real.log n := by
    rw [← mul_div_assoc, div_le_iff₀ hv]
    linarith
  obtain ⟨i, hi⟩ := exists_nine_div_sq_mul_rpow_neg_le_influence hf hv.ne'
  refine ⟨i, le_trans ?_ ((log_div_five_mul_le_nine_div_sq_mul_rpow_neg hr hl).trans hi)⟩
  have : 0 ≤ Real.log n := (by positivity : 0 ≤ 5 * (totalInfluence f / variance f)).trans hl
  calc 1 / 5 * variance f * Real.log n / n = variance f * (Real.log n / (5 * n)) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (variance_le_one hf)

end TauCeti
