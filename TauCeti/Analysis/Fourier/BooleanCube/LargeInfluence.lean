/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.KahnKalaiLinial
import TauCeti.Analysis.Fourier.BooleanCube.Hypercontractivity

/-!
# Coordinates of large influence on the Boolean cube

For a sign-valued function, the damped Fourier weight above each coordinate is controlled
by a power of its influence. This gives two lower bounds on the largest influence. The
edge-isoperimetric form depends only on the ratio of total influence to variance. The
Kahn–Kalai–Linial theorem gives a bound in terms of variance and dimension alone, improving
the average bound from the Poincaré inequality by a logarithmic factor in high dimensions.

## References

* R. O'Donnell, *Analysis of Boolean Functions* (arXiv:2105.10386), Corollary 9.25,
  §9.6 (KKL Edge-Isoperimetric Theorem and KKL Theorem) and Exercise 9.29.
* J. Kahn, G. Kalai and N. Linial, *The influence of variables on Boolean functions* (1988).
-/

public section

open Finset
open scoped BigOperators

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Fourier weight on sets containing `i`, damped by `ρ` for each other coordinate,
is at most the influence of `i` raised to the power `2 / (1 + ρ)`. -/
theorem sum_pow_mul_sq_walshCoeff_le_influence_rpow {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    {f : (ι → ZMod 2) → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) (i : ι) :
    ∑ S with i ∈ S, ρ ^ (#S - 1) * walshCoeff f S ^ 2 ≤
      influence i f ^ (2 / (1 + ρ)) := by
  -- The absolute derivative is an indicator, so every positive moment is its mean.
  have hm : (𝔼 x, |cubeDeriv i f x| ^ (1 + ρ)) = influence i f := by
    rw [← expect_abs_cubeDeriv i hf]
    refine expect_congr rfl fun x _ ↦ ?_
    have hp : 1 + ρ ≠ 0 := by positivity
    rcases cubeDeriv_eq_zero_or_eq_one_or_eq_neg_one i hf x with h | h | h <;>
      simp [h, Real.zero_rpow hp]
  rw [← noiseStability_cubeDeriv, noiseStability_def]
  refine (expect_mul_noise_le_cubeNorm_mul_cubeNorm hρ₀ hρ₀ (by nlinarith)
    (sq ρ).le _ _).trans_eq ?_
  rw [cubeNorm_def, hm, ← sq, ← Real.rpow_mul_natCast (influence_nonneg i f)]
  congr 1
  ring

/-- **Edge-isoperimetric Kahn–Kalai–Linial theorem.** For a sign-valued function of
nonzero variance, some coordinate has influence at least `(9 / r²) * 9^(-r)`, where
`r` is the ratio of total influence to variance. -/
theorem exists_le_influence_of_totalInfluence {f : (ι → ZMod 2) → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) (hvar : variance f ≠ 0) :
    ∃ i : ι, 9 / (totalInfluence f / variance f) ^ 2 *
      (9 : ℝ) ^ (-(totalInfluence f / variance f)) ≤ influence i f := by
  have hv := (variance_nonneg f).lt_of_ne' hvar
  have ht := hv.trans_le (variance_le_totalInfluence f)
  obtain ⟨i, hi, h⟩ := exists_variance_mul_rpow_mul_influence_le
    (ρ := 1 / 3) (by norm_num) hvar
  refine ⟨i, ?_⟩
  have hb := sum_pow_mul_sq_walshCoeff_le_influence_rpow
    (ρ := 1 / 3) (by norm_num) (by norm_num) hf i
  rw [← noiseStability_cubeDeriv] at hb
  have he : (2 : ℝ) / (1 + 1 / 3) = 1 / 2 + 1 := by norm_num
  rw [he, Real.rpow_add_one hi.ne', ← Real.sqrt_eq_rpow] at hb
  -- Cancel the positive influence before squaring.
  set r := totalInfluence f / variance f
  have hs : 3 / r * (1 / 3 : ℝ) ^ r ≤ Real.sqrt (influence i f) := by
    have hc := h.trans (mul_le_mul_of_nonneg_left hb (by positivity))
    rw [← mul_assoc _ _ (influence i f), mul_le_mul_iff_left₀ hi] at hc
    dsimp [r] at *
    field_simp at hc ⊢
    linarith
  have hp : ((1 / 3 : ℝ) ^ r) ^ 2 = (9 : ℝ) ^ (-r) := by
    rw [← Real.rpow_mul_natCast (by norm_num), mul_comm r,
      Real.rpow_natCast_mul (by norm_num), Real.rpow_neg (by norm_num),
      ← Real.inv_rpow (by norm_num)]
    norm_num
  have hs' := pow_le_pow_left₀ (by positivity) hs 2
  rw [mul_pow, div_pow, hp, Real.sq_sqrt hi.le] at hs'
  norm_num at hs'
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
  obtain ⟨i, hi⟩ := exists_le_influence_of_totalInfluence hf hv.ne'
  refine ⟨i, le_trans ?_ ((log_div_five_mul_le_nine_div_sq_mul_rpow_neg hr hl).trans hi)⟩
  have hv₁ : variance f ≤ 1 := by
    rw [variance_eq_one_sub_sq_expect hf]
    exact sub_le_self _ (sq_nonneg _)
  have : 0 ≤ Real.log n := (by positivity : 0 ≤ 5 * (totalInfluence f / variance f)).trans hl
  calc 1 / 5 * variance f * Real.log n / n = variance f * (Real.log n / (5 * n)) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hv₁

end TauCeti
