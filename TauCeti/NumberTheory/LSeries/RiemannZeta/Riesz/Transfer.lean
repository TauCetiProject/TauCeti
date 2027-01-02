/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.NumberTheory.LSeries.RiemannZeta.Riesz.Cosine
public import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv.Riesz.Geometric
public import TauCeti.NumberTheory.LSeries.RiemannZeta.FirstRieszSum

/-!
# A zero bound from the prime-free interval below two

The centered geometric difference of the zero series can be evaluated on
the prime side. At the first few powers of a small ratio, the entire prime
contribution vanishes. All nonconstant terms of a cosine majorant can then
be bounded by a quadratic error when the first coefficient dominates the
negative part of the remaining coefficients. Only the constant term pays
the cost of the full sum over zeros.
-/

public section

open Real Finset
open scoped ArithmeticFunction.vonMangoldt

namespace TauCeti.LFunctions.ZetaZeroDifference

open PrimitiveDirichletCharacter

/-- Exact balance of the weighted primes, the nontrivial zeros and the trivial
zeros. The geometric difference cancels both affine terms in the Riesz formula. -/
theorem prime_identity {r y : ℝ} (hr : 1 ≤ r) (hy : 1 ≤ y) :
    let S := fun t ↦ (rieszSum (fun n ↦ (Λ n : ℂ)) t).re
    √(y * r) * zetaZeroDifference r (y * r) +
      (S (y * r * r) - (1 + r) * S (y * r) + r * S y) + rieszGammaDrop 2 2 r y =
        y * (r - 1) * r * log r := by
  intro S
  have h₀ := zero_lt_one.trans_le hy
  have hr₀ := zero_lt_one.trans_le hr
  have ht (z : ℝ) (hz : 1 ≤ z) :
      S z + (z * (1 + eulerMascheroniConstant) - z * log z) =
        (rieszZeroSeries zetaEntireCompletion z).re + (rieszGammaCorrection 2 2 z).re +
          log (2 * π) := by
    have h := rieszRemainder_one_eq_riemannZetaRieszZeroSide hz
    rw [rieszRemainder_one, riemannZetaRieszZeroSide_def] at h
    simpa only [S, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using congrArg Complex.re h
  have hyr := one_le_mul_of_one_le_of_one_le hy hr
  have h₁ := ht (y * r) hyr
  have h₂ := ht (y * r * r) (one_le_mul_of_one_le_of_one_le hyr hr)
  rw [log_mul (mul_pos h₀ hr₀).ne' hr₀.ne'] at h₂
  rw [log_mul h₀.ne' hr₀.ne'] at h₁ h₂
  rw [at_mul (zero_le_one.trans hr), mul_div_cancel₀ _ (by positivity), rieszGammaDrop]
  linear_combination h₂ - (1 + r) * h₁ + r * ht y hy

private theorem prime_sum_eq_zero {y : ℝ} (hy : y ≤ 2) :
    rieszSum (fun n ↦ (Λ n : ℂ)) y = 0 := by
  rw [rieszSum_def]
  refine sum_eq_zero fun n hn ↦ ?_
  obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
  have hn' : n ≤ 2 := hn₂.trans (Nat.floor_le_of_le (by norm_num; exact hy))
  rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
  · simp
  · have he : y = 2 := le_antisymm hy (by simpa using (Nat.le_floor_iff' (by decide)).mp hn₂)
    rw [he]
    norm_num

private noncomputable def loss (r : ℝ) (j : ℕ) : ℝ :=
  rieszGammaDrop 2 2 r (r ^ j) / √(r ^ (j + 1))

private theorem loss_mem {r : ℝ} (hr : 1 ≤ r) (j : ℕ) :
    loss r j ∈ Set.Icc 0 (loss r 0) := by
  have hp := one_le_pow₀ hr (n := j)
  obtain ⟨h₁, h₂⟩ := RieszGammaDrop.mem_Icc (by norm_num : (0 : ℝ) < 2) (by norm_num :
    (0 : ℝ) < 2) hr le_rfl hp
  simp only [loss, pow_zero, zero_add, pow_one]
  refine ⟨div_nonneg h₁ (sqrt_nonneg _), ?_⟩
  refine (div_le_div_of_nonneg_right h₂ (sqrt_nonneg _)).trans ?_
  exact div_le_div_of_nonneg_left (h₁.trans h₂) (sqrt_pos.mpr (zero_lt_one.trans_le hr))
    (sqrt_le_sqrt (le_self_pow₀ hr (by omega)))

/-- When the three arguments are at most two, the possible prime at
the right endpoint has weight zero. -/
private theorem tail_mem {r : ℝ} (hr : 1 ≤ r) {j : ℕ} (hj : r ^ (j + 2) ≤ 2) :
    zetaZeroDifference r (r ^ (j + 1)) + loss r j ∈ Set.Icc 0 (2 * (r - 1) ^ 2) := by
  have h₀ := zero_lt_one.trans_le hr
  have h₁ : r ^ (j + 1) ≤ 2 := (pow_le_pow_right₀ hr (Nat.le_succ _)).trans hj
  have h₂ : r ^ j ≤ 2 := (pow_le_pow_right₀ hr (Nat.le_succ _)).trans h₁
  have he := prime_identity hr (one_le_pow₀ hr (n := j))
  rw [pow_succ] at hj h₁
  rw [pow_succ] at hj
  simp only [prime_sum_eq_zero hj, prime_sum_eq_zero h₁, prime_sum_eq_zero h₂, Complex.zero_re,
    mul_zero, sub_zero, add_zero] at he
  have ht : 0 < r ^ j * r := by positivity
  have hh : zetaZeroDifference r (r ^ (j + 1)) + loss r j =
      √(r ^ j * r) * ((r - 1) * log r) := by
    rw [loss, pow_succ, ← mul_right_inj' (sqrt_pos.mpr ht).ne', mul_add, mul_div_cancel₀ _
      (sqrt_pos.mpr ht).ne', he, ← mul_assoc, mul_self_sqrt ht.le]
    ring
  rw [hh]
  have hs : √(r ^ j * r) ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have h := sub_nonneg.mpr hr
  have hl := log_nonneg hr
  rw [sq]
  exact ⟨by positivity, mul_le_mul hs
    (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h₀) h) (by positivity) (by norm_num)⟩

private theorem sum_loss_nonneg {r : ℝ} (hr : 1 ≤ r) {d : ℕ} (q : ℕ → ℝ)
    (hq : 0 ≤ q 1 + ∑ j ∈ range d, min (q (j + 2)) 0) :
    0 ≤ ∑ j ∈ range (d + 1), q (j + 1) * loss r j := by
  rw [sum_range_succ']
  have h := mul_nonneg hq (loss_mem hr 0).1
  rw [add_mul, Finset.sum_mul, add_comm] at h
  refine h.trans (add_le_add_left (sum_le_sum fun j _ ↦ ?_) _)
  have hu := loss_mem hr (j + 1)
  exact (mul_le_mul_of_nonpos_left hu.2 (min_le_right _ _)).trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hu.1)

private theorem sum_tail_le {r : ℝ} (hr : 1 ≤ r) {d : ℕ} (hpow : r ^ (d + 2) ≤ 2)
    (q : ℕ → ℝ) (hq : 0 ≤ q 1 + ∑ j ∈ range d, min (q (j + 2)) 0) :
    ∑ j ∈ range (d + 1), q (j + 1) * zetaZeroDifference r (r ^ (j + 1)) ≤
      (∑ j ∈ range (d + 1), max (q (j + 1)) 0) * (2 * (r - 1) ^ 2) := by
  refine (le_add_of_nonneg_right (sum_loss_nonneg hr q hq)).trans ?_
  rw [← sum_add_distrib, Finset.sum_mul]
  refine sum_le_sum fun j hj ↦ ?_
  rw [← mul_add]
  have hj' : j ≤ d := Nat.le_of_lt_succ (mem_range.mp hj)
  have ht := tail_mem hr ((pow_le_pow_right₀ hr (Nat.add_le_add_right hj' 2)).trans hpow)
  exact mul_le_mul (le_max_left _ _) ht.2 ht.1 (le_max_right _ _)

/-- For a majorant of degree at most `d + 1`, the constant coefficient carries
the full cost at one. Every other term costs at most twice the square of the
relative step, provided `r ^ (d + 2) ≤ 2` and the first cosine coefficient
dominates the sum of the absolute values of the negative coefficients. -/
theorem abs_sum_le_of_small_ratio (h : RiemannHypothesis) {r x : ℝ} (hr : 1 ≤ r)
    {d : ℕ} (hpow : r ^ (d + 2) ≤ 2) {s : Finset ℕ} {P Q : ℕ → ℝ}
    (hmaj : ∀ θ : ℝ, |∑ j ∈ s, P j * cos (j * θ)| ≤
      ∑ j ∈ range (d + 2), Q j * cos (j * θ))
    (hq : 0 ≤ Q 1 + ∑ j ∈ range d, min (Q (j + 2)) 0) :
    |∑ j ∈ s, P j *
      ((zetaZeroDifference r (x * r ^ j) + zetaZeroDifference r (x / r ^ j)) / 2)| ≤
      Q 0 * zetaZeroDifference r 1 +
        (∑ j ∈ range (d + 1), max (Q (j + 1)) 0) * (2 * (r - 1) ^ 2) := by
  refine (abs_sum_le_of_cosine_majorant h (zero_lt_one.trans_le hr) hmaj).trans ?_
  rw [sum_range_succ', pow_zero, add_comm]
  exact add_le_add_right (sum_tail_le hr hpow Q hq) _

end TauCeti.LFunctions.ZetaZeroDifference
