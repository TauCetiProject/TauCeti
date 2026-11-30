/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.ModEq
import TauCeti.Combinatorics.Additive.NoRelation

/-!
# Quantitative modular Behrend sets

Choose the side length in Behrend's digit construction to obtain many exponents avoiding
weighted means modulo a prescribed order. The estimate controls the loss of cardinality when
these exponents are used to select points in a cyclic orbit. For `1 ≤ L`, `L^n ≤ W`, and
`W ≤ o`, the box with side `H` and base `L * H` fits below `o` if `H^n ≤ o / W`;
the inequality `o / W < (2H)^n` bounds the rounding loss.

The size estimate follows the parameter choice in `New.Parameters.exists_isSparse`,
`grh/src/New/Reduction/Data/Existence.lean` in lsernau/grh-lean (`72fead1`), rounding the side
length to a power of two using `exists_dyadic_digit_bound`.
Source: https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open scoped Finset

namespace TauCeti

/-- When the unit box of digit base `B` fits modulo `o`, choose a positive dyadic side
length `H` that still fits and does not exceed `W`. In the bounded range `W ≤ o`,
`exists_nat_pow_near` brackets `o / W` between `H ^ n` and `(2 * H) ^ n`;
for `o < W`, the unit box already gives the required coverage. -/
theorem exists_dyadic_digit_bound {n B o : ℕ} {W : ℝ} (hn : 0 < n)
    (hW : 1 ≤ W) (hmod : B ^ n ≤ o) (ho : (o : ℝ) ≤ W ^ (n + 1))
    (hbase : (B : ℝ) ^ n ≤ W) :
    ∃ H : ℕ, 0 < H ∧ (B * H) ^ n ≤ o ∧ (H : ℝ) ≤ W ∧
      (o : ℝ) < W * (2 * H) ^ n ∧ ∃ k : ℕ, H = 2 ^ k := by
  by_cases hWo : W ≤ o
  · have hW₀ : 0 < W := zero_lt_one.trans_le hW
    obtain ⟨k, hlo, hhi⟩ := exists_nat_pow_near ((one_le_div hW₀).mpr hWo)
      (one_lt_pow₀ (one_lt_two : (1 : ℝ) < 2) hn.ne')
    rw [pow_right_comm] at hlo
    have h2 : ((2 : ℝ) ^ n) ^ (k + 1) = (2 * 2 ^ k) ^ n := by ring
    have hhi' : (o : ℝ) < W * (2 * 2 ^ k) ^ n := by
      calc
        (o : ℝ) < ((2 : ℝ) ^ n) ^ (k + 1) * W := (div_lt_iff₀ hW₀).mp hhi
        _ = W * (2 * 2 ^ k) ^ n := by rw [h2, mul_comm ((2 * 2 ^ k) ^ n) W]
    let H : ℕ := 2 ^ k
    have hpow : (H : ℝ) ^ n ≤ o / W := by
      simpa only [H, Nat.cast_pow, Nat.cast_ofNat] using hlo
    refine ⟨H, Nat.two_pow_pos k, ?_, ?_, ?_, k, rfl⟩
    · have hfit : ((B : ℝ) * H) ^ n ≤ o := by
        rw [mul_pow]
        exact (mul_le_mul hbase hpow (by positivity) hW₀.le).trans_eq
          (mul_div_cancel₀ _ hW₀.ne')
      exact_mod_cast hfit
    · apply le_of_pow_le_pow_left₀ hn.ne' hW₀.le
      rw [le_div_iff₀ hW₀] at hpow
      exact le_of_mul_le_mul_right (hpow.trans (by simpa only [pow_succ] using ho)) hW₀
    · simpa only [H, Nat.cast_pow, Nat.cast_ofNat] using hhi'
  · refine ⟨1, Nat.one_pos, by simpa only [mul_one] using hmod, by exact_mod_cast hW, ?_, 0, rfl⟩
    simp only [Nat.cast_one, mul_one]
    exact (lt_of_not_ge hWo).trans_le (le_mul_of_one_le_right (zero_le_one.trans hW)
      (one_le_pow₀ (by norm_num)))

/-- A large set of exponents in `[0, o)` avoiding nonconstant mean relations of total weight at
most `L` modulo `o`. Here `n` is the digit dimension, while `W` bounds the size of the weights
raised to `n` and controls the loss of cardinality. -/
theorem exists_large_modular_behrend_set {n L o : ℕ} {W : ℝ} (hn : n ≠ 0)
    (hL : (L : ℝ) ^ n ≤ W) (ho : (o : ℝ) ≤ W ^ (n + 1)) :
    ∃ S : Finset ℕ, (∀ e ∈ S, e < o) ∧ (o : ℝ) ≤ #S * ((n : ℝ) * 2 ^ n * W ^ 3) ∧
      ∀ e₁ ∈ S, ∀ e₂ ∈ S, ∀ e₃ ∈ S, ∀ α α' : ℕ, 0 < α → 0 < α' → α + α' ≤ L →
        (α + α') * e₂ ≡ α * e₁ + α' * e₃ [MOD o] → e₁ = e₂ ∧ e₂ = e₃ := by
  by_cases ho₀ : o = 0
  · exact ⟨∅, by simp, by simp [ho₀], by simp⟩
  have hW₀ : 0 ≤ W := (pow_nonneg (Nat.cast_nonneg _) _).trans hL
  have hW : 1 ≤ W := (one_le_pow_iff_of_nonneg hW₀ (Nat.succ_ne_zero n)).mp
    ((by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ho₀ : (1 : ℝ) ≤ o).trans ho)
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  let B := max 1 L
  have hBW : (B : ℝ) ^ n ≤ W := by
    simpa only [B, Nat.cast_max, Nat.cast_one,
      max_pow_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) (Nat.cast_nonneg L) n, one_pow] using
      max_le hW hL
  by_cases hmod : B ^ n ≤ o
  · obtain ⟨H, hH, hfit, hHW, hcover, _⟩ :=
      exists_dyadic_digit_bound (Nat.pos_of_ne_zero hn) hW hmod ho hBW
    obtain ⟨S, hS, hcard, hmean⟩ := exists_eq_and_eq_of_add_mul_modEq (n := n)
      (H := H) (L := B) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)) hfit
    have hh : (H : ℝ) ^ n ≤ #S * ((n : ℝ) * (H : ℝ) ^ 2) :=
      (div_le_iff₀ (by positivity)).mp (by exact_mod_cast hcard)
    refine ⟨S, hS, ?_, fun e₁ h₁ e₂ h₂ e₃ h₃ α α' hα hα' hαL ↦
      hmean e₁ h₁ e₂ h₂ e₃ h₃ α α' hα hα' (hαL.trans (le_max_right ..))⟩
    calc
      (o : ℝ) ≤ W * (2 * H) ^ n := hcover.le
      _ = (2 : ℝ) ^ n * (H : ℝ) ^ n * W := by rw [mul_pow, mul_comm W]
      _ ≤ (2 : ℝ) ^ n * (#S * ((n : ℝ) * W ^ 2)) * W := by
        gcongr
        exact hh.trans (by gcongr)
      _ = _ := by ring
  · refine ⟨{0}, by simpa using Nat.pos_of_ne_zero ho₀, ?_, ?_⟩
    · simp only [Finset.card_singleton, Nat.cast_one, one_mul]
      have hoB : (o : ℝ) ≤ (B : ℝ) ^ n := by exact_mod_cast (lt_of_not_ge hmod).le
      refine (hoB.trans hBW).trans ?_
      have ht : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      calc
        W = 1 * 1 * W ^ 1 := by simp
        _ ≤ (n : ℝ) * 2 ^ n * W ^ 3 := by gcongr; norm_num
    · simp

end TauCeti
