/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.NumberTheory.Burgess.MultiplicativeEnergy
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Data.Int.LinearDiophantine.IntervalCount
import TauCeti.Data.Nat.SumDivMax

/-!
# Treviño's bounds for the multiplicative energy with all multipliers up to `A`

Let `p` be a modulus, `A ≥ 1` and `N` natural numbers, `M` an integer, and let every integer in
`[1, A]` be a unit modulo `p` (for a prime `p`, this holds when `A < p`). For `x ∈ ZMod p` let
`v(x)` be the number of pairs `(a, n)` with `1 ≤ a ≤ A`, `M < n ≤ M + N` and `n ≡ a x (mod p)`,
and let `V₂ = ∑_x v(x)²` be the multiplicative energy `TauCeti.burgessEnergy`. This file proves
Treviño's two bounds for `V₂` used in his explicit Burgess inequalities:

* if `7 A ≤ N ≤ p`, then `V₂ ≤ 2 A N (A N / p + log (1.85 A))`;
* if `7 A ≤ N` and `2 A N ≤ p`, then `V₂ ≤ 2 A N log (1.85 A)`.

Treviño states the first for `28 ≤ A < N / 12` and `N < p`, and the second for `A ≥ 30`,
`N > 7 A` and `2 A N < p`; both sets of hypotheses imply the ones used here.

The energy counts the quadruples with `a₂ n₁ ≡ a₁ n₂ (mod p)`. The pairs `a₁ = a₂` contribute
`A N`. For `a₁ ≠ a₂` with `g = gcd(a₁, a₂)`, each value of `a₁ n₂ - a₂ n₁` is taken by at most
`N g / max(a₁, a₂) + 1` pairs `(n₁, n₂)`, and the values that occur are multiples of `g p`
(`Int.card_filter_mul_eq_mul_le_mul`); when `2 A N ≤ p` only one value occurs
(`TauCeti.burgessEnergy_le`). Two sums over the ordered pairs of distinct `a₁, a₂ ∈ [1, A]` remain:

* `∑ (a₁ + a₂) / max(a₁, a₂) = 3 A (A - 1) / 2` (`Nat.sum_sum_Icc_filter_ne_add_div_max_eq`), which
  gives the main term `2 A² N² / p`;
* `∑ gcd(a₁, a₂) / max(a₁, a₂) ≤ 2 A log A` (`Nat.sum_sum_Icc_filter_ne_gcd_div_max_le`): by
  Pillai's identity `∑_{a ≤ b} gcd(a, b) = b Φ(b)` with `Φ(b) = ∑_{d ∣ b} φ(d) / d ≤ τ(b)`, the
  sum is at most `2 ∑_{b ≤ A} (τ(b) - 1)`, and `∑_{b ≤ A} τ(b) ≤ A (1 + log A)`.

The remaining terms `A N + A²` are at most `2 log 1.85 · A N`, because `7 A ≤ N` and
`2 log 1.85 > 8 / 7`.

## Main results

* `TauCeti.burgessEnergy_Icc_le_mul_div_add_log`: Treviño's bound
  `V₂ ≤ 2 A N (A N / p + log (1.85 A))` for `7 A ≤ N ≤ p`;
  `TauCeti.burgessEnergy_Icc_le_mul_div_add_log_of_prime` is the case of a prime modulus.
* `TauCeti.burgessEnergy_Icc_le_mul_log`: Treviño's bound `V₂ ≤ 2 A N log (1.85 A)` for `7 A ≤ N`
  and `2 A N ≤ p`; `TauCeti.burgessEnergy_Icc_le_mul_log_of_prime` is the case of a prime
  modulus.

## References

* E. Treviño, *The Burgess inequality and the least k-th power non-residue*, Int. J. Number
  Theory 11 (2015), Lemmas 1 and 6.
-/

public section

open Finset

namespace TauCeti

variable {p : ℕ}

/-- `8 / 7 < 2 log 1.85`, since `log 1.85 = log 2 - log (40 / 37) ≥ log 2 - 3 / 37`. -/
private theorem eight_div_seven_lt_two_mul_log : (8 / 7 : ℝ) < 2 * Real.log 1.85 := by
  have h2 := Real.log_two_gt_d9
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 40 / 37)
  have hsplit : Real.log 1.85 = Real.log 2 - Real.log (40 / 37) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  linarith

/-- For `7 A ≤ N`, the terms `A N + A²` of the energy bounds are at most
`2 A N log 1.85`. -/
private theorem mul_add_mul_le_two_mul_log {A N : ℝ} (hA : 0 ≤ A) (hAN : 7 * A ≤ N) :
    A * N + A * A ≤ 2 * A * N * Real.log 1.85 := by
  have h := eight_div_seven_lt_two_mul_log
  have hAN' : 0 ≤ A * N := mul_nonneg hA (by linarith)
  nlinarith

/-- A constant `c ≥ 0` sums to at most `A² c` over the ordered pairs of distinct
`a₁, a₂ ∈ [1, A]`. -/
private theorem sum_sum_Icc_filter_ne_const_le (A : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ a₁ ∈ Icc 1 A, ∑ a₂ ∈ Icc 1 A with a₂ ≠ a₁, c ≤ A * A * c := by
  calc ∑ a₁ ∈ Icc 1 A, ∑ a₂ ∈ Icc 1 A with a₂ ≠ a₁, c
      ≤ ∑ _a₁ ∈ Icc 1 A, A * c := by
        refine sum_le_sum fun a₁ _ ↦ ?_
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hc
        exact_mod_cast (card_filter_le _ _).trans (by rw [Nat.card_Icc, add_tsub_cancel_right])
    _ = A * A * c := by
        rw [sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_assoc]

/-- **Treviño's energy bound for `2 A N ≤ p`.** Let every integer in `[1, A]` be a unit modulo
`p`, and let `v(x)` be the number of pairs `(a, n)` with `1 ≤ a ≤ A`, `M < n ≤ M + N` and
`n ≡ a x (mod p)`. If `7 A ≤ N` and `2 A N ≤ p`, then `∑_x v(x)² ≤ 2 A N log (1.85 A)`. -/
theorem burgessEnergy_Icc_le_mul_log [NeZero p] {A N : ℕ}
    (hu : ∀ a ∈ Icc 1 A, IsUnit (a : ZMod p)) (M : ℤ) (hAN : 7 * A ≤ N) (h : 2 * A * N ≤ p) :
    (burgessEnergy p (Icc 1 A) (Ioc M (M + N)) : ℝ) ≤ 2 * A * N * Real.log (1.85 * A) := by
  rcases A.eq_zero_or_pos with rfl | hA
  · simp
  have hAN' : 7 * (A : ℝ) ≤ N := by exact_mod_cast hAN
  have hE := burgessEnergy_le (K := ℝ) (Icc 1 A) (fun a ha ↦ mem_Icc.mp ha) hu M N h
  rw [Nat.card_Icc, add_tsub_cancel_right] at hE
  have hsum : ∑ a₁ ∈ Icc 1 A, ∑ a₂ ∈ Icc 1 A with a₂ ≠ a₁,
      ((N * Nat.gcd a₁ a₂ / max a₁ a₂ : ℝ) + 1) ≤ N * (2 * A * Real.log A) + A * A := by
    simp only [sum_add_distrib, mul_div_assoc, ← mul_sum]
    gcongr
    · exact Nat.sum_sum_Icc_filter_ne_gcd_div_max_le A
    · simpa using sum_sum_Icc_filter_ne_const_le A zero_le_one
  rw [Real.log_mul (by norm_num) (by positivity)]
  nlinarith [mul_add_mul_le_two_mul_log (by positivity : (0 : ℝ) ≤ A) hAN']

/-- **Treviño's energy bound for `2 A N ≤ p` and a prime modulus.** Let `p` be prime and let
`v(x)` be the number of pairs `(a, n)` with `1 ≤ a ≤ A`, `M < n ≤ M + N` and `n ≡ a x (mod p)`.
If `7 A ≤ N` and `2 A N ≤ p`, then `∑_x v(x)² ≤ 2 A N log (1.85 A)`. -/
theorem burgessEnergy_Icc_le_mul_log_of_prime [Fact p.Prime] {A N : ℕ} (M : ℤ)
    (hAN : 7 * A ≤ N) (h : 2 * A * N ≤ p) :
    (burgessEnergy p (Icc 1 A) (Ioc M (M + N)) : ℝ) ≤ 2 * A * N * Real.log (1.85 * A) := by
  refine burgessEnergy_Icc_le_mul_log (fun a ha ↦ ?_) M hAN h
  -- Every multiplier satisfies `0 < a ≤ A < 2 A N ≤ p`.
  obtain ⟨ha1, haA⟩ := mem_Icc.mp ha
  rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
  refine Nat.not_dvd_of_pos_of_lt ha1 ?_
  nlinarith

/-- The bound for one pair of multipliers `a₁, a₂ ∈ [1, A]` in Treviño's energy bound for
`N ≤ p`: at most `(a₁ + a₂) (N - 1) / (g p) + 1` values of `a₁ n₂ - a₂ n₁`, with
`g = gcd(a₁, a₂)`, each taken by at most `N g / max(a₁, a₂) + 1` pairs `(n₁, n₂)`, so at most
`(a₁ + a₂) / max(a₁, a₂) · N (N - 1) / p + 2 A (N - 1) / p + N g / max(a₁, a₂) + 1` pairs
`(n₁, n₂) ∈ (M, M + N]²` satisfy `a₂ n₁ ≡ a₁ n₂ (mod p)`. -/
private theorem card_filter_mul_eq_mul_le_of_mem_Icc {A N : ℕ}
    (hu : ∀ a ∈ Icc 1 A, IsUnit (a : ZMod p)) (M : ℤ) (hN1 : 1 ≤ N) {a₁ a₂ : ℕ}
    (ha₁ : a₁ ∈ Icc 1 A) (ha₂ : a₂ ∈ Icc 1 A) :
    (#{n ∈ Ioc M (M + N) ×ˢ Ioc M (M + N) | (a₂ : ZMod p) * n.1 = a₁ * n.2} : ℝ) ≤
      (a₁ + a₂ : ℝ) / max a₁ a₂ * (N * (N - 1) / p) + 2 * A * (N - 1) / p +
        N * (Nat.gcd a₁ a₂ / max a₁ a₂) + 1 := by
  obtain ⟨ha₁1, ha₁A⟩ := mem_Icc.mp ha₁
  obtain ⟨ha₂1, ha₂A⟩ := mem_Icc.mp ha₂
  -- `gcd(a₁, a₂)` divides the unit `a₁`, so it is coprime to `p`.
  have hcop : (Nat.gcd a₁ a₂).Coprime p :=
    ((ZMod.isUnit_iff_coprime a₁ p).mp (hu a₁ ha₁)).coprime_dvd_left (Nat.gcd_dvd_left _ _)
  refine (Int.card_filter_mul_eq_mul_le_mul (lt_max_of_lt_left ha₁1) hcop M N).trans ?_
  have hg : (1 : ℝ) ≤ Nat.gcd a₁ a₂ := by exact_mod_cast Nat.gcd_pos_of_pos_left _ ha₁1
  have hx : (((a₁ + a₂) * (N - 1) : ℕ) : ℝ) = (a₁ + a₂) * (N - 1) := by
    push_cast [Nat.cast_sub hN1]
    ring
  have hxA : ((a₁ : ℝ) + a₂) * (N - 1) ≤ 2 * A * (N - 1) := by
    have h₁ : (a₁ : ℝ) ≤ A := by exact_mod_cast ha₁A
    have h₂ : (a₂ : ℝ) ≤ A := by exact_mod_cast ha₂A
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    nlinarith
  have hx0 : (0 : ℝ) ≤ (a₁ + a₂) * (N - 1) :=
    mul_nonneg (by positivity) (by simpa using (show (1 : ℝ) ≤ N by exact_mod_cast hN1))
  rw [hx]
  set g : ℝ := ((Nat.gcd a₁ a₂ : ℕ) : ℝ)
  set m : ℝ := ((max a₁ a₂ : ℕ) : ℝ)
  -- For `p = 0` every term with `p` in a denominator vanishes.
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [Nat.cast_zero, mul_zero, div_zero, zero_add, one_mul, add_zero]
    exact le_of_eq (by ring)
  replace hp : (0 : ℝ) < p := by exact_mod_cast hp
  -- Divide by `g p` only in the term `(a₁ + a₂) (N - 1) / (g p) ≤ 2 A (N - 1) / p`.
  have hle : ((a₁ : ℝ) + a₂) * (N - 1) / (g * p) ≤ 2 * A * (N - 1) / p :=
    (div_le_div_of_nonneg_left hx0 hp (le_mul_of_one_le_left hp.le hg)).trans
      (div_le_div_of_nonneg_right hxA hp.le)
  have heq : ((a₁ : ℝ) + a₂) * (N - 1) / (g * p) * (N * g / m) =
      (a₁ + a₂) / m * (N * (N - 1) / p) := by
    field_simp
  calc (((a₁ : ℝ) + a₂) * (N - 1) / (g * p) + 1) * (N * g / m + 1)
      = ((a₁ : ℝ) + a₂) * (N - 1) / (g * p) * (N * g / m) +
          ((a₁ : ℝ) + a₂) * (N - 1) / (g * p) + N * (g / m) + 1 := by ring
    _ ≤ _ := by rw [heq]; linarith

/-- The main terms of Treviño's energy bound for `N ≤ p`: if `1 ≤ A`, `4 A ≤ N` and `P > 0`, then
`3 A (A - 1) / 2 · N (N - 1) / P + A² · 2 A (N - 1) / P ≤ 2 A N · A N / P`. -/
private theorem main_terms_le {A N P : ℝ} (hA : 1 ≤ A) (hAN : 4 * A ≤ N) (hP : 0 < P) :
    3 * A * (A - 1) / 2 * (N * (N - 1) / P) + A * A * (2 * A * (N - 1) / P) ≤
      2 * A * N * (A * N / P) := by
  have hAA : A * (A - 1) ≤ A * A := by nlinarith
  have hNN : N * (N - 1) ≤ N * N := by nlinarith
  have h₁ : A * (A - 1) * (N * (N - 1)) ≤ A * A * (N * N) :=
    mul_le_mul hAA hNN (mul_nonneg (by linarith) (by linarith)) (by positivity)
  have h₂ : A * A * (2 * A * (N - 1)) ≤ A * A * (N / 2 * N) := by
    have h4 : 2 * A * (N - 1) ≤ N / 2 * N := by nlinarith
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  calc 3 * A * (A - 1) / 2 * (N * (N - 1) / P) + A * A * (2 * A * (N - 1) / P)
      = (3 / 2 * (A * (A - 1) * (N * (N - 1))) + A * A * (2 * A * (N - 1))) / P := by ring
    _ ≤ (3 / 2 * (A * A * (N * N)) + A * A * (N / 2 * N)) / P := by gcongr
    _ = 2 * A * N * (A * N / P) := by ring

/-- **Treviño's energy bound for `N ≤ p`.** Let every integer in `[1, A]` be a unit modulo `p`,
and let `v(x)` be the number of pairs `(a, n)` with `1 ≤ a ≤ A`, `M < n ≤ M + N` and
`n ≡ a x (mod p)`. If `7 A ≤ N ≤ p`, then `∑_x v(x)² ≤ 2 A N (A N / p + log (1.85 A))`. -/
theorem burgessEnergy_Icc_le_mul_div_add_log [NeZero p] {A N : ℕ}
    (hu : ∀ a ∈ Icc 1 A, IsUnit (a : ZMod p)) (M : ℤ) (hAN : 7 * A ≤ N) (hN : N ≤ p) :
    (burgessEnergy p (Icc 1 A) (Ioc M (M + N)) : ℝ) ≤
      2 * A * N * (A * N / p + Real.log (1.85 * A)) := by
  rcases A.eq_zero_or_pos with rfl | hA
  · simp
  have hN1 : 1 ≤ N := by omega
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hAN' : 7 * (A : ℝ) ≤ N := by exact_mod_cast hAN
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  -- The energy is the diagonal `A N` plus the solutions of `a₂ n₁ ≡ a₁ n₂` for `a₁ ≠ a₂`.
  have hE : (burgessEnergy p (Icc 1 A) (Ioc M (M + N)) : ℝ) = A * N +
      ∑ a₁ ∈ Icc 1 A, ∑ a₂ ∈ Icc 1 A with a₂ ≠ a₁,
        (#{n ∈ Ioc M (M + N) ×ˢ Ioc M (M + N) | (a₂ : ZMod p) * n.1 = a₁ * n.2} : ℝ) := by
    rw [burgessEnergy_Ioc_eq_card_mul_add_sum_sum (Icc 1 A) hu M hN, Nat.card_Icc,
      add_tsub_cancel_right]
    norm_cast
  -- Sum the bound for one pair over the pairs `a₁ ≠ a₂`.
  have hsum : ∑ a₁ ∈ Icc 1 A, ∑ a₂ ∈ Icc 1 A with a₂ ≠ a₁,
      (#{n ∈ Ioc M (M + N) ×ˢ Ioc M (M + N) | (a₂ : ZMod p) * n.1 = a₁ * n.2} : ℝ) ≤
        3 * A * (A - 1) / 2 * (N * (N - 1) / p) + A * A * (2 * A * (N - 1) / p) +
          N * (2 * A * Real.log A) + A * A := by
    calc _ ≤ ∑ a₁ ∈ Icc 1 A, ∑ a₂ ∈ Icc 1 A with a₂ ≠ a₁,
          ((a₁ + a₂ : ℝ) / max a₁ a₂ * (N * (N - 1) / p) + 2 * A * (N - 1) / p +
            N * (Nat.gcd a₁ a₂ / max a₁ a₂) + 1) :=
          sum_le_sum fun a₁ ha₁ ↦ sum_le_sum fun a₂ ha₂ ↦
            card_filter_mul_eq_mul_le_of_mem_Icc hu M hN1 ha₁ (mem_filter.mp ha₂).1
      _ = (∑ a₁ ∈ Icc 1 A, ∑ a₂ ∈ Icc 1 A with a₂ ≠ a₁, (a₁ + a₂ : ℝ) / max a₁ a₂) *
            (N * (N - 1) / p) +
          ∑ a₁ ∈ Icc 1 A, ∑ a₂ ∈ Icc 1 A with a₂ ≠ a₁, (2 * A * (N - 1) / p : ℝ) +
          N * ∑ a₁ ∈ Icc 1 A, ∑ a₂ ∈ Icc 1 A with a₂ ≠ a₁,
            (Nat.gcd a₁ a₂ : ℝ) / max a₁ a₂ +
          ∑ a₁ ∈ Icc 1 A, ∑ a₂ ∈ Icc 1 A with a₂ ≠ a₁, (1 : ℝ) := by
        simp only [sum_add_distrib, ← sum_mul, ← mul_sum]
      _ ≤ _ := by
        rw [Nat.sum_sum_Icc_filter_ne_add_div_max_eq]
        have hc : (0 : ℝ) ≤ 2 * A * (N - 1) / p := by
          have : (0 : ℝ) ≤ N - 1 := by linarith
          positivity
        have h₁ := sum_sum_Icc_filter_ne_const_le A hc
        have h₂ := sum_sum_Icc_filter_ne_const_le A zero_le_one
        have h₃ := mul_le_mul_of_nonneg_left (Nat.sum_sum_Icc_filter_ne_gcd_div_max_le A)
          (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
        linarith
  have hmain := main_terms_le (N := N) hA' (by linarith) hp
  rw [hE, Real.log_mul (by norm_num) (by positivity)]
  nlinarith [mul_add_mul_le_two_mul_log (by positivity : (0 : ℝ) ≤ A) hAN']

/-- **Treviño's energy bound for `N ≤ p` and a prime modulus.** Let `p` be prime and let `v(x)`
be the number of pairs `(a, n)` with `1 ≤ a ≤ A`, `M < n ≤ M + N` and `n ≡ a x (mod p)`. If
`7 A ≤ N ≤ p`, then `∑_x v(x)² ≤ 2 A N (A N / p + log (1.85 A))`. -/
theorem burgessEnergy_Icc_le_mul_div_add_log_of_prime [Fact p.Prime] {A N : ℕ} (M : ℤ)
    (hAN : 7 * A ≤ N) (hN : N ≤ p) :
    (burgessEnergy p (Icc 1 A) (Ioc M (M + N)) : ℝ) ≤
      2 * A * N * (A * N / p + Real.log (1.85 * A)) := by
  refine burgessEnergy_Icc_le_mul_div_add_log (fun a ha ↦ ?_) M hAN hN
  -- Every multiplier satisfies `0 < a ≤ A < 7 A ≤ p`.
  obtain ⟨ha1, haA⟩ := mem_Icc.mp ha
  rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt ha1 (by omega)

end TauCeti
