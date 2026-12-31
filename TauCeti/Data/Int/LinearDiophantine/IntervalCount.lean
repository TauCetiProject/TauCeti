/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Data.Int.CardIntervalMod

/-!
# Solutions of `a₁ n₂ - a₂ n₁ = c` and of `a₂ n₁ ≡ a₁ n₂ (mod p)` in a square

Let `a₁, a₂` be natural numbers and `I = (M, M + N]` an interval of `N` integers. For an integer
`c` and `g = gcd(a₁, a₂)`, the solutions `(n₁, n₂) ∈ I²` of `a₁ n₂ - a₂ n₁ = c` have their `n₂` in
one residue class modulo `a₂ / g`, and `n₂` determines `n₁` when `a₂ ≠ 0`. So there are at most
`N g / a₂ + 1` of them, and by symmetry at most `N g / max(a₁, a₂) + 1`.

If `p = 0` or `(a₁ + a₂) (N - 1) < p`, two solutions of the congruence `a₂ n₁ ≡ a₁ n₂ (mod p)` in
`I²` give the same value of `a₁ n₂ - a₂ n₁`, because the difference of the two values is divisible
by `p` and, for `p ≠ 0`, smaller than `p` in absolute value. So the bound for one level `c` also
bounds the solutions of the congruence. This is the count of Treviño's Lemma 5 for the
multiplicative energy in Burgess's method. Without a bound on `N`, if `gcd(a₁, a₂)` is coprime to
`p`, the levels `a₁ n₂ - a₂ n₁` of the solutions are multiples of `gcd(a₁, a₂) p` in an interval of
length `(a₁ + a₂) (N - 1)`, and the bound for one level times their number bounds the solutions.

For `a₁ = a₂ = a` the congruence says that the additive order `q` of `a` in `ZMod p` divides
`n₁ - n₂`. If `q = 0` or `N ≤ q`, the solutions are exactly the `N` pairs `n₁ = n₂`; this step
holds in any ring. The order condition holds when `0 < a` and `a N ≤ p`, and when `a` is a unit
modulo `p` and `N ≤ p`.

The bounds take values in any linear ordered semifield.

## Main results

* `Int.card_filter_mul_sub_mul_eq_le`, `Int.card_filter_mul_sub_mul_eq_le_max`: at most
  `N gcd(a₁, a₂) / a₂ + 1`, and at most `N gcd(a₁, a₂) / max(a₁, a₂) + 1`, solutions of
  `a₁ n₂ - a₂ n₁ = c` in `I²`.
* `Int.mul_sub_eq_mul_sub_of_cast_mul_eq`: two solutions of the congruence in `I²` satisfy
  `a₂ (n₁ - n₁') = a₁ (n₂ - n₂')` in `ℤ` when `p = 0` or `(a₁ + a₂) (N - 1) < p`.
* `Int.card_filter_mul_eq_mul_le_max`: at most `N gcd(a₁, a₂) / max(a₁, a₂) + 1` solutions of
  `a₂ n₁ ≡ a₁ n₂ (mod p)` in `I²` when `p = 0` or `(a₁ + a₂) (N - 1) < p`.
* `Int.card_filter_mul_eq_mul_le_mul`: at most
  `((a₁ + a₂) (N - 1) / (g p) + 1) (N g / max(a₁, a₂) + 1)` solutions of the congruence in `I²`
  for `g = gcd(a₁, a₂)` coprime to `p`.
* `Int.card_filter_mul_eq_mul_self_of_addOrderOf`: exactly `N` solutions of `a n₁ = a n₂` in
  `I²` for an element `a` of a ring of additive order `0` or at least `N`;
  `Int.card_filter_mul_eq_mul_self`: the case `0 < a` and `a N ≤ p`;
  `Int.card_filter_mul_eq_mul_self_of_isUnit`: the case of a unit `a` and `N ≤ p`.

## References

* E. Treviño, *The Burgess inequality and the least k-th power non-residue*, Int. J. Number
  Theory 11 (2015), Lemma 5.
-/

public section

open Finset

namespace Int

variable {K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Solutions at one level.** If `0 < a₂`, at most `N gcd(a₁, a₂) / a₂ + 1` pairs
`(n₁, n₂) ∈ (M, M + N]²` satisfy `a₁ n₂ - a₂ n₁ = c`: their `n₂` lie in one residue class modulo
`a₂ / gcd(a₁, a₂)` and determine `n₁`. -/
theorem card_filter_mul_sub_mul_eq_le {a₁ a₂ : ℕ} (ha₂ : 0 < a₂) (M : ℤ) (N : ℕ) (c : ℤ) :
    (#{n ∈ Ioc M (M + N) ×ˢ Ioc M (M + N) | a₁ * n.2 - a₂ * n.1 = c} : K) ≤
      N * Nat.gcd a₁ a₂ / a₂ + 1 := by
  set S := {n ∈ Ioc M (M + N) ×ˢ Ioc M (M + N) | (a₁ : ℤ) * n.2 - a₂ * n.1 = c}
  rcases S.eq_empty_or_nonempty with hS | ⟨n₀, hn₀⟩
  · rw [hS, card_empty, Nat.cast_zero]
    positivity
  set g := Nat.gcd a₁ a₂
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ ha₂
  have hb : 0 < a₂ / g := Nat.div_pos (Nat.gcd_le_right _ ha₂) hg
  have hn₀c := (mem_filter.mp hn₀).2
  -- Every solution has `n₂ ≡ n₀₂ (mod a₂ / g)`.
  set T : Finset ℤ := {m ∈ Ico (M + 1) (M + N + 1) | m ≡ n₀.2 [ZMOD ((a₂ / g : ℕ) : ℤ)]}
  have hmaps : Set.MapsTo (fun n : ℤ × ℤ ↦ n.2) S T := by
    intro n hn
    obtain ⟨hnI, hnc⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨?_, ?_⟩
    · simp only [mem_product, mem_Ioc, mem_Ico] at hnI ⊢
      omega
    · -- `a₁ n₂ ≡ a₁ n₀₂ (mod a₂)`; cancel `a₁` and divide the modulus by `gcd(a₂, a₁)`.
      have h : (a₁ : ℤ) * n.2 ≡ a₁ * n₀.2 [ZMOD a₂] :=
        Int.modEq_iff_dvd.mpr ⟨n₀.1 - n.1, by linear_combination hn₀c - hnc⟩
      convert Int.ModEq.cancel_left_div_gcd (by exact_mod_cast ha₂) h using 2
      rw [Int.gcd_natCast_natCast, Nat.gcd_comm, Int.natCast_div]
  -- A solution is determined by its `n₂`.
  have hinj : Set.InjOn (fun n : ℤ × ℤ ↦ n.2) S := by
    intro n hn n' hn' h2
    have hc := (mem_filter.mp hn).2
    have hc' := (mem_filter.mp hn').2
    simp only at h2
    refine Prod.ext (mul_left_cancel₀ (by exact_mod_cast ha₂.ne' : (a₂ : ℤ) ≠ 0) ?_) h2
    linear_combination hc' - hc + (a₁ : ℤ) * h2
  have hcount := Int.card_Ico_filter_modEq_le (r := ((a₂ / g : ℕ) : ℤ)) (by exact_mod_cast hb)
    (a := M + 1) (b := M + N + 1) (by omega) n₀.2
  have hb' : (((a₂ / g : ℕ) : ℤ) : ℚ) = (a₂ : ℚ) / g := by
    rw [Int.cast_natCast, Nat.cast_div (Nat.gcd_dvd_right a₁ a₂) (by exact_mod_cast hg.ne')]
  rw [hb'] at hcount
  have ha₂Q : (0 : ℚ) < a₂ := by exact_mod_cast ha₂
  have hq : (#S : ℚ) ≤ (N * g + a₂) / a₂ :=
    calc (#S : ℚ) ≤ #T := by exact_mod_cast card_le_card_of_injOn _ hmaps hinj
      _ ≤ _ := hcount
      _ = N * g / a₂ + 1 := by
        push_cast
        rw [div_div_eq_mul_div]
        ring
      _ = (N * g + a₂) / a₂ := by rw [add_div, div_self ha₂Q.ne']
  -- Clear the denominator: the bound `#S a₂ ≤ N g + a₂` holds in `ℕ`, so it holds in `K`.
  have hnat : #S * a₂ ≤ N * g + a₂ := by exact_mod_cast (le_div_iff₀ ha₂Q).mp hq
  have ha₂K : (0 : K) < a₂ := by exact_mod_cast ha₂
  calc (#S : K) ≤ (N * g + a₂) / a₂ := (le_div_iff₀ ha₂K).mpr (by exact_mod_cast hnat)
    _ = N * g / a₂ + 1 := by rw [add_div, div_self ha₂K.ne']

/-- The bound of `Int.card_filter_mul_sub_mul_eq_le` with `max(a₁, a₂)` in place of `a₂`. -/
theorem card_filter_mul_sub_mul_eq_le_max {a₁ a₂ : ℕ} (ha : 0 < max a₁ a₂) (M : ℤ) (N : ℕ)
    (c : ℤ) :
    (#{n ∈ Ioc M (M + N) ×ˢ Ioc M (M + N) | a₁ * n.2 - a₂ * n.1 = c} : K) ≤
      N * Nat.gcd a₁ a₂ / max a₁ a₂ + 1 := by
  rcases le_total a₁ a₂ with h₁₂ | h₂₁
  · rw [max_eq_right h₁₂] at ha ⊢
    exact card_filter_mul_sub_mul_eq_le ha M N c
  · -- Swap the two coordinates to exchange the roles of `a₁` and `a₂`.
    rw [max_eq_left h₂₁] at ha ⊢
    rw [Nat.gcd_comm]
    have hswap : #{n ∈ Ioc M (M + N) ×ˢ Ioc M (M + N) | (a₁ : ℤ) * n.2 - a₂ * n.1 = c} =
        #{n ∈ Ioc M (M + N) ×ˢ Ioc M (M + N) | (a₂ : ℤ) * n.2 - a₁ * n.1 = -c} := by
      refine card_bij (fun n _ ↦ n.swap) (fun n hn ↦ ?_) (fun _ _ _ _ h ↦ Prod.swap_injective h)
        fun n hn ↦ ⟨n.swap, ?_, n.swap_swap⟩
      · simp only [mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hn ⊢
        exact ⟨hn.1.symm, by linarith [hn.2]⟩
      · simp only [mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hn ⊢
        exact ⟨hn.1.symm, by linarith [hn.2]⟩
    rw [hswap]
    exact card_filter_mul_sub_mul_eq_le ha M N (-c)

/-- Two pairs `(n₁, n₂)`, `(n₁', n₂')` in `(M, M + N]²` with `a₂ n₁ ≡ a₁ n₂` modulo `p` satisfy
`a₂ (n₁ - n₁') = a₁ (n₂ - n₂')` in `ℤ` when `(a₁ + a₂) (N - 1) < p` or `p = 0`. -/
theorem mul_sub_eq_mul_sub_of_cast_mul_eq {p a₁ a₂ : ℕ} {M : ℤ} {N : ℕ}
    (h : p ≠ 0 → (a₁ + a₂) * (N - 1) < p) {n n' : ℤ × ℤ}
    (hn : n ∈ Ioc M (M + N) ×ˢ Ioc M (M + N)) (hn' : n' ∈ Ioc M (M + N) ×ˢ Ioc M (M + N))
    (h₁ : (a₂ : ZMod p) * n.1 = a₁ * n.2) (h₂ : (a₂ : ZMod p) * n'.1 = a₁ * n'.2) :
    (a₂ : ℤ) * (n.1 - n'.1) = a₁ * (n.2 - n'.2) := by
  -- The difference `d` of the two sides is divisible by `p`. For `p ≠ 0` it is at most
  -- `(a₁ + a₂) (N - 1) < p` in absolute value, so it is zero.
  rw [← sub_eq_zero]
  have hd : (p : ℤ) ∣ (a₂ : ℤ) * (n.1 - n'.1) - a₁ * (n.2 - n'.2) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    linear_combination h₁ - h₂
  rcases eq_or_ne p 0 with rfl | hp
  · simpa using hd
  simp only [mem_product, mem_Ioc] at hn hn'
  have hd₁ : |n.1 - n'.1| ≤ ((N - 1 : ℕ) : ℤ) := abs_sub_le_iff.mpr ⟨by omega, by omega⟩
  have hd₂ : |n.2 - n'.2| ≤ ((N - 1 : ℕ) : ℤ) := abs_sub_le_iff.mpr ⟨by omega, by omega⟩
  have hlt : (((a₁ + a₂) * (N - 1) : ℕ) : ℤ) < p := by exact_mod_cast h hp
  refine Int.eq_zero_of_abs_lt_dvd hd (lt_of_le_of_lt ?_ hlt)
  calc |(a₂ : ℤ) * (n.1 - n'.1) - a₁ * (n.2 - n'.2)|
      ≤ |(a₂ : ℤ) * (n.1 - n'.1)| + |(a₁ : ℤ) * (n.2 - n'.2)| := abs_sub _ _
    _ = a₂ * |n.1 - n'.1| + a₁ * |n.2 - n'.2| := by
      rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
    _ ≤ a₂ * ((N - 1 : ℕ) : ℤ) + a₁ * ((N - 1 : ℕ) : ℤ) := by gcongr
    _ = (((a₁ + a₂) * (N - 1) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_add]
      ring

/-- **Treviño's count for one pair of multipliers.** If `0 < max(a₁, a₂)` and
`(a₁ + a₂) (N - 1) < p` or `p = 0`, at most `N gcd(a₁, a₂) / max(a₁, a₂) + 1` pairs
`(n₁, n₂) ∈ (M, M + N]²` satisfy `a₂ n₁ ≡ a₁ n₂ (mod p)`: all of them have the same value of
`a₁ n₂ - a₂ n₁`. -/
theorem card_filter_mul_eq_mul_le_max {p a₁ a₂ : ℕ} (ha : 0 < max a₁ a₂) (M : ℤ) {N : ℕ}
    (h : p ≠ 0 → (a₁ + a₂) * (N - 1) < p) :
    (#{n ∈ Ioc M (M + N) ×ˢ Ioc M (M + N) | (a₂ : ZMod p) * n.1 = a₁ * n.2} : K) ≤
      N * Nat.gcd a₁ a₂ / max a₁ a₂ + 1 := by
  set S := {n ∈ Ioc M (M + N) ×ˢ Ioc M (M + N) | (a₂ : ZMod p) * n.1 = a₁ * n.2}
  rcases S.eq_empty_or_nonempty with hS | ⟨n₀, hn₀⟩
  · rw [hS, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨hn₀I, hn₀'⟩ := mem_filter.mp hn₀
  refine le_trans (Nat.cast_le.mpr (card_le_card fun n hn ↦ ?_))
    (card_filter_mul_sub_mul_eq_le_max ha M N (a₁ * n₀.2 - a₂ * n₀.1))
  obtain ⟨hnI, hn'⟩ := mem_filter.mp hn
  have key := mul_sub_eq_mul_sub_of_cast_mul_eq h hnI hn₀I hn' hn₀'
  exact mem_filter.mpr ⟨hnI, by linear_combination -key⟩

/-- If `gcd(a₁, a₂)` is coprime to `p` and `a₂ n₁ ≡ a₁ n₂ (mod p)`, then `gcd(a₁, a₂) p` divides
`a₁ n₂ - a₂ n₁`: `gcd(a₁, a₂)` divides `a₁` and `a₂`, and `p` divides the difference by the
congruence. -/
private theorem gcd_mul_dvd_mul_sub_mul_of_cast_mul_eq {p a₁ a₂ : ℕ}
    (hp : (Nat.gcd a₁ a₂).Coprime p) {n : ℤ × ℤ} (h : (a₂ : ZMod p) * n.1 = a₁ * n.2) :
    ((Nat.gcd a₁ a₂ * p : ℕ) : ℤ) ∣ (a₁ : ℤ) * n.2 - a₂ * n.1 := by
  have hg : (Nat.gcd a₁ a₂ : ℤ) ∣ (a₁ : ℤ) * n.2 - a₂ * n.1 :=
    dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)))
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)))
  have hpd : (p : ℤ) ∣ (a₁ : ℤ) * n.2 - a₂ * n.1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    linear_combination -h
  rw [Int.natCast_dvd] at hg hpd ⊢
  exact hp.mul_dvd_of_dvd_of_dvd hg hpd

/-- **Treviño's count for one pair of multipliers, at every level.** If `0 < max(a₁, a₂)` and
`g = gcd(a₁, a₂)` is coprime to `p`, at most
`((a₁ + a₂) (N - 1) / (g p) + 1) (N g / max(a₁, a₂) + 1)` pairs `(n₁, n₂) ∈ (M, M + N]²` satisfy
`a₂ n₁ ≡ a₁ n₂ (mod p)`: the value `a₁ n₂ - a₂ n₁` of such a pair is a multiple of `g p` in an
interval of length `(a₁ + a₂) (N - 1)`, and each value is taken by at most
`N g / max(a₁, a₂) + 1` pairs. Unlike `Int.card_filter_mul_eq_mul_le_max`, this needs no upper
bound on `N`. -/
theorem card_filter_mul_eq_mul_le_mul {p a₁ a₂ : ℕ} (ha : 0 < max a₁ a₂)
    (hp : (Nat.gcd a₁ a₂).Coprime p) (M : ℤ) (N : ℕ) :
    (#{n ∈ Ioc M (M + N) ×ˢ Ioc M (M + N) | (a₂ : ZMod p) * n.1 = a₁ * n.2} : K) ≤
      ((((a₁ + a₂) * (N - 1) : ℕ) : K) / (Nat.gcd a₁ a₂ * p) + 1) *
        (N * Nat.gcd a₁ a₂ / max a₁ a₂ + 1) := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp only [Nat.cast_zero, add_zero, Ioc_self, empty_product, filter_empty, card_empty]
    positivity
  set g := Nat.gcd a₁ a₂
  set S := {n ∈ Ioc M (M + N) ×ˢ Ioc M (M + N) | (a₂ : ZMod p) * n.1 = a₁ * n.2}
  -- The levels: the multiples of `g p` between the extreme values of `a₁ n₂ - a₂ n₁`.
  set L : Finset ℤ := {c ∈ Icc ((a₁ : ℤ) * (M + 1) - a₂ * (M + N)) (a₁ * (M + N) - a₂ * (M + 1)) |
    ((g * p : ℕ) : ℤ) ∣ c}
  have hmaps : Set.MapsTo (fun n : ℤ × ℤ ↦ (a₁ : ℤ) * n.2 - a₂ * n.1) S L := by
    intro n hn
    obtain ⟨hnI, hn'⟩ := mem_filter.mp hn
    simp only [mem_product, mem_Ioc] at hnI
    have ha₁ : (0 : ℤ) ≤ a₁ := Nat.cast_nonneg _
    have ha₂ : (0 : ℤ) ≤ a₂ := Nat.cast_nonneg _
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hnI.2.1) ha₁,
        mul_le_mul_of_nonneg_left hnI.1.2 ha₂]
    · nlinarith [mul_le_mul_of_nonneg_left hnI.2.2 ha₁,
        mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hnI.1.1) ha₂]
    · exact gcd_mul_dvd_mul_sub_mul_of_cast_mul_eq hp hn'
  have hL : (#L : K) ≤ (((a₁ + a₂) * (N - 1) : ℕ) : K) / (g * p) + 1 := by
    have hlen : ((a₁ : ℤ) * (M + N) - a₂ * (M + 1) - (a₁ * (M + 1) - a₂ * (M + N))).toNat =
        (a₁ + a₂) * (N - 1) := by
      have : (a₁ : ℤ) * (M + N) - a₂ * (M + 1) - (a₁ * (M + 1) - a₂ * (M + N)) =
          (((a₁ + a₂) * (N - 1) : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub hN]
        ring
      rw [this, Int.toNat_natCast]
    have h := Int.card_Icc_filter_dvd_le ((a₁ : ℤ) * (M + 1) - a₂ * (M + N))
      (a₁ * (M + N) - a₂ * (M + 1)) (g * p)
    rw [hlen] at h
    calc (#L : K) ≤ (((a₁ + a₂) * (N - 1) / (g * p) : ℕ) : K) + 1 := by exact_mod_cast h
      _ ≤ _ := by
        gcongr
        exact_mod_cast Nat.cast_div_le
  calc (#S : K) = ∑ c ∈ L, (#{n ∈ S | (a₁ : ℤ) * n.2 - a₂ * n.1 = c} : K) := by
        rw [card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    _ ≤ ∑ _c ∈ L, (N * g / max a₁ a₂ + 1 : K) := by
        refine sum_le_sum fun c _ ↦ le_trans ?_ (card_filter_mul_sub_mul_eq_le_max ha M N c)
        refine Nat.cast_le.mpr (card_le_card fun n hn ↦ ?_)
        simp only [S, mem_filter] at hn ⊢
        exact ⟨hn.1.1, hn.2⟩
    _ = #L * (N * g / max a₁ a₂ + 1) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

/-- If the additive order of an element `a` of a ring `R` is `0` or at least `N`, the pairs
`(n₁, n₂) ∈ (M, M + N]²` with `a n₁ = a n₂` in `R` are the `N` pairs with `n₁ = n₂`. -/
theorem card_filter_mul_eq_mul_self_of_addOrderOf {R : Type*} [Ring R] [DecidableEq R] (a : R)
    (M : ℤ) {N : ℕ}
    (h : addOrderOf a = 0 ∨ N ≤ addOrderOf a) :
    #{n ∈ Ioc M (M + N) ×ˢ Ioc M (M + N) | a * n.1 = a * n.2} = N := by
  have hdiag : {n ∈ Ioc M (M + N) ×ˢ Ioc M (M + N) | a * n.1 = a * n.2} =
      (Ioc M (M + N)).diag := by
    ext ⟨n₁, n₂⟩
    simp only [mem_filter, mem_diag, mem_product]
    refine ⟨fun ⟨⟨hn₁, hn₂⟩, hn⟩ ↦ ⟨hn₁, ?_⟩, fun ⟨hn₁, h₁₂⟩ ↦ ⟨⟨hn₁, h₁₂ ▸ hn₁⟩, by rw [h₁₂]⟩⟩
    -- `a n₁ = a n₂` says that the additive order of `a` divides `n₁ - n₂`, and `|n₁ - n₂| < N`.
    have hq : (addOrderOf a : ℤ) ∣ n₁ - n₂ := by
      rw [addOrderOf_dvd_iff_zsmul_eq_zero, zsmul_eq_mul, Int.cast_sub, sub_mul, sub_eq_zero,
        (Int.cast_commute n₁ a).eq, (Int.cast_commute n₂ a).eq]
      exact hn
    rcases h with h | h
    · rwa [h, Nat.cast_zero, zero_dvd_iff, sub_eq_zero] at hq
    · have hI₁ := mem_Ioc.mp hn₁
      have hI₂ := mem_Ioc.mp hn₂
      exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hq (abs_sub_lt_iff.mpr ⟨by omega, by omega⟩))
  rw [hdiag, diag_card, Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast]

/-- For `0 < a` and `a N ≤ p`, the pairs `(n₁, n₂) ∈ (M, M + N]²` with `a n₁ ≡ a n₂ (mod p)`
are the `N` pairs with `n₁ = n₂`. -/
theorem card_filter_mul_eq_mul_self {p a : ℕ} (ha : 0 < a) (M : ℤ) {N : ℕ} (h : a * N ≤ p) :
    #{n ∈ Ioc M (M + N) ×ˢ Ioc M (M + N) | (a : ZMod p) * n.1 = a * n.2} = N := by
  refine card_filter_mul_eq_mul_self_of_addOrderOf _ M (Or.inr ?_)
  rcases eq_or_ne p 0 with rfl | hp
  · -- For `p = 0` the hypothesis `a N ≤ p` gives `N = 0`.
    rw [(Nat.mul_eq_zero.mp (Nat.le_zero.mp h)).resolve_left ha.ne']
    exact Nat.zero_le _
  -- The additive order of `a` is `p / gcd(p, a) ≥ p / a ≥ N`.
  rw [ZMod.addOrderOf_coe a hp, Nat.le_div_iff_mul_le (Nat.gcd_pos_of_pos_right p ha)]
  exact (Nat.mul_le_mul_left N (Nat.gcd_le_right p ha)).trans (by rwa [Nat.mul_comm])

/-- For a unit `a` of `ZMod p` and `N ≤ p`, the pairs `(n₁, n₂) ∈ (M, M + N]²` with
`a n₁ = a n₂` in `ZMod p` are the `N` pairs with `n₁ = n₂`. -/
theorem card_filter_mul_eq_mul_self_of_isUnit {p : ℕ} {a : ZMod p} (ha : IsUnit a) (M : ℤ)
    {N : ℕ} (h : N ≤ p) :
    #{n ∈ Ioc M (M + N) ×ˢ Ioc M (M + N) | a * n.1 = a * n.2} = N := by
  -- Multiplication by the unit `a` is injective, so `a` has the additive order `p` of `1`.
  have hord := addOrderOf_injective (AddMonoidHom.mulLeft a) ha.mul_right_injective 1
  simp only [AddMonoidHom.coe_mulLeft, mul_one, ZMod.addOrderOf_one] at hord
  exact card_filter_mul_eq_mul_self_of_addOrderOf a M (Or.inr (h.trans hord.ge))

end Int
