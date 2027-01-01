/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Group.Unbundled.Abs

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.LucasSequence.Basic

/-!
# The Ramanujan–Nagell theorem

The integer solutions of `x ^ 2 + 7 = 2 ^ n` are `x = ±1, ±3, ±5, ±11, ±181` with
`n = 3, 4, 5, 7, 15` respectively. This was conjectured by Ramanujan and proved by Nagell.

The proof uses the Lucas sequences `U = lucasU 1 2` and `V = lucasV 1 2`, which satisfy
`V m ^ 2 + 7 * U m ^ 2 = 2 ^ (m + 2)`, and only integer recurrences, no quadratic ring:
1. a descent shows that an odd `b` with `a ^ 2 + 7 * b ^ 2 = 2 ^ (k + 2)` and `1 ≤ k` is `± U k`,
   so a solution with `n = m + 2` gives `U m = 1` or `U m = -1`;
2. `U m = 1` only for `m = 1, 2`, working modulo `4` and with `U (2 * i) = U i * V i`;
3. `U m = -1` forces `m ≡ 3, 5, 13 (mod 21)`, working modulo `7`; the congruences
   `U D ≡ 2 * D` and `V D ≡ 2` modulo `7 ^ (k + 2)` for `D = 21 * 7 ^ k * h` then show that each
   of these classes contains only one index `m` with `U m = -1`.

## Main results

* `TauCeti.Diophantine.ramanujan_nagell`: the solutions of `x ^ 2 + 7 = 2 ^ n`.

## References

* T. Nagell, *Losning til oppgave nr 2*, Norsk Mat. Tidsskr. 30 (1948), 62-64.
* T. Nagell, *The Diophantine equation x ^ 2 + 7 = 2 ^ n*, Ark. Mat. 4 (1961), 185-187.
* H. Hasse, *Uber eine diophantische Gleichung von Ramanujan-Nagell und ihre
  Verallgemeinerung*, Nagoya Math. J. 27 (1966), 77-102.

B. S. Banwait, *A formal proof of the Ramanujan-Nagell theorem in Lean 4*, arXiv:2604.09808,
works in the ring of integers of `ℚ(√-7)`. Step 3 (`lucasU_mod_seven`, `lift_pow`, `lift_mul`,
`lucasU_add_ne_neg_one`) transposes Nagell's argument modulo `7` and his `7`-adic argument, as
presented in Banwait's paper, Sections 2.6–2.7, to the integer sequences `U = lucasU 1 2` and
`V = lucasV 1 2`. The descent in step 1 replaces the factorisation in `ℤ[(1 + √-7) / 2]`.
-/

public section

namespace TauCeti.Diophantine

local notation "U" => lucasU (1 : ℤ) 2
local notation "V" => lucasV (1 : ℤ) 2

private lemma sq_lucasV_add (m : ℕ) : V m ^ 2 + 7 * U m ^ 2 = 2 ^ (m + 2) := by
  linear_combination lucasV_sq_sub_mul_lucasU_sq (1 : ℤ) 2 m

private lemma lucasU_step {n : ℕ} {a b c : ℤ} (ha : U n = a) (hb : U (n + 1) = b)
    (hc : b - 2 * a = c) : U (n + 2) = c := by
  rw [lucasU_add_two, ha, hb, ← hc]
  ring

/-- The values of `U` below `21` that are `-1`, and the residues of `U` modulo `7` there. -/
private lemma lucasU_values : U 3 = -1 ∧ U 5 = -1 ∧ U 13 = -1 ∧
    ∀ r < 21, ∀ X : ℤ, 2 * (U r + 1) = 7 * X → r = 3 ∨ r = 5 ∨ r = 13 := by
  have u0 : U 0 = 0 := lucasU_zero 1 2
  have u1 : U 1 = 1 := lucasU_one 1 2
  have u2 : U 2 = 1 := lucasU_step u0 u1 (by norm_num)
  have u3 : U 3 = -1 := lucasU_step u1 u2 (by norm_num)
  have u4 : U 4 = -3 := lucasU_step u2 u3 (by norm_num)
  have u5 : U 5 = -1 := lucasU_step u3 u4 (by norm_num)
  have u6 : U 6 = 5 := lucasU_step u4 u5 (by norm_num)
  have u7 : U 7 = 7 := lucasU_step u5 u6 (by norm_num)
  have u8 : U 8 = -3 := lucasU_step u6 u7 (by norm_num)
  have u9 : U 9 = -17 := lucasU_step u7 u8 (by norm_num)
  have u10 : U 10 = -11 := lucasU_step u8 u9 (by norm_num)
  have u11 : U 11 = 23 := lucasU_step u9 u10 (by norm_num)
  have u12 : U 12 = 45 := lucasU_step u10 u11 (by norm_num)
  have u13 : U 13 = -1 := lucasU_step u11 u12 (by norm_num)
  have u14 : U 14 = -91 := lucasU_step u12 u13 (by norm_num)
  have u15 : U 15 = -89 := lucasU_step u13 u14 (by norm_num)
  have u16 : U 16 = 93 := lucasU_step u14 u15 (by norm_num)
  have u17 : U 17 = 271 := lucasU_step u15 u16 (by norm_num)
  have u18 : U 18 = 85 := lucasU_step u16 u17 (by norm_num)
  have u19 : U 19 = -457 := lucasU_step u17 u18 (by norm_num)
  have u20 : U 20 = -627 := lucasU_step u18 u19 (by norm_num)
  refine ⟨u3, u5, u13, fun r hr X h => ?_⟩
  interval_cases r <;>
    simp only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18,
      u19, u20] at h <;> omega

private lemma lucasU_mod_four (l : ℕ) : U (2 * l + 3) % 4 = 3 ∧ U (2 * l + 4) % 4 = 1 := by
  induction l with
  | zero =>
    have h3 : U 3 = -1 := by rw [lucasU_three]; norm_num
    have h4 : U 4 = -3 := lucasU_step (lucasU_two 1 2) h3 (by norm_num)
    simp only [Nat.mul_zero, Nat.zero_add, h3, h4]
    decide
  | succ l ih =>
    have r1 : U (2 * l + 5) = 1 * U (2 * l + 4) - 2 * U (2 * l + 3) := by
      simpa only [add_assoc, Nat.reduceAdd] using lucasU_add_two (1 : ℤ) 2 (2 * l + 3)
    have r2 : U (2 * l + 6) = 1 * U (2 * l + 5) - 2 * U (2 * l + 4) := by
      simpa only [add_assoc, Nat.reduceAdd] using lucasU_add_two (1 : ℤ) 2 (2 * l + 4)
    rw [show 2 * (l + 1) + 3 = 2 * l + 5 by ring, show 2 * (l + 1) + 4 = 2 * l + 6 by ring]
    omega

/-- One step of the descent, for `4 ∣ a - b`. -/
private lemma descent_step {j : ℕ}
    (ih : ∀ {a b : ℤ}, Odd b → a ^ 2 + 7 * b ^ 2 = 2 ^ (j + 1 + 2) →
      b = U (j + 1) ∨ b = -U (j + 1))
    {a b : ℤ} (hb : Odd b) (h : a ^ 2 + 7 * b ^ 2 = 2 ^ (j + 1 + 1 + 2)) (h4 : 4 ∣ a - b) :
    b = U (j + 1 + 1) ∨ b = -U (j + 1 + 1) := by
  obtain ⟨c, hc⟩ := h4
  have hVU : V (j + 1) - U (j + 1) = -4 * U j := by
    have h2 : U (j + 1 + 1) = 1 * U (j + 1) - 2 * U j := by
      simpa only [add_assoc, Nat.reduceAdd] using lucasU_add_two (1 : ℤ) 2 j
    linear_combination -two_mul_lucasU_succ_eq (1 : ℤ) 2 (j + 1) + 2 * h2
  have e : (c + 2 * b) ^ 2 + 7 * (-c) ^ 2 = 2 ^ (j + 1 + 2) := by
    have h2 : (2 : ℤ) * ((c + 2 * b) ^ 2 + 7 * (-c) ^ 2) = 2 * 2 ^ (j + 1 + 2) := by
      linear_combination h - (a + b + 4 * c) * hc
    exact mul_left_cancel₀ two_ne_zero h2
  have hco : Odd c := by
    rcases Int.even_or_odd c with ⟨d, rfl⟩ | hco
    · exfalso
      obtain ⟨s, rfl⟩ := hb
      have ha : a = 2 * s + 1 + 8 * d := by linarith
      subst ha
      obtain ⟨X, hX⟩ : ∃ X : ℤ, 8 * (2 * X + 1) = 0 :=
        ⟨2 * s ^ 2 + 2 * s + 2 * d * s + d + 4 * d ^ 2 - 2 ^ j, by linear_combination h⟩
      omega
    · exact hco
  have ih' := ih hco.neg e
  have hc2 : c ^ 2 = U (j + 1) ^ 2 := by
    rcases ih' with h' | h'
    · linear_combination (-c + U (j + 1)) * h'
    · linear_combination (-(c + U (j + 1))) * h'
  have hav : c + 2 * b = V (j + 1) ∨ c + 2 * b = -V (j + 1) := by
    apply sq_eq_sq_iff_eq_or_eq_neg.1
    linear_combination e - 7 * hc2 - sq_lucasV_add (j + 1)
  have hs := two_mul_lucasU_succ_eq (1 : ℤ) 2 (j + 1)
  obtain ⟨s, hs'⟩ := hb
  rcases hav with h1 | h1 <;> rcases ih' with h2 | h2
  · left; linarith
  · exfalso; omega
  · exfalso; omega
  · right; linarith

/-- The descent: an odd `b` with `a ^ 2 + 7 * b ^ 2 = 2 ^ (k + 2)` is `± U k`. -/
private lemma descent {k : ℕ} {a b : ℤ} (hb : Odd b)
    (h : a ^ 2 + 7 * b ^ 2 = 2 ^ (k + 2)) : b = U k ∨ b = -U k := by
  induction k generalizing a b with
  | zero =>
    obtain ⟨c, rfl⟩ := hb
    norm_num at h
    rcases le_or_gt 0 c with hc | hc <;> nlinarith [sq_nonneg a]
  | succ k ih =>
    rcases k with _ | j
    · simp only [zero_add, lucasU_one]
      norm_num at h
      have ha := sq_nonneg a
      have hb2 : b ^ 2 ≤ 1 := by omega
      have : b ≤ 1 := by nlinarith
      have : -1 ≤ b := by nlinarith
      obtain ⟨c, rfl⟩ := hb
      omega
    · have ha : Odd a := by
        rcases Int.even_or_odd a with ⟨r, rfl⟩ | ha
        · exfalso
          obtain ⟨s, rfl⟩ := hb
          obtain ⟨X, hX⟩ : ∃ X : ℤ, 2 * X + 1 = 0 :=
            ⟨2 * r ^ 2 + 14 * s ^ 2 + 14 * s + 3 - 8 * 2 ^ j, by linear_combination h⟩
          omega
        · exact ha
      obtain ⟨r, hr⟩ := ha
      obtain ⟨s, hs⟩ := id hb
      rcases (by omega : 4 ∣ a - b ∨ 4 ∣ a - -b) with h4 | h4
      · exact descent_step ih hb h h4
      · rcases descent_step ih hb.neg (by linear_combination h) h4 with h' | h'
        · right; linarith
        · left; linarith

/-- `U m = 1` only for `m = 1, 2`. -/
private lemma eq_of_lucasU_eq_one {m : ℕ} (h : U m = 1) : m = 1 ∨ m = 2 := by
  rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
  · rw [lucasU_two_mul] at h
    have e := sq_lucasV_add i
    have e8 : (8 : ℤ) = 2 ^ (i + 2) := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rw [h1, h2] at e <;> linarith
    rcases i with _ | _ | l
    · norm_num at e8
    · omega
    · have := pow_pos (by norm_num : (0 : ℤ) < 2) l
      have e16 : (2 : ℤ) ^ (l + 1 + 1 + 2) = 16 * 2 ^ l := by ring
      omega
  · rcases i with _ | l
    · omega
    · have := (lucasU_mod_four l).1
      rw [show 2 * (l + 1) + 1 = 2 * l + 3 by ring] at h
      omega

/-- The degree-seven multiplication formulas, cleared of denominators. -/
private lemma lucas_seven (n : ℕ) :
    64 * U (7 * n) = 7 * V n ^ 6 * U n - 245 * V n ^ 4 * U n ^ 3 + 1029 * V n ^ 2 * U n ^ 5 -
      343 * U n ^ 7 ∧
    64 * V (7 * n) = V n ^ 7 - 147 * V n ^ 5 * U n ^ 2 + 1715 * V n ^ 3 * U n ^ 4 -
      2401 * V n * U n ^ 6 := by
  have hn : V n ^ 2 + 7 * U n ^ 2 = 4 * 2 ^ n := by
    linear_combination lucasV_sq_sub_mul_lucasU_sq (1 : ℤ) 2 n
  have hu : U (7 * n) = U n * (-((2 : ℤ) ^ n) ^ 3 + 6 * ((2 : ℤ) ^ n) ^ 2 * V n ^ 2 -
      5 * 2 ^ n * V n ^ 4 + V n ^ 6) := by
    rw [mul_comm 7 n, lucasU_mul]
    congr 1
    simp only [Nat.reduceLeDiff, lucasU_of_two_le, Nat.add_one_sub_one, Std.le_refl, lucasU_one,
      mul_one, tsub_self, lucasU_zero, mul_zero, sub_zero, Nat.reduceSub]
    ring
  have hv : V (7 * n) = -7 * ((2 : ℤ) ^ n) ^ 3 * V n + 14 * ((2 : ℤ) ^ n) ^ 2 * V n ^ 3 -
      7 * 2 ^ n * V n ^ 5 + V n ^ 7 := by
    rw [mul_comm 7 n, lucasV_mul]
    simp only [Nat.reduceLeDiff, lucasV_of_two_le, Nat.add_one_sub_one, Std.le_refl, lucasV_one,
      tsub_self, lucasV_zero, Nat.reduceSub, Int.reduceNeg, neg_mul]
    ring
  constructor
  · linear_combination 64 * hu +
      (-(-16 * U n * ((2 : ℤ) ^ n) ^ 2 + (-28 * U n ^ 3 + 92 * U n * V n ^ 2) * 2 ^ n -
        49 * U n ^ 5 + 154 * U n ^ 3 * V n ^ 2 - 57 * U n * V n ^ 4)) * hn
  · linear_combination 64 * hv +
      (-(-112 * V n * ((2 : ℤ) ^ n) ^ 2 + (-196 * U n ^ 2 * V n + 196 * V n ^ 3) * 2 ^ n -
        343 * U n ^ 4 * V n + 294 * U n ^ 2 * V n ^ 3 - 63 * V n ^ 5)) * hn

private lemma dvd_sevenU {a t s u v X : ℤ} (hu : u = a * (6 + 7 * t)) (hv : v = 2 + 7 * a * s)
    (h : 64 * X = 7 * v ^ 6 * u - 245 * v ^ 4 * u ^ 3 + 1029 * v ^ 2 * u ^ 5 - 343 * u ^ 7) :
    49 * a ∣ 64 * (X - 42 * a) := by
  subst hu hv
  refine ⟨64 * t + a * (6 + 7 * t) * s * ((2 + 7 * a * s) ^ 5 + 2 * (2 + 7 * a * s) ^ 4 +
    4 * (2 + 7 * a * s) ^ 3 + 8 * (2 + 7 * a * s) ^ 2 + 16 * (2 + 7 * a * s) + 32) -
    5 * (2 + 7 * a * s) ^ 4 * a ^ 2 * (6 + 7 * t) ^ 3 +
    21 * (2 + 7 * a * s) ^ 2 * a ^ 4 * (6 + 7 * t) ^ 5 - 7 * a ^ 6 * (6 + 7 * t) ^ 7, ?_⟩
  linear_combination h

private lemma dvd_sevenV {a t s u v X : ℤ} (hu : u = a * (6 + 7 * t)) (hv : v = 2 + 7 * a * s)
    (h : 64 * X = v ^ 7 - 147 * v ^ 5 * u ^ 2 + 1715 * v ^ 3 * u ^ 4 - 2401 * v * u ^ 6) :
    49 * a ∣ 64 * (X - 2) := by
  subst hu hv
  refine ⟨64 * s + a * s ^ 2 * (672 + 560 * (7 * a * s) + 280 * (7 * a * s) ^ 2 +
    84 * (7 * a * s) ^ 3 + 14 * (7 * a * s) ^ 4 + (7 * a * s) ^ 5) -
    3 * (2 + 7 * a * s) ^ 5 * a * (6 + 7 * t) ^ 2 +
    35 * (2 + 7 * a * s) ^ 3 * a ^ 3 * (6 + 7 * t) ^ 4 -
    49 * (2 + 7 * a * s) * a ^ 5 * (6 + 7 * t) ^ 6, ?_⟩
  linear_combination h

/-- `U D ≡ 2 * D` and `V D ≡ 2` modulo `7 ^ (k + 2)` for `D = 21 * 7 ^ k`. -/
private lemma lift_pow (k : ℕ) :
    (7 : ℤ) ^ (k + 2) ∣ U (21 * 7 ^ k) - 42 * 7 ^ k ∧ (7 : ℤ) ^ (k + 2) ∣ V (21 * 7 ^ k) - 2 := by
  induction k with
  | zero =>
    obtain ⟨h7u, h7v⟩ := lucas_seven 3
    simp only [lucasU_three, lucasV_three, Nat.reduceMul] at h7u h7v
    refine ⟨⟨5, ?_⟩, ⟨57, ?_⟩⟩ <;> simp only [pow_zero, mul_one, zero_add] <;> linarith
  | succ k ih =>
    obtain ⟨⟨t, ht⟩, ⟨s, hs⟩⟩ := ih
    obtain ⟨h7u, h7v⟩ := lucas_seven (21 * 7 ^ k)
    rw [show 21 * 7 ^ (k + 1) = 7 * (21 * 7 ^ k) by ring]
    have hu : U (21 * 7 ^ k) = 7 ^ (k + 1) * (6 + 7 * t) := by linear_combination ht
    have hv : V (21 * 7 ^ k) = 2 + 7 * 7 ^ (k + 1) * s := by linear_combination hs
    have hc : IsCoprime ((7 : ℤ) ^ (k + 1 + 2)) 64 := IsCoprime.pow_left ⟨-9, 1, by norm_num⟩
    have e : (7 : ℤ) ^ (k + 1 + 2) = 49 * 7 ^ (k + 1) := by ring
    constructor
    · exact hc.dvd_of_dvd_mul_left (e ▸ dvd_sevenU hu hv h7u)
    · exact hc.dvd_of_dvd_mul_left (e ▸ dvd_sevenV hu hv h7v)

/-- `U D ≡ 2 * D` and `V D ≡ 2` modulo `7 ^ (k + 2)` for `D = 21 * 7 ^ k * h`. -/
private lemma lift_mul (k h : ℕ) :
    (7 : ℤ) ^ (k + 2) ∣ U (21 * 7 ^ k * h) - 42 * 7 ^ k * h ∧
      (7 : ℤ) ^ (k + 2) ∣ V (21 * 7 ^ k * h) - 2 := by
  induction h with
  | zero => simp [lucasU_zero, lucasV_zero]
  | succ h ih =>
    obtain ⟨⟨t₁, ht₁⟩, ⟨s₁, hs₁⟩⟩ := ih
    obtain ⟨⟨t₂, ht₂⟩, ⟨s₂, hs₂⟩⟩ := lift_pow k
    have hU := two_mul_lucasU_add (1 : ℤ) 2 (21 * 7 ^ k * h) (21 * 7 ^ k)
    have hV := two_mul_lucasV_add (1 : ℤ) 2 (21 * 7 ^ k * h) (21 * 7 ^ k)
    rw [show 21 * 7 ^ k * (h + 1) = 21 * 7 ^ k * h + 21 * 7 ^ k by ring]
    push_cast
    have hc : IsCoprime ((7 : ℤ) ^ (k + 2)) 2 := IsCoprime.pow_left ⟨1, -3, by norm_num⟩
    constructor
    · refine hc.dvd_of_dvd_mul_left ⟨42 * 7 ^ k * h * s₂ + 2 * t₁ + 7 ^ (k + 2) * t₁ * s₂ +
        42 * 7 ^ k * s₁ + 2 * t₂ + 7 ^ (k + 2) * t₂ * s₁, ?_⟩
      linear_combination hU + V (21 * 7 ^ k) * ht₁ + (42 * 7 ^ k * h + 7 ^ (k + 2) * t₁) * hs₂ +
        V (21 * 7 ^ k * h) * ht₂ + (42 * 7 ^ k + 7 ^ (k + 2) * t₂) * hs₁
    · refine hc.dvd_of_dvd_mul_left ⟨2 * s₁ + 2 * s₂ + 7 ^ (k + 2) * s₁ * s₂ - 252 * 7 ^ k * h -
        294 * 7 ^ k * h * t₂ - 294 * 7 ^ k * t₁ - 7 * 7 ^ (k + 2) * t₁ * t₂, ?_⟩
      linear_combination hV + V (21 * 7 ^ k) * hs₁ + (2 + 7 ^ (k + 2) * s₁) * hs₂ -
        7 * U (21 * 7 ^ k) * ht₁ - 7 * (42 * 7 ^ k * h + 7 ^ (k + 2) * t₁) * ht₂

/-- `U m = -1` forces `m ≡ 3, 5, 13 (mod 21)`. -/
private lemma lucasU_mod_seven {m : ℕ} (h : U m = -1) :
    m % 21 = 3 ∨ m % 21 = 5 ∨ m % 21 = 13 := by
  have hl := lift_mul 0 (m / 21)
  simp only [pow_zero, mul_one, zero_add] at hl
  obtain ⟨⟨t, ht⟩, ⟨s, hs⟩⟩ := hl
  have a := two_mul_lucasU_add (1 : ℤ) 2 (m % 21) (21 * (m / 21))
  rw [Nat.mod_add_div] at a
  obtain ⟨X, hX⟩ : ∃ X : ℤ, 2 * (U (m % 21) + 1) = 7 * X :=
    ⟨-(7 * s * U (m % 21) + 6 * ((m / 21 : ℕ) : ℤ) * V (m % 21) + 7 * t * V (m % 21)),
      by linear_combination -a + 2 * h - U (m % 21) * hs - V (m % 21) * ht⟩
  exact lucasU_values.2.2.2 _ (Nat.mod_lt _ (by norm_num)) X hX

/-- Two indices with `U = -1` cannot differ by a positive multiple of `21`. -/
private lemma lucasU_add_ne_neg_one {r d : ℕ} (hd : 0 < d) (hr : U r = -1) :
    U (r + 21 * d) ≠ -1 := by
  intro hrd
  obtain ⟨k, h, hh, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' 7 (by norm_num)
  rw [← mul_assoc] at hrd
  obtain ⟨⟨t, ht⟩, ⟨s, hs⟩⟩ := lift_mul k h
  have a := two_mul_lucasU_add (1 : ℤ) 2 r (21 * 7 ^ k * h)
  have e : (7 : ℤ) ^ (k + 1) * (6 * h * V r) = 7 ^ (k + 1) * (7 * (s - t * V r)) := by
    linear_combination 2 * hrd - V (21 * 7 ^ k * h) * hr + hs - a - V r * ht
  have e' := mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) e
  have h7 : (7 : ℤ) ∣ V r := by
    have h7h : IsCoprime (7 : ℤ) h := by
      have := Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hh)
      exact_mod_cast this
    exact (IsCoprime.mul_right ⟨1, -1, by norm_num⟩ h7h).dvd_of_dvd_mul_left ⟨_, e'⟩
  obtain ⟨c, hc⟩ := h7
  have hdvd : (7 : ℤ) ∣ 2 ^ (r + 2) := ⟨7 * c ^ 2 + U r ^ 2, by rw [← sq_lucasV_add, hc]; ring⟩
  have hcop : IsCoprime (7 : ℤ) (2 ^ (r + 2)) := IsCoprime.pow_right ⟨1, -3, by norm_num⟩
  rcases Int.isUnit_iff.mp (hcop.isUnit_of_dvd' dvd_rfl hdvd) with h | h <;> norm_num at h

/-- `U m = -1` only for `m = 3, 5, 13`. -/
private lemma eq_of_lucasU_eq_neg_one {m : ℕ} (h : U m = -1) : m = 3 ∨ m = 5 ∨ m = 13 := by
  obtain ⟨u3, u5, u13, -⟩ := lucasU_values
  have hr := lucasU_mod_seven h
  rcases Nat.eq_zero_or_pos (m / 21) with hq | hq
  · omega
  · refine absurd ?_ (lucasU_add_ne_neg_one (r := m % 21) hq ?_)
    · rw [Nat.mod_add_div]; exact h
    · rcases hr with hr | hr | hr <;> rw [hr] <;> assumption

/-- **The Ramanujan–Nagell theorem.** The integer solutions of `x ^ 2 + 7 = 2 ^ n` are
`(±1, 3)`, `(±3, 4)`, `(±5, 5)`, `(±11, 7)` and `(±181, 15)`. -/
theorem ramanujan_nagell {x : ℤ} {n : ℕ} :
    x ^ 2 + 7 = 2 ^ n ↔ (|x| = 1 ∧ n = 3) ∨ (|x| = 3 ∧ n = 4) ∨ (|x| = 5 ∧ n = 5) ∨
      (|x| = 11 ∧ n = 7) ∨ (|x| = 181 ∧ n = 15) := by
  constructor
  · intro h
    have hn : 3 ≤ n := by
      by_contra hn
      have hn' : n < 3 := by omega
      interval_cases n <;> norm_num at h <;> nlinarith [sq_nonneg x]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hd := descent (a := x) (b := 1) (k := m) odd_one (by linear_combination h)
    have hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 5 ∨ m = 13 := by
      rcases hd with hd | hd
      · rcases eq_of_lucasU_eq_one hd.symm with h' | h' <;> omega
      · rcases eq_of_lucasU_eq_neg_one (by linarith) with h' | h' | h' <;> omega
    have habs : ∀ v : ℤ, 0 ≤ v → x ^ 2 = v ^ 2 → |x| = v := fun v hv hxv =>
      (abs_eq hv).2 (sq_eq_sq_iff_eq_or_eq_neg.1 hxv)
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨habs 1 (by norm_num) (by linear_combination h), rfl⟩
    · exact Or.inr (Or.inl ⟨habs 3 (by norm_num) (by linear_combination h), rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨habs 5 (by norm_num) (by linear_combination h), rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨habs 11 (by norm_num) (by linear_combination h), rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨habs 181 (by norm_num) (by linear_combination h), rfl⟩)))
  · rintro (⟨hx, rfl⟩ | ⟨hx, rfl⟩ | ⟨hx, rfl⟩ | ⟨hx, rfl⟩ | ⟨hx, rfl⟩) <;>
      rw [← sq_abs, hx] <;> norm_num

end TauCeti.Diophantine
