/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Dioph
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import TauCeti.Data.Nat.Digits
import TauCeti.Data.Nat.Factorial.Basic

/-!
# Binomial coefficients, factorials and products of arithmetic progressions are Diophantine

Using that exponentiation is Diophantine (Mathlib's `Dioph.pow_dioph`), this file shows that the
binomial coefficient `n.choose k`, the factorial `n !` and the product
`∏_{k = 1}^{n} (a + b k)` of an arithmetic progression are Diophantine functions of their
arguments. This is Theorem 4.1 of Davis's proof of the theorem of Matiyasevich, Robinson, Davis
and Putnam. Its three items are the arithmetic behind the elimination of bounded universal
quantifiers from Diophantine definitions (Davis, §5), which in turn gives the Diophantine graphs
of recursive functions.

Each item rests on an identity of natural numbers:

* Binomial coefficients are base-`u` digits: if `2 ^ n < u`, every coefficient of
  `(u + 1) ^ n = ∑ᵢ n.choose i * u ^ i` is a digit, so `n.choose k = (u + 1) ^ n / u ^ k % u`
  (`Nat.add_one_pow_div_pow_mod_eq_choose`).
* Factorials are quotients of large binomial coefficients: if `r` is large compared with `n`,
  then `r ^ n / r.choose n = n !` (`Nat.pow_div_choose_eq_factorial`), because
  `r.choose n * n !` is the falling factorial `r (r - 1) ⋯ (r - n + 1)`, close to `r ^ n`.
* Products of arithmetic progressions are binomial coefficients modulo a large modulus: if
  `b * q ≡ a [MOD M]` then `∏_{k = 1}^{n} (a + b k) ≡ b ^ n * n ! * (q + n).choose n [MOD M]`
  (`Nat.prod_range_add_mul_add_one_modEq`), and for `M = b (a + b n) ^ n + 1` the product is less
  than `M`, so it is a remainder modulo `M`.

The explicit bounds are chosen for these elementary proofs: `u = 2 ^ n + 1` and
`r = (n + 1) ^ (n + 2)`, rather than Davis's `r > (2 n) ^ (n + 1)`.

## Main results

* `Dioph.choose_dioph`: the binomial coefficient is a Diophantine function.
* `Dioph.factorial_dioph`: the factorial is a Diophantine function.
* `Dioph.prod_range_add_mul_add_one_dioph`: the product `∏_{k = 1}^{n} (a + b k)` is a
  Diophantine function of `a`, `b` and `n`.

## References

* M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80 (1973), §4,
  Theorem 4.1 and Lemmas 4.1–4.7.
-/

public section

open Finset

namespace Nat

/-- **Binomial coefficients as digits.** If `u` exceeds the middle binomial coefficient
`n.choose (n / 2)`, for instance if `2 ^ n < u`, then every binomial coefficient `n.choose k` is
the base-`u` digit of `(u + 1) ^ n` at position `k`. -/
theorem add_one_pow_div_pow_mod_eq_choose {n u : ℕ} (hu : n.choose (n / 2) < u) (k : ℕ) :
    (u + 1) ^ n / u ^ k % u = n.choose k := by
  have h : (u + 1) ^ n = ∑ i ∈ range (n + 1), n.choose i * u ^ i := by
    rw [add_pow]
    exact sum_congr rfl fun i _ => by simp [mul_comm]
  rw [h, sum_range_mul_pow_div_pow_mod fun i _ => (choose_le_middle i n).trans_lt hu]
  split_ifs with hk
  · rfl
  · exact (choose_eq_zero_of_lt (by omega)).symm

/-- **Factorials from binomial coefficients.** If `r` exceeds `n.choose 2 * (n ! + 1)`, then
`n !` is the integer part of `r ^ n / r.choose n`. -/
theorem pow_div_choose_eq_factorial {n r : ℕ} (h : n.choose 2 * (n ! + 1) < r) :
    r ^ n / r.choose n = n ! := by
  rcases n with _ | k
  · simp
  set c := (k + 1).choose 2
  set F := (k + 1)!
  have hd : r.descFactorial (k + 1) = F * r.choose (k + 1) :=
    descFactorial_eq_factorial_mul_choose r (k + 1)
  -- `r ^ (k + 1)` exceeds the falling factorial `F * C`, `C = r.choose (k + 1)`, by at most
  -- `c * r ^ k`, while `c * (F + 1) * r ^ k < r ^ (k + 1)`; so `F * r ^ (k + 1) < F * (F + 1) * C`.
  have hK := pow_succ_le_descFactorial_succ_add r k
  have hr : c * (F + 1) * r ^ k < r ^ k * r :=
    (Nat.mul_lt_mul_of_pos_right h (pow_pos (by omega) k)).trans_eq (Nat.mul_comm _ _)
  rw [hd] at hK
  rw [← pow_succ] at hr
  have key : F * r ^ (k + 1) < F * ((F + 1) * r.choose (k + 1)) := by nlinarith
  exact Nat.div_eq_of_lt_le (hd ▸ descFactorial_le_pow r (k + 1)) (Nat.lt_of_mul_lt_mul_left key)

/-- **Products of arithmetic progressions modulo `M`.** If `b * q ≡ a [MOD M]`, then
`∏_{k = 1}^{n} (a + b k) ≡ b ^ n * n ! * (q + n).choose n [MOD M]`: each factor is congruent to
`b (q + k)`, and `∏_{k = 1}^{n} (q + k) = n ! * (q + n).choose n`. -/
theorem prod_range_add_mul_add_one_modEq {a b q M : ℕ} (h : b * q ≡ a [MOD M]) (n : ℕ) :
    ∏ k ∈ range n, (a + b * (k + 1)) ≡ b ^ n * n ! * (q + n).choose n [MOD M] :=
  calc ∏ k ∈ range n, (a + b * (k + 1)) ≡ ∏ k ∈ range n, b * (q + 1 + k) [MOD M] :=
        ModEq.prod fun k _ => by
          rw [show b * (q + 1 + k) = b * q + b * (k + 1) by ring]
          exact h.symm.add_right _
    _ = b ^ n * n ! * (q + n).choose n := by
        rw [prod_mul_distrib, prod_const, card_range, ← ascFactorial_eq_prod_range,
          ascFactorial_eq_factorial_mul_choose, mul_assoc]

/-- **Products of arithmetic progressions as remainders.** If `(a + b n) ^ n < M` and
`b * q ≡ a [MOD M]`, then `∏_{k = 1}^{n} (a + b k)` is the remainder of
`b ^ n * n ! * (q + n).choose n` modulo `M`, the product being at most `(a + b n) ^ n`. -/
theorem prod_range_add_mul_add_one_eq_mod {a b q n M : ℕ} (hM : (a + b * n) ^ n < M)
    (h : b * q ≡ a [MOD M]) :
    ∏ k ∈ range n, (a + b * (k + 1)) = b ^ n * n ! * (q + n).choose n % M := by
  have hle : ∏ k ∈ range n, (a + b * (k + 1)) ≤ (a + b * n) ^ n := by
    simpa using prod_le_pow_card (range n) _ _ fun k hk =>
      Nat.add_le_add_left (Nat.mul_le_mul_left b (mem_range.1 hk)) a
  rw [← prod_range_add_mul_add_one_modEq h n, mod_eq_of_lt (hle.trans_lt hM)]

/-- If `0 < b`, then `b` is invertible modulo `b * X + 1`: some `q` satisfies
`b * q ≡ a [MOD b * X + 1]`. -/
private theorem exists_mul_modEq_of_pos {a b : ℕ} (X : ℕ) (hb : 0 < b) :
    ∃ q, b * q ≡ a [MOD b * X + 1] := by
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · exact ⟨0, by simp [Nat.ModEq, Nat.mod_one]⟩
  have hM : 1 < b * X + 1 := by have := Nat.mul_pos hb hX; omega
  obtain ⟨m, -, hm⟩ := exists_mul_mod_eq_one_of_coprime
    ((coprime_mul_left_add_right b 1 X).2 (coprime_one_right b)) hM
  have hbm : b * m ≡ 1 [MOD b * X + 1] := hm.trans (mod_eq_of_lt hM).symm
  exact ⟨m * a, by simpa [mul_assoc] using hbm.mul_right a⟩

/-- The bound used to express factorials by binomial coefficients:
`n.choose 2 * (n ! + 1) < (n + 1) ^ (n + 2)`. -/
private theorem choose_two_mul_factorial_add_one_lt (n : ℕ) :
    n.choose 2 * (n ! + 1) < (n + 1) ^ (n + 2) := by
  rcases n with _ | k
  · simp
  have hc : (k + 1).choose 2 < (k + 1 + 1) ^ 2 :=
    (choose_le_pow (k + 1) 2).trans_lt (Nat.pow_lt_pow_left (by omega) (by omega))
  have hF : (k + 1)! + 1 ≤ (k + 1 + 1) ^ (k + 1) :=
    (factorial_le_pow (k + 1)).trans_lt (Nat.pow_lt_pow_left (by omega) (by omega))
  calc (k + 1).choose 2 * ((k + 1)! + 1) < (k + 1 + 1) ^ 2 * (k + 1 + 1) ^ (k + 1) :=
        Nat.mul_lt_mul_of_lt_of_le hc hF (by omega)
    _ = (k + 1 + 1) ^ (k + 1 + 2) := by ring

end Nat

namespace Dioph

open Vector3

open scoped Nat Vector3

variable {α : Type} {f g h : (α → ℕ) → ℕ}

/-- **Binomial coefficients are Diophantine.** With `u = 2 ^ n + 1`, the binomial coefficient
`n.choose k` is `(u + 1) ^ n / u ^ k % u` (`Nat.add_one_pow_div_pow_mod_eq_choose`). -/
theorem choose_dioph (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => (f v).choose (g v) := by
  have e : (fun v => (f v).choose (g v)) =
      fun v => (2 ^ f v + 1 + 1) ^ f v / (2 ^ f v + 1) ^ g v % (2 ^ f v + 1) := funext fun v =>
    (Nat.add_one_pow_div_pow_mod_eq_choose (Nat.lt_succ_of_le (Nat.choose_le_two_pow _ _)) _).symm
  have du : DiophFn fun v => 2 ^ f v + 1 := pow_dioph (D.2) df D+ D.1
  rw [e]
  exact pow_dioph (du D+ D.1) df D/ pow_dioph du dg D% du

/-- **Factorials are Diophantine.** With `r = (n + 1) ^ (n + 2)`, the factorial `n !` is
`r ^ n / r.choose n` (`Nat.pow_div_choose_eq_factorial`). -/
theorem factorial_dioph (df : DiophFn f) : DiophFn fun v => (f v)! := by
  have e : (fun v => (f v)!) =
      fun v => ((f v + 1) ^ (f v + 2)) ^ f v / ((f v + 1) ^ (f v + 2)).choose (f v) :=
    funext fun v =>
      (Nat.pow_div_choose_eq_factorial (Nat.choose_two_mul_factorial_add_one_lt (f v))).symm
  have dr : DiophFn fun v => (f v + 1) ^ (f v + 2) := pow_dioph (df D+ D.1) (df D+ D.2)
  rw [e]
  exact pow_dioph dr df D/ choose_dioph dr df

/-- **Products of arithmetic progressions are Diophantine.** For `0 < b` and
`M = b (a + b n) ^ n + 1`, the product `∏_{k = 1}^{n} (a + b k)` is the remainder of
`b ^ n * n ! * (q + n).choose n` modulo `M` for any `q` with `b * q ≡ a [MOD M]`
(`Nat.prod_range_add_mul_add_one_eq_mod`), and such `q` exist since `b` is prime to `M`; for
`b = 0` the product is `a ^ n`. -/
theorem prod_range_add_mul_add_one_dioph (df : DiophFn f) (dg : DiophFn g) (dh : DiophFn h) :
    DiophFn fun v => ∏ k ∈ Finset.range (h v), (f v + g v * (k + 1)) :=
  -- Under the existential quantifier the coordinates are `[q, z, a, b, n]`.
  have dM : DiophFn fun v : Vector3 ℕ 5 => v &3 * (v &2 + v &3 * v &4) ^ v &4 + 1 :=
    D&3 D* pow_dioph (D&2 D+ D&3 D* D&4) (D&4) D+ D.1
  -- The combinator term is elaborated on its own (`(… :)`) and then checked against the stated
  -- set, which unfolds to the same membership condition, as in Mathlib's `Dioph.pow_dioph`.
  have : Dioph {v : Vector3 ℕ 4 | v &2 = 0 ∧ v &0 = v &1 ^ v &3 ∨ 0 < v &2 ∧
      ∃ q, v &2 * q ≡ v &1 [MOD v &2 * (v &1 + v &2 * v &3) ^ v &3 + 1] ∧
        v &0 = v &2 ^ v &3 * (v &3)! * (q + v &3).choose (v &3) %
          (v &2 * (v &1 + v &2 * v &3) ^ v &3 + 1)} :=
    ((D&2 D= D.0 D∧ D&0 D= pow_dioph (D&1) (D&3)) D∨ (D.0 D< D&2 D∧ (D∃) 4 <|
      (D≡ (D&3 D* D&0) (D&2) dM) D∧
        D&1 D= pow_dioph (D&3) (D&4) D* factorial_dioph (D&4) D* choose_dioph (D&0 D+ D&4) (D&4)
          D% dM) :)
  diophFn_comp (f := fun v : Vector3 ℕ 3 => ∏ k ∈ Finset.range (v &2), (v &0 + v &1 * (k + 1)))
    ((diophFn_vec _).2 <| ext this <| (vectorAll_iff_forall _).1 fun z a b n => by
      -- Membership of the explicit vector `[z, a, b, n]` unfolds to a statement about its entries.
      change (b = 0 ∧ z = a ^ n ∨ 0 < b ∧ ∃ q, b * q ≡ a [MOD b * (a + b * n) ^ n + 1] ∧
          z = b ^ n * n ! * (q + n).choose n % (b * (a + b * n) ^ n + 1)) ↔
        ∏ k ∈ Finset.range n, (a + b * (k + 1)) = z
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp [eq_comm]
      have hM : (a + b * n) ^ n < b * (a + b * n) ^ n + 1 :=
        Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ hb)
      refine ⟨?_, fun hz => ?_⟩
      · rintro (⟨rfl, -⟩ | ⟨-, q, hq, rfl⟩)
        · omega
        · exact Nat.prod_range_add_mul_add_one_eq_mod hM hq
      · obtain ⟨q, hq⟩ := Nat.exists_mul_modEq_of_pos _ hb
        exact Or.inr ⟨hb, q, hq, hz ▸ Nat.prod_range_add_mul_add_one_eq_mod hM hq⟩)
    [f, g, h] ⟨df, dg, dh⟩

end Dioph
