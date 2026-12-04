/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.ModEq
public import TauCeti.Data.Nat.Factorial.PFree.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finset.Involution

/-!
# The Luo–Zhu congruence for `p`-free factorials

Let `f_p(N)` be the `p`-free factorial (`Nat.pFreeFactorial p N`), the product of the integers
`1 ≤ i ≤ N` not divisible by `p`. Luo and Zhu proved that for a prime `p` and `α ≥ 1`, with `p`
odd or `α ≥ 2`,

`f_p(p ^ α * N) ≡ f_p(p ^ α) ^ N (mod p ^ (2 * α))`,

and that in the excluded case `f_2(2 * N) ≡ (-1) ^ ⌊N / 2⌋ (mod 4)`.

The first congruence is proved here for every natural number `p`, with `p ^ α` replaced by any
block length `q` that is a multiple of `p` and is odd or a multiple of `2 * p`; the modulus is
`q ^ 2`:

`f_p(q * N) ≡ f_p(q) ^ N (mod q ^ 2)`.

## Main results

In the first two, `q` is a multiple of `p` that is odd or a multiple of `2 * p`.

* `Nat.prod_filter_not_dvd_add_modEq_pFreeFactorial`: for such `p`, `q` and `q ∣ M`, the product
  of the `M + j` over the `1 ≤ j ≤ q` not divisible by `p` is congruent to `f_p(q)` modulo `q ^ 2`.
* `Nat.pFreeFactorial_mul_modEq`: for such `p` and `q`, `f_p(q * N) ≡ f_p(q) ^ N (mod q ^ 2)`.
* `Nat.pFreeFactorial_pow_mul_modEq`: `f_p(p ^ α * N) ≡ f_p(p ^ α) ^ N (mod p ^ (2 * α))` when
  `p = 0`, `p` is odd or `α ≠ 1`.
* `Nat.natCast_pFreeFactorial_two_two_mul_modEq`: `f_2(2 * N) ≡ (-1) ^ (N / 2) (mod 4)`.

## References

* W. Luo and S. Zhu, *Integrality of the LMOV invariants for framed unknot*, §3, Lemma 3.1,
  pp. 6–7 (arXiv:2106.02882v1).
* H. Yu, *Comptage des systèmes locaux ℓ-adiques sur une courbe*, §7.2.2, p. 71 (arXiv v5).
-/

public section

open Finset

namespace Nat

variable {p q : ℕ}

/-- **The block congruence.** Let `q` be a multiple of `p` that is odd or a multiple of `2 * p`.
For `q ∣ M`, the product of the `M + j` over the `1 ≤ j ≤ q` not divisible by `p` is congruent
to `f_p(q)` modulo `q ^ 2`. -/
theorem prod_filter_not_dvd_add_modEq_pFreeFactorial (hpq : p ∣ q) (h : Odd q ∨ 2 * p ∣ q) {M : ℕ}
    (hM : q ∣ M) :
    ∏ j ∈ (Icc 1 q).filter (fun j ↦ ¬p ∣ j), (M + j) ≡ pFreeFactorial p q [MOD q ^ 2] := by
  obtain ⟨k, rfl⟩ := hM
  have hq2 : (q : ZMod (q ^ 2)) ^ 2 = 0 := mod_cast ZMod.natCast_self (q ^ 2)
  rw [← ZMod.natCast_eq_natCast_iff]
  simp only [pFreeFactorial_def, Nat.cast_prod]
  -- Pair `j` with `q - j`.
  refine prod_eq_prod_of_involution _ (fun j ↦ q - j) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    (fun j hj hfix ↦ ?_) (fun j hj _ ↦ ?_)
  · rw [mem_filter, mem_Icc] at hj ⊢
    have hlt : j < q := lt_of_le_of_ne hj.1.2 fun e ↦ hj.2 (e ▸ hpq)
    refine ⟨⟨Nat.sub_pos_of_lt hlt, Nat.sub_le q j⟩, fun hd ↦ hj.2 ?_⟩
    rw [← Nat.sub_sub_self hj.1.2]
    exact Nat.dvd_sub hpq hd
  · exact Nat.sub_sub_self (mem_Icc.1 (mem_filter.1 hj).1).2
  · -- There is no fixed point: `2 * j = q` forces `p ∣ j`.
    rw [mem_filter, mem_Icc] at hj
    have h2 : 2 * j = q := by omega
    rcases h with hodd | hdvd
    · exact absurd (h2 ▸ even_two_mul j) (Nat.not_even_iff_odd.2 hodd)
    · exact absurd (Nat.dvd_of_mul_dvd_mul_left two_pos (h2 ▸ hdvd)) hj.2
  · -- `(q k + j) (q k + q - j) = j (q - j) + q ^ 2 (k ^ 2 + k)`.
    have hjq : j ≤ q := (mem_Icc.1 (mem_filter.1 hj).1).2
    push_cast [Nat.cast_sub hjq]
    linear_combination ((k : ZMod (q ^ 2)) ^ 2 + k) * hq2

/-- **The Luo–Zhu congruence, for a general modulus.** Let `q` be a multiple of `p` that is odd
or a multiple of `2 * p`. Then `f_p(q * N) ≡ f_p(q) ^ N (mod q ^ 2)` for every `N`. -/
theorem pFreeFactorial_mul_modEq (hpq : p ∣ q) (h : Odd q ∨ 2 * p ∣ q) (N : ℕ) :
    pFreeFactorial p (q * N) ≡ pFreeFactorial p q ^ N [MOD q ^ 2] := by
  induction N with
  | zero => rw [mul_zero, pFreeFactorial_zero_right, pow_zero]
  | succ N ih =>
    rw [mul_add_one, pFreeFactorial_add_of_dvd (hpq.mul_right N), pow_succ]
    exact ih.mul (prod_filter_not_dvd_add_modEq_pFreeFactorial hpq h (dvd_mul_right q N))

/-- **The Luo–Zhu congruence.** If `p = 0`, `p` is odd or `α ≠ 1`, then
`f_p(p ^ α * N) ≡ f_p(p ^ α) ^ N (mod p ^ (2 * α))` for every `N`. -/
theorem pFreeFactorial_pow_mul_modEq {α : ℕ} (h : p = 0 ∨ Odd p ∨ α ≠ 1) (N : ℕ) :
    pFreeFactorial p (p ^ α * N) ≡ pFreeFactorial p (p ^ α) ^ N [MOD p ^ (2 * α)] := by
  rcases eq_or_ne α 0 with rfl | hα
  · -- The modulus is `1`.
    rw [mul_zero, pow_zero]
    exact Nat.modEq_one
  rw [mul_comm 2 α, pow_mul]
  refine pFreeFactorial_mul_modEq (dvd_pow_self p hα) ?_ N
  rcases h with rfl | hp | hα1
  · -- `p = 0`: the modulus `0 ^ α` is `0`.
    rw [zero_pow hα, mul_zero]
    exact Or.inr dvd_rfl
  · exact Or.inl hp.pow
  · rcases Nat.even_or_odd p with hp | hp
    · -- `p` is even and `α ≥ 2`, so `2 * p ∣ p ^ α`.
      obtain ⟨β, rfl⟩ : ∃ β, α = β + 2 := Nat.exists_eq_add_of_le' (by omega)
      rw [pow_succ]
      exact Or.inr (mul_dvd_mul (hp.two_dvd.trans (dvd_pow_self p β.succ_ne_zero)) dvd_rfl)
    · exact Or.inl hp.pow

/-- **The Luo–Zhu congruence for `p = 2`, `α = 1`.** `f_2(2 * N) ≡ (-1) ^ ⌊N / 2⌋ (mod 4)`. -/
theorem natCast_pFreeFactorial_two_two_mul_modEq (N : ℕ) :
    (pFreeFactorial 2 (2 * N) : ℤ) ≡ (-1) ^ (N / 2) [ZMOD 4] := by
  have h4 : pFreeFactorial 2 4 = 3 := by
    simp only [pFreeFactorial_def]
    decide
  -- `f_2(4 * k) ≡ f_2(4) ^ k = 3 ^ k (mod 16)`, by the general congruence with `q = 4`.
  have hk (k : ℕ) : (pFreeFactorial 2 (4 * k) : ℤ) ≡ (-1) ^ k [ZMOD 4] := by
    have h := (pFreeFactorial_mul_modEq (p := 2) (q := 4) (by decide) (Or.inr (by decide))
      k).of_dvd (by decide : 4 ∣ 4 ^ 2)
    rw [h4] at h
    have h' := Int.natCast_modEq_iff.2 h
    push_cast at h'
    exact h'.trans (Int.ModEq.pow k (by decide))
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' N
  · have e : 2 * (2 * k) = 4 * k := by ring
    rw [Nat.mul_div_cancel_left k two_pos, e]
    exact hk k
  · -- `f_2(4 * k + 2) = f_2(4 * k) * (4 * k + 1)`, and `4 * k + 1 ≡ 1 (mod 4)`.
    have e : 2 * (2 * k + 1) = 4 * k + 2 := by ring
    have hdiv : (2 * k + 1) / 2 = k := by
      simpa [Nat.add_comm (2 * k) 1] using Nat.add_mul_div_left 1 k two_pos
    have hfilter : (Icc 1 2).filter (fun j ↦ ¬2 ∣ j) = {1} := by decide
    rw [e, hdiv, pFreeFactorial_add_of_dvd ⟨2 * k, by ring⟩ 2, hfilter, prod_singleton]
    push_cast
    simpa using (hk k).mul
      (Int.modulus_mul_add_modEq_iff.mpr (Int.ModEq.refl 1) : (4 * k + 1 : ℤ) ≡ 1 [ZMOD 4])

/-! ### Examples -/

/-- `p = 3`, `α = 1`, `N = 2`: `f_3(6) = 40 ≡ 4 = f_3(3) ^ 2 (mod 9)`. -/
example : pFreeFactorial 3 6 ≡ pFreeFactorial 3 3 ^ 2 [MOD 9] :=
  pFreeFactorial_pow_mul_modEq (p := 3) (α := 1) (Or.inr (Or.inl (by decide))) 2

/-- `p = 2`, `α = 2`, `N = 2`: `f_2(8) = 105 ≡ 9 = f_2(4) ^ 2 (mod 16)`. -/
example : pFreeFactorial 2 8 ≡ pFreeFactorial 2 4 ^ 2 [MOD 16] :=
  pFreeFactorial_pow_mul_modEq (p := 2) (α := 2) (Or.inr (Or.inr (by decide))) 2

/-- A modulus that is not a prime power: `p = 3`, `q = 6`, `N = 2`, so
`f_3(12) ≡ f_3(6) ^ 2 (mod 36)`. -/
example : pFreeFactorial 3 12 ≡ pFreeFactorial 3 6 ^ 2 [MOD 36] :=
  pFreeFactorial_mul_modEq (p := 3) (q := 6) (by decide) (Or.inr (by decide)) 2

/-- The case `p = 2`, `α = 1` is excluded for a reason: `f_2(4) = 3` and `f_2(2) ^ 2 = 1` are not
congruent modulo `4`. -/
example : ¬pFreeFactorial 2 4 ≡ pFreeFactorial 2 2 ^ 2 [MOD 4] := by
  simp only [pFreeFactorial_def]
  decide

/-- `f_2(4) = 3 ≡ -1 = (-1) ^ ⌊2 / 2⌋ (mod 4)`. -/
example : (pFreeFactorial 2 4 : ℤ) ≡ -1 [ZMOD 4] :=
  natCast_pFreeFactorial_two_two_mul_modEq 2

end Nat
