/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.QuantumGroups.QuantumInteger.Binomial

import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.QuantumGroups.QuantumInteger.Lucas
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Serre relations at a root of unity

Let `q²` have order `ℓ ≥ 1`, and let `x 0, x 1, …` multiply like divided powers in `q`. If

  `∑_(s ≤ n) (-1)^s q^(s(n - 1 - ℓc)) x(n - s) y x(s) = 0`

for all `n` with `ℓc < n ≤ ℓ(c + 1)`, then

  `∑_(s ≤ c + 1) (-1)^s x(ℓ(c + 1 - s)) y x(ℓ s) = 0`.

This is the Serre relation satisfied by the elements `Eᵢ^(ℓᵢ)` at a root of unity. It holds with the
same signs whether `q^ℓ` is `1` or `-1`.

## Main results

* `IsPrimitiveRoot.sum_neg_one_pow_smul_mul_mul_eq_zero`: the relation.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 35.
-/

public section

open Finset

namespace TauCeti

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

variable {q : K} {l : ℕ}

/-- `(-1)^l q^(l(l-1)) = -1` when `q²` has order `l`. -/
private theorem neg_one_pow_mul_zpow_eq_neg_one (hq : IsPrimitiveRoot (q ^ 2) l) (hl : 0 < l) :
    (-1 : K) ^ l * q ^ ((l : ℤ) * (l - 1)) = -1 := by
  have hq₀ : q ≠ 0 := ne_zero_pow two_ne_zero (hq.ne_zero hl.ne')
  have h1 : q ^ ((l : ℤ) * (l - 1)) = (-1) ^ (l + 1) := by
    rw [← hq.pow_mul_add_one_eq_neg_one_pow hl,
      show (l : ℤ) * (l - 1) = (l * (l + 1) : ℕ) - (2 * l : ℕ) by push_cast; ring,
      zpow_sub₀ hq₀, zpow_natCast, zpow_natCast, pow_mul q 2, hq.pow_eq_one, div_one]
  rw [h1, ← pow_add, Odd.neg_one_pow ⟨l, by ring⟩]

/-- The coefficient of `x (N - s) * y * x s` in the proof of
`IsPrimitiveRoot.sum_neg_one_pow_smul_mul_mul_eq_zero`. -/
private theorem sum_coeff (hq : IsPrimitiveRoot (q ^ 2) l) (hl : 0 < l) (s : ℕ) :
    ∑ b ∈ range l,
        (-1 : K) ^ (s + b) * q ^ ((s : ℤ) * (l - 1) - s * b + b) * quantumBinomial q s b =
      if l ∣ s then (-1) ^ (s / l) else 0 := by
  have hq₀ : q ≠ 0 := ne_zero_pow two_ne_zero (hq.ne_zero hl.ne')
  have h2l : q ^ (2 * l : ℤ) = 1 := by rw [zpow_mul, zpow_ofNat, zpow_natCast, hq.pow_eq_one]
  have hs := Nat.div_add_mod' s l
  set m := s / l
  set t := s % l
  have ht : t < l := Nat.mod_lt _ hl
  -- By the quantum Lucas theorem only the remainder `t` enters.
  have h1 : ∀ b ∈ range l,
      (-1 : K) ^ (s + b) * q ^ ((s : ℤ) * (l - 1) - s * b + b) * quantumBinomial q s b =
      ((-1 : K) ^ s * q ^ ((s : ℤ) * (l - 1))) *
        ((-1 : K) ^ b * q ^ ((b : ℤ) * (1 - t)) * quantumBinomial q t b) := by
    intro b hb
    have h := quantumBinomial_mul_add_mul_add hq m 0 ht (mem_range.1 hb)
    rw [hs, zero_mul, zero_add] at h
    have he : q ^ ((s : ℤ) * (l - 1) - s * b + b) *
        q ^ ((l : ℤ) * ((0 : ℕ) * t - m * b) + (m + 1) * (0 : ℕ) * l ^ 2) =
        q ^ ((s : ℤ) * (l - 1)) * q ^ ((b : ℤ) * (1 - t)) := by
      rw [← zpow_add₀ hq₀, ← zpow_add₀ hq₀,
        show (s : ℤ) * (l - 1) - s * b + b + ((l : ℤ) * ((0 : ℕ) * t - m * b) +
          (m + 1) * (0 : ℕ) * l ^ 2) =
          2 * l * (-(m * b)) + ((s : ℤ) * (l - 1) + (b : ℤ) * (1 - t)) by
            rw [← hs]; push_cast; ring,
        zpow_add₀ hq₀, zpow_mul, h2l, one_zpow, one_mul]
    rw [h, pow_add, Nat.choose_zero_right, Nat.cast_one, mul_one]
    linear_combination (-1 : K) ^ s * (-1) ^ b * quantumBinomial q t b * he
  rw [sum_congr rfl h1, ← mul_sum, ← sum_subset (range_subset_range.2 ht) fun b _ hb => by
    rw [quantumBinomial_eq_zero_of_lt q (by simpa [Nat.lt_succ_iff] using hb), mul_zero]]
  by_cases ht0 : t = 0
  · rw [ite_eq_left (Nat.dvd_of_mod_eq_zero ht0), ht0]
    have h3 : (s : ℤ) * (l - 1) = l * (l - 1) * (m : ℕ) := by
      rw [← hs, ht0]; push_cast; ring
    have h4 : (-1 : K) ^ s = ((-1) ^ l) ^ m := by rw [← pow_mul, mul_comm l m, ← hs, ht0, add_zero]
    rw [h3, h4, zpow_mul, zpow_natCast, ← mul_pow, neg_one_pow_mul_zpow_eq_neg_one hq hl]
    simp
  · rw [ite_eq_right fun h => ht0 (Nat.mod_eq_zero_of_dvd h),
      sum_neg_one_pow_mul_zpow_one_sub_mul_quantumBinomial hq₀ ht0, mul_zero]

/-- The relation for `n = N - b`, multiplied by `x b` on the right. -/
private theorem sum_mul_apply_eq_zero (hq₀ : q ≠ 0) {x : ℕ → A}
    (hx : ∀ m n, x m * x n = quantumBinomial q (m + n) n • x (m + n)) {y : A} {c N b : ℕ}
    (hN' : N = l * c + l) (hb : b < l)
    (hy : ∑ s ∈ range (N - b + 1), ((-1 : K) ^ s * q ^ ((s : ℤ) * ((N - b : ℕ) - 1 - l * c))) •
      (x (N - b - s) * y * x s) = 0) :
    ∑ s ∈ range (N + 1),
      ((-1 : K) ^ (s + b) * q ^ ((s : ℤ) * (l - 1) - s * b + b) * quantumBinomial q s b) •
        (x (N - s) * y * x s) = 0 := by
  have h := congrArg (fun u => q ^ ((b : ℤ) * l - b ^ 2) • (u * x b)) hy
  simp only [zero_mul, smul_zero, sum_mul, smul_sum] at h
  rw [show N + 1 = b + (N - b + 1) by omega, sum_range_add, sum_eq_zero, zero_add, ← h]
  · refine sum_congr rfl fun u _ => ?_
    have hc : ((N - b : ℕ) : ℤ) - 1 - l * c = l - b - 1 := by
      rw [Nat.cast_sub (by omega), hN']; push_cast; ring
    rw [smul_mul_assoc, mul_assoc _ (x u), hx, mul_smul_comm, smul_smul, smul_smul, hc,
      add_comm u b, show N - b - u = N - (b + u) by omega]
    congr 1
    have hs : (-1 : K) ^ (b + u + b) = (-1) ^ u := by
      rw [show b + u + b = u + 2 * b by ring, pow_add, pow_mul]; simp
    have hz : q ^ ((b : ℤ) * l - b ^ 2) * q ^ ((u : ℤ) * (l - b - 1)) =
        q ^ (((b + u : ℕ) : ℤ) * (l - 1) - (b + u : ℕ) * b + b) := by
      rw [← zpow_add₀ hq₀]
      congr 1
      push_cast
      ring
    rw [hs]
    linear_combination -(-1 : K) ^ u * quantumBinomial q (b + u) b * hz
  · intro s hs
    rw [quantumBinomial_eq_zero_of_lt q (mem_range.1 hs), mul_zero, zero_smul]

/-- **Serre relations at a root of unity.** Let `q²` have order `l`, let `x 0, x 1, …` multiply like
divided powers in `q`, and suppose that
`∑ s ≤ n, (-1)^s q^(s(n - 1 - lc)) x(n - s) y x(s) = 0` for `lc < n ≤ l(c + 1)`.
Then `∑ s ≤ c + 1, (-1)^s x(l(c + 1 - s)) y x(ls) = 0`. -/
theorem _root_.IsPrimitiveRoot.sum_neg_one_pow_smul_mul_mul_eq_zero
    (hq : IsPrimitiveRoot (q ^ 2) l) (hl : 0 < l) {x : ℕ → A}
    (hx : ∀ m n, x m * x n = quantumBinomial q (m + n) n • x (m + n)) {y : A} {c : ℕ}
    (hy : ∀ n ≤ l * (c + 1), l * c < n → ∑ s ∈ range (n + 1),
      ((-1 : K) ^ s * q ^ ((s : ℤ) * (n - 1 - l * c))) • (x (n - s) * y * x s) = 0) :
    ∑ s ∈ range (c + 2), (-1 : K) ^ s • (x (l * (c + 1 - s)) * y * x (l * s)) = 0 := by
  have hq₀ : q ≠ 0 := ne_zero_pow two_ne_zero (hq.ne_zero hl.ne')
  set N := l * (c + 1) with hN
  have hN' : N = l * c + l := by rw [hN]; ring
  have h1 : ∀ b ∈ range l, ∑ s ∈ range (N + 1),
      ((-1 : K) ^ (s + b) * q ^ ((s : ℤ) * (l - 1) - s * b + b) * quantumBinomial q s b) •
        (x (N - s) * y * x s) = 0 := fun b hb =>
    have hb := mem_range.1 hb
    sum_mul_apply_eq_zero hq₀ hx hN' hb (hy (N - b) (Nat.sub_le _ _) (by omega))
  have h2 := sum_eq_zero h1
  rw [sum_comm] at h2
  simp only [← sum_smul, sum_coeff hq hl] at h2
  -- Only the multiples of `l` remain.
  simp only [ite_smul, zero_smul] at h2
  rw [sum_range_succ, hN, sum_range_mul_ite_dvd (fun s => (-1 : K) ^ (s / l) •
    (x (l * (c + 1) - s) * y * x s)) hl, ite_eq_left (dvd_mul_right l (c + 1))] at h2
  simp only [Nat.mul_div_cancel_left _ hl, ← Nat.mul_sub] at h2
  rwa [sum_range_succ]

end TauCeti
