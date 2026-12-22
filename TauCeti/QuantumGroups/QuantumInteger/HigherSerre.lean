/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Factorial

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Higher-order quantum Serre relations

Let `x`, `z` be elements of an algebra over a field, with quantum divided powers `z^(r)`. Suppose
the quantum Serre relation of length `n ≥ 1` holds:

  `∑_(r ≤ n) (-1)^r z^(r) x z^(n-r) = 0`.

It expresses `x z^(n)` through the products `z^(n-s) x z^(s)` with `s < n`. This file proves that
the same bound on `s` holds for all higher divided powers: for `m ≥ n`,

  `x z^(m) = ∑_(s < n) (-1)^(n-1-s) [m-1-s choose n-1-s] z^(m-s) x z^(s)`,

and the mirror image of this formula. The coefficients are integral, so the formula specializes to
roots of unity.

## Main results

* `TauCeti.mul_quantumDividedPower_eq_sum_of_serre`: the formula for `x z^(m)`.
* `TauCeti.quantumDividedPower_mul_eq_sum_of_serre`: the formula for `z^(m) x`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 7.
-/

public section

open Finset

namespace TauCeti

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- `[p + s + 1][t + 1] + [s][p - t] = [t + s + 1][p + 1]`. -/
private theorem quantumInteger_exchange {q : K} (hq : q ≠ 0) (p s t : ℤ) :
    quantumInteger q (p + s + 1) * quantumInteger q (t + 1) +
        quantumInteger q s * quantumInteger q (p - t) =
      quantumInteger q (t + s + 1) * quantumInteger q (p + 1) := by
  simp only [quantumInteger_def, div_mul_div_comm, ← add_div, neg_add, sub_eq_add_neg,
    zpow_add₀ hq, zpow_neg, zpow_one]
  congr 1
  have h1 := zpow_ne_zero p hq
  have h2 := zpow_ne_zero s hq
  have h3 := zpow_ne_zero t hq
  field_simp
  ring

/-- `[p + 1 choose t + 1] [t + 1] = [p + 1] [p choose t]`. -/
private theorem quantumBinomial_succ_succ_mul (q : K) (p t : ℕ) :
    quantumBinomial q (p + 1) (t + 1) * quantumInteger q (t + 1) =
      quantumInteger q (p + 1) * quantumBinomial q p t := by
  have h := quantumBinomial_succ_right_eq q p t
  rw [quantumBinomial_succ_succ_zpow, add_mul, mul_assoc _ (quantumBinomial q p (t + 1)), h]
  have ha := quantumInteger_add q ((p : ℤ) - t) ((t : ℤ) + 1)
  rw [show (p : ℤ) - t + (t + 1) = p + 1 by ring] at ha
  rw [ha]
  ring

/-- The identity between the coefficients of consecutive relations. -/
private theorem serre_coeff_step {q : K} (hq : q ≠ 0) (p s t : ℕ)
    (ht : quantumInteger q ((t : ℤ) + 1) ≠ 0) :
    quantumInteger q ((p : ℤ) + s + 1) * quantumBinomial q p t =
      quantumInteger q ((t : ℤ) + s + 1) * quantumBinomial q (p + 1) (t + 1) -
        quantumBinomial q p (t + 1) * quantumInteger q s := by
  refine mul_right_cancel₀ ht ?_
  linear_combination quantumBinomial q p t * quantumInteger_exchange hq p s t -
    quantumInteger q ((t : ℤ) + s + 1) * quantumBinomial_succ_succ_mul q p t +
    quantumInteger q s * quantumBinomial_succ_right_eq q p t

variable {q : K} {x z : A} {n : ℕ}

/-- The Serre relation of length `n`, solved for `x z^(n)`. -/
private theorem mul_quantumDividedPower_eq_sum_of_serre_self
    (h : ∑ r ∈ range (n + 1), (-1 : K) ^ r •
      (quantumDividedPower q z r * x * quantumDividedPower q z (n - r)) = 0) :
    x * quantumDividedPower q z n = ∑ s ∈ range n, (-1 : K) ^ (n - 1 - s) •
      (quantumDividedPower q z (n - s) * x * quantumDividedPower q z s) := by
  rw [sum_range_succ', pow_zero, one_smul, quantumDividedPower_zero, one_mul, Nat.sub_zero,
    add_comm, ← eq_neg_iff_add_eq_zero, ← sum_range_reflect, ← sum_neg_distrib] at h
  refine h.trans (sum_congr rfl fun s hs => ?_)
  have hs := mem_range.1 hs
  rw [show n - 1 - s + 1 = n - s by omega, show n - (n - s) = s by omega, ← neg_smul]
  congr 1
  rw [show n - s = n - 1 - s + 1 by omega, pow_succ]
  ring

/-- The term `s = n - 1` of the induction step, rewritten by the relation of length `n`. -/
private theorem quantumDividedPower_mul_mul_eq_sum_of_serre
    (h : ∑ r ∈ range (n + 1), (-1 : K) ^ r •
      (quantumDividedPower q z r * x * quantumDividedPower q z (n - r)) = 0)
    {m : ℕ} (hnm : n ≤ m) (hm : quantumFactorial q m ≠ 0) :
    quantumDividedPower q z (m - n) * x * quantumDividedPower q z n = ∑ s ∈ range n,
      ((-1 : K) ^ (n - 1 - s) * quantumBinomial q (m - s) (n - s)) •
        (quantumDividedPower q z (m - s) * x * quantumDividedPower q z s) := by
  rw [mul_assoc, mul_quantumDividedPower_eq_sum_of_serre_self h, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hs := mem_range.1 hs
  have hms : m - n + (n - s) = m - s := by omega
  rw [mul_smul_comm, mul_assoc, ← mul_assoc, quantumDividedPower_mul_quantumDividedPower z
    (hms ▸ quantumFactorial_ne_zero_of_le (by omega) hm), hms, smul_mul_assoc, smul_smul,
    ← quantumBinomial_symm q (by omega : n - s ≤ m - s), show m - s - (n - s) = m - n by omega,
    mul_assoc]

/-- **The higher-order quantum Serre relations.** If the quantum Serre relation of length `n ≥ 1`
holds for `z` and `x`, then for `m ≥ n` the product `x z^(m)` is a combination of the products
`z^(m-s) x z^(s)` with `s < n`. -/
theorem mul_quantumDividedPower_eq_sum_of_serre (hn : 1 ≤ n)
    (h : ∑ r ∈ range (n + 1), (-1 : K) ^ r •
      (quantumDividedPower q z r * x * quantumDividedPower q z (n - r)) = 0)
    {m : ℕ} (hnm : n ≤ m) (hm : quantumFactorial q m ≠ 0) :
    x * quantumDividedPower q z m = ∑ s ∈ range n,
      ((-1 : K) ^ (n - 1 - s) * quantumBinomial q (m - 1 - s) (n - 1 - s)) •
        (quantumDividedPower q z (m - s) * x * quantumDividedPower q z s) := by
  induction m, hnm using Nat.le_induction with
  | base =>
    simpa using mul_quantumDividedPower_eq_sum_of_serre_self h
  | succ m hnm ih =>
    have hq : q ≠ 0 := ne_zero_of_quantumFactorial_ne_zero (Nat.succ_ne_zero m) hm
    have hint {k : ℕ} (hk : k ≤ m) : quantumInteger q ((k : ℤ) + 1) ≠ 0 := fun h0 =>
      quantumFactorial_ne_zero_of_le (Nat.succ_le_succ hk) hm (by
        rw [quantumFactorial_succ, h0, mul_zero])
    have hle {k : ℕ} (hk : k ≤ m + 1) := quantumFactorial_ne_zero_of_le hk hm
    -- Multiply the relation for `m` by `z` on the right.
    have key : quantumInteger q ((m : ℤ) + 1) • (x * quantumDividedPower q z (m + 1)) =
        ∑ s ∈ range n, ((-1 : K) ^ (n - 1 - s) * quantumBinomial q (m - 1 - s) (n - 1 - s) *
          quantumInteger q ((s : ℤ) + 1)) •
            (quantumDividedPower q z (m - s) * x * quantumDividedPower q z (s + 1)) := by
      rw [← mul_smul_comm, ← quantumDividedPower_mul_self z hm, ← mul_assoc, ih (hle (by omega)),
        sum_mul]
      refine sum_congr rfl fun s hs => ?_
      have := mem_range.1 hs
      rw [smul_mul_assoc, mul_assoc, quantumDividedPower_mul_self z (hle (by omega)),
        mul_smul_comm, smul_smul]
    let P (s : ℕ) := quantumDividedPower q z (m + 1 - s) * x * quantumDividedPower q z s
    let g (s : ℕ) := ((-1 : K) ^ (n - s) * quantumBinomial q (m - s) (n - s) *
      quantumInteger q s) • P s
    refine smul_right_injective A (hint le_rfl) (key.trans ?_)
    have hshift : ∑ s ∈ range n, ((-1 : K) ^ (n - 1 - s) *
        quantumBinomial q (m - 1 - s) (n - 1 - s) * quantumInteger q ((s : ℤ) + 1)) •
          (quantumDividedPower q z (m - s) * x * quantumDividedPower q z (s + 1)) =
        ∑ s ∈ range n, g s + quantumInteger q n • P n := by
      have h0 : g 0 = 0 := by simp [g]
      have h1 : g n = quantumInteger q n • P n := by simp [g]
      rw [← h1, ← sum_range_succ, sum_range_succ', h0, add_zero]
      refine sum_congr rfl fun s _ => ?_
      simp only [g, P, Nat.cast_add, Nat.cast_one, show n - (s + 1) = n - 1 - s by omega,
        show m - (s + 1) = m - 1 - s by omega, show m + 1 - (s + 1) = m - s by omega]
    have hPn : P n = _ := quantumDividedPower_mul_mul_eq_sum_of_serre h (by omega) hm
    beta_reduce
    rw [hshift, hPn, smul_sum, smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun s hs => ?_
    have hs := mem_range.1 hs
    obtain ⟨t, rfl⟩ : ∃ t, n = t + s + 1 := ⟨n - 1 - s, by omega⟩
    obtain ⟨p, rfl⟩ : ∃ p, m = p + s := ⟨m - s, by omega⟩
    have hc := serre_coeff_step hq p s t (hint (by omega))
    simp only [g, P, smul_smul, ← add_smul, show t + s + 1 - s = t + 1 by omega,
      show p + s - s = p by omega, show t + s + 1 - 1 - s = t by omega,
      show p + s + 1 - 1 - s = p by omega, show p + s + 1 - s = p + 1 by omega]
    congr 1
    push_cast
    rw [pow_succ]
    linear_combination -(-1 : K) ^ t * hc

/-- **The higher-order quantum Serre relations**, mirror image: for `m ≥ n` the product `z^(m) x` is
a combination of the products `z^(s) x z^(m-s)` with `s < n`. -/
theorem quantumDividedPower_mul_eq_sum_of_serre (hn : 1 ≤ n)
    (h : ∑ r ∈ range (n + 1), (-1 : K) ^ r •
      (quantumDividedPower q z r * x * quantumDividedPower q z (n - r)) = 0)
    {m : ℕ} (hnm : n ≤ m) (hm : quantumFactorial q m ≠ 0) :
    quantumDividedPower q z m * x = ∑ s ∈ range n,
      ((-1 : K) ^ (n - 1 - s) * quantumBinomial q (m - 1 - s) (n - 1 - s)) •
        (quantumDividedPower q z s * x * quantumDividedPower q z (m - s)) := by
  have h' := mul_quantumDividedPower_eq_sum_of_serre (q := q) (x := MulOpposite.op x)
    (z := MulOpposite.op z) hn (MulOpposite.unop_injective (by
      rw [unop_sum_neg_one_pow_smul_quantumDividedPower_mul_mul, h, smul_zero,
        MulOpposite.unop_zero])) hnm hm
  simpa [Finset.unop_sum, mul_assoc] using congrArg MulOpposite.unop h'

end TauCeti
