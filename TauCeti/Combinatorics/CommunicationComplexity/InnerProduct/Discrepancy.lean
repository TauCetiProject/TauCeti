/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CommunicationComplexity.Discrepancy
public import TauCeti.Combinatorics.CommunicationComplexity.InnerProduct.Basic

/-!
# The discrepancy of the inner product function

Lindsey's lemma bounds the sum of the signs of the inner product function over a rectangle of
`n`-bit strings by `√(2 ^ n · 2 ^ n · 2 ^ n)`. Under the uniform distribution each pair has weight
`1 / 4 ^ n`, so the discrepancy of the inner product is at most `1 / √(2 ^ n) = 2 ^ (-n/2)`. The
discrepancy bound then shows that a public-coin protocol of depth `d` that errs with probability
at most `ε` on every input satisfies `(1 - 2 ε) · 2 ^ (n/2) ≤ 2 ^ d`: for a fixed `ε < 1/2` it
needs `n/2 - O(1)` bits. Both results are due to Chor and Goldreich.

## Main statements

* `TauCeti.CommunicationComplexity.discrepancy_innerProduct_le`: the discrepancy of the inner
  product under the uniform distribution is at most `1 / √(2 ^ n)`.
* `TauCeti.CommunicationComplexity.one_sub_two_mul_mul_sqrt_le_of_innerProduct`: the lower bound
  for public-coin protocols.

## References

* Troy Lee and Adi Shraibman, *Lower Bounds in Communication Complexity*, Foundations and Trends
  in Theoretical Computer Science 3(4), 2009, Theorem 4.9.
* Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, draft of January
  2007, Example 12.14.
* Mark Bun, *Lecture Notes 5: Discrepancy*, CAS CS 591 B (Communication Complexity), Boston
  University, Fall 2019, Lemma 5 and the discussion after it.
-/

public section

open Finset

namespace TauCeti.CommunicationComplexity

/-- Under the uniform distribution the inner product function of `n`-bit strings has discrepancy at
most `2 ^ (-n/2)`. -/
theorem discrepancy_innerProduct_le (n : ℕ) :
    discrepancy (fun _ => (1 / 4 ^ n : ℝ)) (innerProduct n) ≤ 1 / √(2 ^ n) := by
  refine discrepancy_le_iff.2 fun A B => ?_
  have hcard (S : Finset (Fin n → Bool)) : (#S : ℝ) ≤ 2 ^ n := by
    exact_mod_cast S.card_le_univ.trans_eq (by simp)
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  simp only [← mul_sum]
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc 1 / 4 ^ n * |∑ x ∈ A, ∑ y ∈ B, boolSign (innerProduct n x y)|
      ≤ 1 / 4 ^ n * √(2 ^ n * 2 ^ n * 2 ^ n) := by
        gcongr
        refine (abs_sum_boolSign_innerProduct_le A B).trans (Real.sqrt_le_sqrt ?_)
        gcongr <;> exact hcard _
    _ = 1 / √(2 ^ n) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity), h4]
        have hs : √(2 ^ n : ℝ) ^ 2 = 2 ^ n := Real.sq_sqrt (by positivity)
        rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
        linear_combination 2 ^ n * hs

/-- The **public-coin lower bound for the inner product**: if a probability distribution on a
finite family of protocols of depth at most `d` errs with probability at most `ε` on every input
of the inner product function of `n`-bit strings, then `(1 - 2 ε) · 2 ^ (n/2) ≤ 2 ^ d`. -/
theorem one_sub_two_mul_mul_sqrt_le_of_innerProduct {ι : Type*} [Fintype ι] {n : ℕ}
    (ps : ι → Protocol (Fin n → Bool) (Fin n → Bool) Bool) {w : ι → ℝ} (hw₀ : ∀ i, 0 ≤ w i)
    (hw : ∑ i, w i = 1) {d : ℕ} (hd : ∀ i, (ps i).depth ≤ d) {ε : ℝ}
    (hε : ∀ x y, ∑ i with (ps i).eval x y ≠ innerProduct n x y, w i ≤ ε) :
    (1 - 2 * ε) * √(2 ^ n) ≤ 2 ^ d := by
  have hμ : ∑ _q : (Fin n → Bool) × (Fin n → Bool), (1 / 4 ^ n : ℝ) = 1 := by
    have hcard : Fintype.card ((Fin n → Bool) × (Fin n → Bool)) = 4 ^ n := by
      simp [← mul_pow]
    simp [-Fintype.card_prod, hcard]
  have h := (one_sub_two_mul_le_two_pow_mul_discrepancy_of_publicCoin ps hw₀ hw hd hε
    (fun _ => by positivity) hμ).trans
      (mul_le_mul_of_nonneg_left (discrepancy_innerProduct_le n) (by positivity))
  rwa [mul_one_div, le_div_iff₀ (by positivity)] at h

end TauCeti.CommunicationComplexity
