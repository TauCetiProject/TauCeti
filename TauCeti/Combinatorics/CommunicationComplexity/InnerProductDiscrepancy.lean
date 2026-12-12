/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import TauCeti.Combinatorics.CommunicationComplexity.Discrepancy
public import TauCeti.Combinatorics.CommunicationComplexity.InnerProduct

/-!
# Public-coin communication complexity of inner product

Lindsey's lemma bounds every rectangle sum of the signs of inner product. Normalizing by
the number of pairs gives the Chor–Goldreich discrepancy bound under the uniform input
distribution. The public-coin discrepancy method then bounds the success probability
of a protocol in terms of its depth.

## References

* Mark Bun, *Lecture Notes 5: Discrepancy*, CAS CS 591 B, Boston University, Fall 2019,
  p. 4 and Theorem 8.
-/

public section

namespace TauCeti.CommunicationComplexity

open Finset

/-- The uniform discrepancy of the inner product of two `n`-bit strings is at most
`1 / √(2 ^ n)`. -/
theorem discrepancy_innerProduct_le (n : ℕ) :
    discrepancy (fun _ => 1 / 4 ^ n) (innerProduct n) ≤ 1 / √(2 ^ n) := by
  refine discrepancy_le_iff.mpr fun A B => ?_
  have hcard (S : Finset (Fin n → Bool)) : (#S : ℝ) ≤ 2 ^ n := by
    exact_mod_cast (show #S ≤ 2 ^ n by simpa using S.card_le_univ)
  rw [← mul_sum, sum_product, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 4 ^ n),
    one_div, inv_mul_le_iff₀ (by positivity), ← mul_div_assoc, mul_one,
    le_div_iff₀ (by positivity)]
  calc
    _ ≤ √(#A * #B * 2 ^ n) * √(2 ^ n) :=
      mul_le_mul_of_nonneg_right (abs_sum_boolSign_innerProduct_le A B) (Real.sqrt_nonneg _)
    _ ≤ √(2 ^ n * 2 ^ n * 2 ^ n) * √(2 ^ n) := by
      gcongr <;> apply hcard
    _ = (4 : ℝ) ^ n := by
      rw [← Real.sqrt_mul (by positivity), show (4 : ℝ) = 2 * 2 by norm_num, mul_pow,
        mul_assoc (2 ^ n * 2 ^ n) (2 ^ n) (2 ^ n), ← sq, Real.sqrt_sq (by positivity)]

/-- A public-coin protocol computing inner product with worst-case error probability `ε`
and depth at most `d` must satisfy `(1 - 2ε) √(2 ^ n) ≤ 2 ^ d`. -/
theorem one_sub_two_mul_mul_sqrt_le_of_innerProduct {ι : Type*} [Fintype ι] {n : ℕ}
    (ps : ι → Protocol (Fin n → Bool) (Fin n → Bool) Bool) {w : ι → ℝ}
    (hw₀ : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) {d : ℕ} (hd : ∀ i, (ps i).depth ≤ d)
    {ε : ℝ} (hε : ∀ x y, ∑ i with (ps i).eval x y ≠ innerProduct n x y, w i ≤ ε) :
    (1 - 2 * ε) * √(2 ^ n) ≤ 2 ^ d := by
  have hμ : ∑ _ : (Fin n → Bool) × (Fin n → Bool), (1 / 4 ^ n : ℝ) = 1 := by
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num, mul_one_div, div_self (by positivity)]
  rw [← le_div_iff₀ (by positivity), ← mul_one_div]
  exact (one_sub_two_mul_le_two_pow_mul_discrepancy_of_publicCoin ps hw₀ hw hd hε
    (fun _ => by positivity) hμ).trans
    (mul_le_mul_of_nonneg_left (discrepancy_innerProduct_le n) (by positivity))

end TauCeti.CommunicationComplexity
