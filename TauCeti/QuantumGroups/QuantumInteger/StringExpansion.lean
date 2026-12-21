/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.CommutatorString

/-!
# Moving a divided power to the left across an element

Let `z^(m)` be the divided powers of an element `z` of an algebra, let `w` be another element, and
let `Cᵣ` be the iterated `q`-commutators of `z` with `w` (`TauCeti.qCommString`). This file proves
`w z^(m) = ∑ᵣ (-1)ʳ q^(-m a - r (m - 1)) z^(m - r) Cᵣ`. It is the inverse of the definition of the
`Cᵣ`, and rewrites a product with the divided power on the right as a combination of products with a
divided power on the left.

## Main result

* `TauCeti.mul_quantumDividedPower_eq_sum_qCommString`.
-/

public section

open Finset

namespace TauCeti

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- `[m + 1] = q⁻ʳ [m + 1 - r] + q^(m + 1 - r) [r]`, multiplied by the coefficient of the
expansion of `w z^(m + 1)`. -/
private theorem stringCoeff_succ {q : K} (hq : q ≠ 0) (a : ℤ) (m r : ℕ) :
    quantumInteger q ((m : ℤ) + 1) * ((-1) ^ r * q ^ (-((m + 1 : ℕ) * a) - r * ((m + 1 : ℕ) - 1))) =
      (-1) ^ r * q ^ (-(m * a) - r * (m - 1)) * q ^ (-(a + 2 * r)) *
          quantumInteger q ((m : ℤ) + 1 - r) +
        (-1) ^ r * q ^ (-(m * a) - (r - 1) * (m - 1)) * q ^ (-(a + 2 * (r - 1))) *
          quantumInteger q r := by
  have h := quantumInteger_add q ((m : ℤ) + 1 - r) r
  rw [sub_add_cancel] at h
  rw [h]
  have h1 : q ^ (-(r : ℤ)) * q ^ (-(((m + 1 : ℕ) : ℤ) * a) - r * ((m + 1 : ℕ) - 1)) =
      q ^ (-(m * a) - r * (m - 1)) * q ^ (-(a + 2 * r)) := by
    rw [← zpow_add₀ hq, ← zpow_add₀ hq]
    congr 1
    push_cast
    ring
  have h2 : q ^ ((m : ℤ) + 1 - r) * q ^ (-(((m + 1 : ℕ) : ℤ) * a) - r * ((m + 1 : ℕ) - 1)) =
      q ^ (-(m * a) - (r - 1) * (m - 1)) * q ^ (-(a + 2 * (r - 1))) := by
    rw [← zpow_add₀ hq, ← zpow_add₀ hq]
    congr 1
    push_cast
    ring
  linear_combination (-1) ^ r * quantumInteger q ((m : ℤ) + 1 - r) * h1 +
    (-1) ^ r * quantumInteger q r * h2

/-- **Moving a divided power to the left**: `w z^(m)` is a combination of the products
`z^(m - r) Cᵣ`, where the `Cᵣ` are the iterated `q`-commutators of `z` with `w`. -/
theorem mul_quantumDividedPower_eq_sum_qCommString {q : K} (a : ℤ) (z w : A) {m : ℕ}
    (hm : quantumFactorial q m ≠ 0) :
    w * quantumDividedPower q z m = ∑ r ∈ range (m + 1),
      ((-1) ^ r * q ^ (-(m * a) - r * (m - 1)) : K) •
        (quantumDividedPower q z (m - r) * qCommString q a z w r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hq := ne_zero_of_quantumFactorial_ne_zero (Nat.succ_ne_zero m) hm
    have hm0 : quantumInteger q ((m : ℤ) + 1) ≠ 0 := by
      rw [quantumFactorial_succ] at hm
      exact right_ne_zero_of_mul hm
    have hterm : ∀ r ∈ range (m + 1), quantumDividedPower q z (m - r) * qCommString q a z w r * z =
        q ^ (-(a + 2 * r)) • (quantumInteger q ((m : ℤ) + 1 - r) •
          (quantumDividedPower q z (m + 1 - r) * qCommString q a z w r) -
            quantumInteger q ((r : ℤ) + 1) •
              (quantumDividedPower q z (m - r) * qCommString q a z w (r + 1))) := fun r hr => by
      have hr' : r ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hr)
      have hC := mul_qCommString_sub (a := a) z w
        (quantumFactorial_ne_zero_of_le (Nat.succ_le_succ hr') hm)
      have hz := quantumDividedPower_mul_self z
        (quantumFactorial_ne_zero_of_le (show m - r + 1 ≤ m + 1 by omega) hm)
      rw [Nat.cast_sub hr', sub_add_eq_add_sub, ← Nat.sub_add_comm hr'] at hz
      rw [← mul_smul_comm (quantumInteger q ((r : ℤ) + 1)), ← hC, ← smul_mul_assoc, ← hz, mul_sub,
        mul_assoc _ z, sub_sub_cancel, mul_smul_comm, smul_smul, ← zpow_add₀ hq, neg_add_cancel,
        zpow_zero, one_smul, mul_assoc]
    apply smul_right_injective A hm0
    simp only
    rw [← mul_smul_comm, ← quantumDividedPower_mul_self z hm, ← mul_assoc,
      ih (quantumFactorial_ne_zero_of_le (Nat.le_succ m) hm), sum_mul, smul_sum]
    simp only [smul_smul, stringCoeff_succ hq, add_smul, sum_add_distrib]
    rw [sum_range_succ _ (m + 1), sum_range_succ' _ (m + 1)]
    simp only [Nat.cast_add, Nat.cast_one, sub_self, quantumInteger_zero, mul_zero, zero_smul,
      add_zero, Nat.cast_zero, add_sub_cancel_right, Nat.add_sub_add_right, ← sum_add_distrib]
    refine sum_congr rfl fun r hr => ?_
    rw [smul_mul_assoc, hterm r hr, smul_smul, smul_sub, smul_smul, smul_smul, sub_eq_add_neg,
      ← neg_smul, pow_succ]
    congr 2
    ring

end TauCeti
