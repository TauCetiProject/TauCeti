/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Factorial
import TauCeti.QuantumGroups.QuantumInteger.Absorption
import Mathlib.Tactic.LinearCombination

/-!
# Reflection of quantum integers and Gaussian binomials at a root of unity

Let `q` be an element of a field and `l` a natural number with `(q²)^l = 1`, so that `q^l` is `1` or
`-1`. Then the symmetric quantum integers satisfy `[l + r]_q = q^l [r]_q` and
`[l - r]_q = -q^l [r]_q` for every integer `r`. If `q²` is a primitive `l`-th root of unity, it
follows that `[l - 1 - j choose r]_q = (-q^l)^r [j + r choose r]_q` for `j, r < l`.

## Main results

* `TauCeti.quantumInteger_natCast_add_of_sq_pow_eq_one`: `[l + r]_q = q^l [r]_q`.
* `TauCeti.quantumInteger_natCast_sub_of_sq_pow_eq_one`: `[l - r]_q = -q^l [r]_q`.
* `TauCeti.quantumBinomial_sub_one_sub_of_isPrimitiveRoot`:
  `[l - 1 - j choose r]_q = (-q^l)^r [j + r choose r]_q`.
-/

public section

namespace TauCeti

variable {K : Type*} [Field K] {q : K} {l : ℕ}

/-- `[l + r]_q = q^l [r]_q` when `(q²)^l = 1`. -/
theorem quantumInteger_natCast_add_of_sq_pow_eq_one (h : (q ^ 2) ^ l = 1) (r : ℤ) :
    quantumInteger q (l + r) = q ^ l * quantumInteger q r := by
  obtain rfl | hl := eq_or_ne l 0
  · simp
  have hq : q ≠ 0 := ne_zero_pow two_ne_zero (left_ne_zero_of_mul_eq_one
    (by rwa [← pow_succ', Nat.sub_one_add_one hl] : q ^ 2 * (q ^ 2) ^ (l - 1) = 1))
  have hinv : (q ^ l)⁻¹ = q ^ l :=
    inv_eq_of_mul_eq_one_left (by rwa [← pow_two, pow_right_comm])
  rw [quantumInteger_def, quantumInteger_def, neg_add, zpow_add₀ hq, zpow_add₀ hq, zpow_neg,
    zpow_natCast, hinv]
  ring

/-- `[l - r]_q = -q^l [r]_q` when `(q²)^l = 1`. -/
theorem quantumInteger_natCast_sub_of_sq_pow_eq_one (h : (q ^ 2) ^ l = 1) (r : ℤ) :
    quantumInteger q (l - r) = -q ^ l * quantumInteger q r := by
  rw [sub_eq_add_neg, quantumInteger_natCast_add_of_sq_pow_eq_one h, quantumInteger_neg, mul_neg,
    neg_mul]

/-- `[l - 1 - j choose r]_q = (-q^l)^r [j + r choose r]_q` for `j, r < l`, when `q²` is a primitive
`l`-th root of unity. Both sides vanish when `l ≤ j + r`. -/
theorem quantumBinomial_sub_one_sub_of_isPrimitiveRoot (hq : IsPrimitiveRoot (q ^ 2) l) {j r : ℕ}
    (hj : j < l) (hr : r < l) :
    quantumBinomial q (l - 1 - j) r = (-q ^ l) ^ r * quantumBinomial q (j + r) r := by
  have hfac {n : ℕ} : quantumFactorial q n ≠ 0 ↔ n < l :=
    quantumFactorial_ne_zero_iff_lt hq (by omega)
  obtain h | h := lt_or_ge (j + r) l
  · clear hr
    induction r with
    | zero => simp
    | succ r ih =>
      have h0 := quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero
        (hfac.mpr (by omega : r + 1 < l))
      refine mul_right_cancel₀ h0 ?_
      have h₁ := quantumInteger_natCast_sub_of_sq_pow_eq_one hq.pow_eq_one ((j + r + 1 : ℕ) : ℤ)
      rw [show (l : ℤ) - ((j + r + 1 : ℕ) : ℤ) = ((l - 1 - j : ℕ) : ℤ) - r by omega,
        Nat.cast_succ] at h₁
      rw [quantumBinomial_succ_right_eq, ih (by omega), h₁, ← add_assoc, pow_succ]
      linear_combination -(-q ^ l) ^ r * -q ^ l * quantumBinomial_succ_succ_mul q (j + r) r
  · have h0 : quantumBinomial q (j + r) r = 0 := by
      have h1 := quantumBinomial_mul_quantumFactorial_mul_quantumFactorial q (Nat.le_add_left r j)
      rw [Nat.add_sub_cancel, not_not.mp (hfac.not.mpr h.not_gt)] at h1
      exact ((mul_eq_zero.mp h1).resolve_right (hfac.mpr hj)
        |> mul_eq_zero.mp).resolve_right (hfac.mpr hr)
    rw [quantumBinomial_eq_zero_of_lt q (by omega), h0, mul_zero]

end TauCeti
