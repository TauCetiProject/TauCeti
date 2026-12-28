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
`[l - r]_q = -q^l [r]_q` for every integer `r`. It follows that
`[l - 1 - j choose r]_q = (-q^l)^r [j + r choose r]_q` for `j < l` and `[r]_q! ≠ 0`. If `q²` is a
primitive `l`-th root of unity, then `[r]_q! ≠ 0` for every `r < l`.

## Main results

* `TauCeti.quantumInteger_natCast_add_of_sq_pow_eq_one`: `[l + r]_q = q^l [r]_q`.
* `TauCeti.quantumInteger_natCast_sub_of_sq_pow_eq_one`: `[l - r]_q = -q^l [r]_q`.
* `TauCeti.quantumBinomial_sub_one_sub_of_sq_pow_eq_one`:
  `[l - 1 - j choose r]_q = (-q^l)^r [j + r choose r]_q` when `[r]_q! ≠ 0`.
* `IsPrimitiveRoot.quantumBinomial_sub_one_sub`: the same for `r < l`, when `q²` is a primitive
  `l`-th root of unity.
-/

public section

namespace TauCeti

variable {K : Type*} [Field K] {q : K} {l : ℕ}

/-- `[l + r]_q = q^l [r]_q` when `(q²)^l = 1`. -/
theorem quantumInteger_natCast_add_of_sq_pow_eq_one (h : (q ^ 2) ^ l = 1) (r : ℤ) :
    quantumInteger q (l + r) = q ^ l * quantumInteger q r := by
  have hinv : (q ^ l)⁻¹ = q ^ l :=
    inv_eq_of_mul_eq_one_left (by rwa [← pow_two, pow_right_comm])
  have hl : quantumInteger q l = 0 := by
    rw [quantumInteger_def, zpow_neg, zpow_natCast, hinv, sub_self, zero_div]
  rw [quantumInteger_add, zpow_natCast, hl, mul_zero, add_zero]

/-- `[l - r]_q = -q^l [r]_q` when `(q²)^l = 1`. -/
theorem quantumInteger_natCast_sub_of_sq_pow_eq_one (h : (q ^ 2) ^ l = 1) (r : ℤ) :
    quantumInteger q (l - r) = -q ^ l * quantumInteger q r := by
  rw [sub_eq_add_neg, quantumInteger_natCast_add_of_sq_pow_eq_one h, quantumInteger_neg, mul_neg,
    neg_mul]

/-- `[l - 1 - j choose r]_q = (-q^l)^r [j + r choose r]_q` when `(q²)^l = 1`, `j < l` and
`[r]_q! ≠ 0`. -/
theorem quantumBinomial_sub_one_sub_of_sq_pow_eq_one (h : (q ^ 2) ^ l = 1) {j r : ℕ} (hj : j < l)
    (hr : quantumFactorial q r ≠ 0) :
    quantumBinomial q (l - 1 - j) r = (-q ^ l) ^ r * quantumBinomial q (j + r) r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [quantumFactorial_succ] at hr
    have hr₁ := quantumInteger_natCast_sub_of_sq_pow_eq_one h ((j + r + 1 : ℕ) : ℤ)
    rw [show (l : ℤ) - ((j + r + 1 : ℕ) : ℤ) = ((l - 1 - j : ℕ) : ℤ) - r by omega,
      Nat.cast_succ] at hr₁
    refine mul_right_cancel₀ (right_ne_zero_of_mul hr) ?_
    rw [quantumBinomial_succ_right_eq, ih (left_ne_zero_of_mul hr), hr₁, ← add_assoc, pow_succ]
    linear_combination -(-q ^ l) ^ r * -q ^ l * quantumBinomial_succ_succ_mul q (j + r) r

/-- `[l - 1 - j choose r]_q = (-q^l)^r [j + r choose r]_q` for `j, r < l`, when `q²` is a primitive
`l`-th root of unity. Both sides vanish when `l ≤ j + r`. -/
theorem _root_.IsPrimitiveRoot.quantumBinomial_sub_one_sub (hq : IsPrimitiveRoot (q ^ 2) l)
    {j r : ℕ} (hj : j < l) (hr : r < l) :
    quantumBinomial q (l - 1 - j) r = (-q ^ l) ^ r * quantumBinomial q (j + r) r :=
  quantumBinomial_sub_one_sub_of_sq_pow_eq_one hq.pow_eq_one hj
    ((quantumFactorial_ne_zero_iff_lt hq (by omega)).mpr hr)

end TauCeti
