/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Twisted periodicity of powers of a solution of `z ^ n = (−1) ^ c`

If `z ^ n = (−1) ^ c` then the powers `z ^ i`, `i : Fin n`, are periodic up to the sign `(−1) ^ c`
at the seam: moving the index by `± 1` on `Fin n` multiplies `z ^ i` by `z ^ {± 1}` once the sign
`(−1) ^ c` is inserted where the index wraps around.

## Main statements

* `TauCeti.ne_zero_of_pow_eq_neg_one_pow`: a solution of `z^n = (−1)^c` with `n ≠ 0` is nonzero.
* `TauCeti.pow_val_add_one_mul_twist`, `TauCeti.pow_val_sub_one_mul_twist`: twisted periodicity,
  `z^{i ± 1}` on `Fin n` with the sign `(−1)^c` at the seam is `z^{±1} z^i` when `z^n = (−1)^c`.
-/

public section

namespace TauCeti

/-- A solution of `z^n = (−1)^c` with `n ≠ 0` is nonzero. -/
theorem ne_zero_of_pow_eq_neg_one_pow {R : Type*} [Ring R] [Nontrivial R] {n c : ℕ} {z : R}
    (hn : n ≠ 0) (hz : z ^ n = (-1) ^ c) : z ≠ 0 :=
  ne_zero_pow hn (hz ▸ neg_one_pow_ne_zero c)

/-- Raising `z` to the index `i + 1` of `Fin n`, multiplied by the twist sign, multiplies
`z^i` by `z` when `z^n = (−1)^c`. -/
theorem pow_val_add_one_mul_twist {R : Type*} [Ring R] {n c : ℕ} [NeZero n] {z : R}
    (hz : z ^ n = (-1) ^ c) (i : Fin n) :
    (if (i : ℕ) + 1 = n then (-1) ^ c else 1) * z ^ ((i + 1 : Fin n) : ℕ) = z * z ^ (i : ℕ) := by
  have hv := Fin.val_add i 1
  rw [Fin.val_one', Nat.add_mod_mod] at hv
  split_ifs with h
  · rw [hv, h, Nat.mod_self, pow_zero, mul_one, ← pow_succ', ← hz]
    exact congrArg (z ^ ·) h.symm
  · rw [hv, Nat.mod_eq_of_lt (lt_of_le_of_ne i.isLt h), one_mul, pow_succ']

/-- Lowering the index `i` of `Fin n` by one, multiplied by the twist sign at `i = 0`, multiplies
`z^i` by `z⁻¹` when `z^n = (−1)^c`. -/
theorem pow_val_sub_one_mul_twist {K : Type*} [Field K] {n c : ℕ} [NeZero n] {z : K}
    (hz : z ^ n = (-1) ^ c) (i : Fin n) :
    (if (i : ℕ) = 0 then (-1) ^ c else 1) * z ^ ((i - 1 : Fin n) : ℕ) = z⁻¹ * z ^ (i : ℕ) := by
  have hz0 := ne_zero_of_pow_eq_neg_one_pow (NeZero.ne n) hz
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  rw [Fin.coe_sub_one]
  by_cases h : i = 0
  · -- `i - 1` wraps around to the last index `m`, and `z^m (−1)^c = z⁻¹` since `z^{m+1} = (−1)^c`
    subst h
    have hsq : ((-1 : K) ^ c) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    simp only [Fin.val_zero, ite_true, pow_zero, mul_one]
    exact eq_inv_of_mul_eq_one_left (by linear_combination (-1 : K) ^ c * hz + hsq)
  · -- otherwise `z^i = z z^{i-1}`
    have hi : (i : ℕ) ≠ 0 := Fin.val_ne_zero_iff.2 h
    rw [ite_eq_right hi, ite_eq_right h, one_mul, eq_comm, inv_mul_eq_iff_eq_mul₀ hz0, ← pow_succ',
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hi)]

end TauCeti
