/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Basic facts about `ZMod`

* `ZMod.zero_ne_one'`: the residues `0` and `1` modulo `m + 2` are distinct, without a
  `Fact (1 < m + 2)` instance in context. It names the pair of distinct indices `0, 1` of
  `ZMod (m + 2)` inside statements, such as the transvection `x₀₁` of a matrix group indexed by
  `ZMod (m + 2)`.
* `ZMod.sign_addRight_one`: the shift `i ↦ i + 1` of `ZMod n` is a cycle of length `n`, so its
  sign is `(-1) ^ (n - 1)`. Mathlib computes this sign only for `finRotate n` on `Fin n`
  (`sign_finRotate`); the proof transports that along `ZMod.finEquiv`.
* `ZMod.natCast_pow_eq_one`: for `0 < n`, the residue of `n` modulo `n ^ k - 1` is a `k`-th root
  of unity, a specialisation of `ZMod.natCast_self` to the modulus `n ^ k - 1`.
* `ZMod.addOrderOf_natCast_mul`: cancelling a common factor `n` from the residue and the
  modulus, `c * n` has additive order `m / gcd (m, c)` modulo `m * n`.
-/

public section

namespace ZMod

/-- The residues `0` and `1` modulo `m + 2` are distinct. -/
theorem zero_ne_one' (m : ℕ) : (0 : ZMod (m + 2)) ≠ 1 := by
  have : Fact (1 < m + 2) := ⟨by omega⟩
  exact zero_ne_one

/-- The shift `i ↦ i + 1` of `ZMod n` is a cycle of length `n`, so its sign is `(-1) ^ (n - 1)`. -/
theorem sign_addRight_one (n : ℕ) [NeZero n] :
    Equiv.Perm.sign (Equiv.addRight (1 : ZMod n)) = (-1) ^ (n - 1) := by
  have h : (ZMod.finEquiv n).toEquiv.permCongr (finRotate n) = Equiv.addRight 1 := by
    ext i
    simp [Equiv.permCongr_apply, finRotate_apply]
  rw [← h, Equiv.Perm.sign_permCongr, sign_finRotate]

/-- For `0 < n`, the residue of `n` modulo `n ^ k - 1` satisfies `n ^ k = 1`. For `1 < n`,
`TauCeti.ZMod.orderOf_natCast_pow_sub_one` computes the exact order `k`. -/
theorem natCast_pow_eq_one {n : ℕ} (hn : 0 < n) (k : ℕ) : (n : ZMod (n ^ k - 1)) ^ k = 1 := by
  have h := natCast_self (n ^ k - 1)
  rwa [Nat.cast_sub (Nat.one_le_pow k n hn), Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h

/-- Cancelling a common factor `n` from the residue and the modulus in `ZMod.addOrderOf_coe`, the
residue of `c * n` modulo `m * n` has additive order `m / gcd (m, c)`. -/
theorem addOrderOf_natCast_mul (c : ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    addOrderOf ((c * n : ℕ) : ZMod (m * n)) = m / m.gcd c := by
  rw [addOrderOf_coe _ (mul_ne_zero hm hn), Nat.gcd_mul_right,
    Nat.mul_div_mul_right _ _ (Nat.pos_of_ne_zero hn)]

end ZMod
