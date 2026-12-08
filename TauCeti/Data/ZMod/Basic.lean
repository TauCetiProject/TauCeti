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
* `ZMod.val_sub_eq_ite`: the representative of a difference in terms of its two operands,
  accounting for wraparound at zero.
* `ZMod.sign_addRight_one`: the shift `i ↦ i + 1` of `ZMod n` is a cycle of length `n`, so its
  sign is `(-1) ^ (n - 1)`. Mathlib computes this sign only for `finRotate n` on `Fin n`
  (`sign_finRotate`); the proof transports that along `ZMod.finEquiv`.
* `ZMod.sub_one_nsmul_eq_neg`: `(n - 1) • i = -i` in `ZMod n` for `n ≠ 0`, the form in which
  inversion in a cyclic group of order `n` is the `(n - 1)`-st power.
-/

public section

namespace ZMod

/-- The residues `0` and `1` modulo `m + 2` are distinct. -/
theorem zero_ne_one' (m : ℕ) : (0 : ZMod (m + 2)) ≠ 1 := by
  have : Fact (1 < m + 2) := ⟨by omega⟩
  exact zero_ne_one

/-- The representative of subtraction wraps around exactly when the subtrahend's
representative is larger. -/
theorem val_sub_eq_ite {n : ℕ} [NeZero n] (a b : ZMod n) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else n + a.val - b.val := by
  split_ifs with h
  · exact val_sub h
  · have := val_lt a
    have := val_lt b
    have hv : n + a.val - b.val < n := by omega
    have he : n + a.val - b.val + b.val = n + a.val := by omega
    have hc : ((n + a.val - b.val : ℕ) : ZMod n) = a - b := by
      apply eq_sub_of_add_eq
      calc
        _ = ((n + a.val - b.val + b.val : ℕ) : ZMod n) := by simp
        _ = a := by rw [he, Nat.cast_add, natCast_self, zero_add, natCast_zmod_val]
    rw [← hc, val_natCast_of_lt hv]

/-- The shift `i ↦ i + 1` of `ZMod n` is a cycle of length `n`, so its sign is `(-1) ^ (n - 1)`. -/
theorem sign_addRight_one (n : ℕ) [NeZero n] :
    Equiv.Perm.sign (Equiv.addRight (1 : ZMod n)) = (-1) ^ (n - 1) := by
  have h : (ZMod.finEquiv n).toEquiv.permCongr (finRotate n) = Equiv.addRight 1 := by
    ext i
    simp [Equiv.permCongr_apply, finRotate_apply]
  rw [← h, Equiv.Perm.sign_permCongr, sign_finRotate]

/-- `(n - 1) • i = -i` in `ZMod n` for `n ≠ 0`: negation is the `(n - 1)`-st multiple. -/
theorem sub_one_nsmul_eq_neg {n : ℕ} [NeZero n] (i : ZMod n) : (n - 1) • i = -i := by
  rw [nsmul_eq_mul, Nat.cast_sub NeZero.one_le, natCast_self, Nat.cast_one, zero_sub, neg_one_mul]

end ZMod
