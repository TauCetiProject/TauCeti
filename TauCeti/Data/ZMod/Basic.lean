/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
* `ZMod.one_add_val_sub_one_sub`: `1 + (a - 1 - b).val` is `(a - b).val`, except at `a = b`,
  where it is the modulus itself.
* `ZMod.sign_addRight_one`: the shift `i ↦ i + 1` of `ZMod n` is a cycle of length `n`, so its
  sign is `(-1) ^ (n - 1)`. Mathlib computes this sign only for `finRotate n` on `Fin n`
  (`sign_finRotate`); the proof transports that along `ZMod.finEquiv`.
* `ZMod.sub_one_nsmul_eq_neg`: `(n - 1) • i = -i` in `ZMod n` for `n ≠ 0`, the form in which
  inversion in a cyclic group of order `n` is the `(n - 1)`-st power.
* `ZMod.sum_eq_zero_of_forall_neg_mem`: for odd `n`, a finite set of residues modulo `n` that is
  stable under negation sums to zero, since its sum is its own negative and `2` is invertible.
* `ZMod.val_add_cases`: the representative of `a + b` in `[0, n)` is `a.val + b.val`, reduced once
  by `n` when that sum reaches `n`. It packages `ZMod.val_add_of_lt` and `ZMod.val_add_val_of_le`
  as one disjunction of linear facts, the form `omega` uses for residues with a variable modulus.
* `ZMod.val_neg_of_val_ne_zero`, `ZMod.val_neg_one_eq_sub_one`: the representative of `-a` is
  `n - a.val` when `a.val ≠ 0`, and that of `-1` is `n - 1`. They restate
  `ZMod.val_neg_of_ne_zero` and `ZMod.val_neg_one` with a hypothesis on the representative instead
  of a `NeZero a` instance, and for any modulus `n ≠ 0` instead of one written `m.succ`.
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
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    -- At a successor modulus, `ZMod` uses `Fin` subtraction and `val` is `Fin.val`.
    split_ifs with h
    · exact Fin.coe_sub_iff_le.mpr h
    · exact Fin.coe_sub_iff_lt.mpr (not_le.mp h)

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

/-- For odd `n`, a finite set of residues modulo `n` that is stable under `x ↦ -x` sums to zero:
the sum is its own negative, and `x + x = 0` forces `x = 0` modulo an odd number. -/
theorem sum_eq_zero_of_forall_neg_mem {n : ℕ} (hn : Odd n) {s : Finset (ZMod n)}
    (hs : ∀ x ∈ s, -x ∈ s) : ∑ x ∈ s, x = 0 := by
  have h : ∑ x ∈ s, x = ∑ x ∈ s, -x :=
    Finset.sum_nbij' (fun x ↦ -x) (fun x ↦ -x) hs hs (by simp) (by simp) (by simp)
  rw [Finset.sum_neg_distrib, eq_neg_iff_add_eq_zero] at h
  exact (add_self_eq_zero_iff_eq_zero hn).1 h

/-- The representative of `a + b` is `a.val + b.val`, reduced once by `n` when that sum reaches
`n`. -/
theorem val_add_cases {n : ℕ} [NeZero n] (a b : ZMod n) :
    ((a + b).val = a.val + b.val ∧ a.val + b.val < n) ∨
      ((a + b).val + n = a.val + b.val ∧ n ≤ a.val + b.val) := by
  rcases lt_or_ge (a.val + b.val) n with h | h
  · exact .inl ⟨val_add_of_lt h, h⟩
  · exact .inr ⟨(val_add_val_of_le h).symm, h⟩

/-- The representative of `-a` is `n - a.val` when `a` has nonzero representative. -/
theorem val_neg_of_val_ne_zero {n : ℕ} [NeZero n] {a : ZMod n} (ha : a.val ≠ 0) :
    (-a).val = n - a.val :=
  have : NeZero a := ⟨fun h ↦ ha (by rw [h, val_zero])⟩
  val_neg_of_ne_zero a

/-- The representative of `-1` is `n - 1`. -/
theorem val_neg_one_eq_sub_one {n : ℕ} [NeZero n] : (-1 : ZMod n).val = n - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact val_neg_one m

/-- One plus the representative of `a - 1 - b` is the representative of `a - b`, except at
`a = b`, where it is the modulus `n` instead of `0`. It reads a weight whose exponent at the
letter `a` of a cycle, for the reference letter `b`, is written `1 + (a - 1 - b).val`. -/
theorem one_add_val_sub_one_sub {n : ℕ} [NeZero n] (a b : ZMod n) :
    1 + (a - 1 - b).val = if a = b then n else (a - b).val := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [show a - 1 - b = a - b - 1 by ring]
  split_ifs with hab
  · rw [hab, sub_self, zero_sub, val_neg_one_eq_sub_one]
    omega
  · -- Two distinct residues force `1 < n`, so the representative of `1` is `1`.
    have hn : 1 < n := by
      have := nontrivial_iff.mp ⟨a, b, hab⟩
      omega
    have h0 : (a - b).val ≠ 0 := fun h ↦ hab (sub_eq_zero.mp ((val_eq_zero _).mp h))
    have hlt : (a - b).val < n := (a - b).val_lt
    rw [val_sub_eq_ite, val_one_eq_one_mod, Nat.mod_eq_of_lt hn]
    split_ifs <;> omega

end ZMod
