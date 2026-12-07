/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Order.Interval.Finset.Fin

/-!
# Basic facts about `ZMod`

* `ZMod.zero_ne_one'`: the residues `0` and `1` modulo `m + 2` are distinct, without a
  `Fact (1 < m + 2)` instance in context. It names the pair of distinct indices `0, 1` of
  `ZMod (m + 2)` inside statements, such as the transvection `x₀₁` of a matrix group indexed by
  `ZMod (m + 2)`.
* `ZMod.sign_addRight_one`: the shift `i ↦ i + 1` of `ZMod n` is a cycle of length `n`, so its
  sign is `(-1) ^ (n - 1)`. Mathlib computes this sign only for `finRotate n` on `Fin n`
  (`sign_finRotate`); the proof transports that along `ZMod.finEquiv`.
* `ZMod.sub_one_nsmul_eq_neg`: `(n - 1) • i = -i` in `ZMod n` for `n ≠ 0`, the form in which
  inversion in a cyclic group of order `n` is the `(n - 1)`-st power.
* `ZMod.sum_eq_zero_of_forall_neg_mem`: for odd `n`, a finite set of residues modulo `n` that is
  stable under negation sums to zero, since its sum is its own negative and `2` is invertible.
* `ZMod.natCast_eq_natCast_iff_of_lt`, `ZMod.natCast_mem_insert_natCast`: casts of natural
  numbers below `n` are equal in `ZMod n` exactly when the numbers are, in particular inside
  `insert`.
* `ZMod.injOn_natCast_of_lt`, `ZMod.card_filter_natCast_eq_zero`: for a family `w` of natural
  numbers below `n`, the casts `(w j : ZMod n)` are injective where nonzero if `w` is, and they
  vanish on exactly the indices where `w` does.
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

section NatCastLT

open Finset

variable {n : ℕ}

/-- Casts of natural numbers below `n` are equal in `ZMod n` exactly when the numbers are. -/
theorem natCast_eq_natCast_iff_of_lt {x y : ℕ} (hx : x < n) (hy : y < n) :
    (x : ZMod n) = y ↔ x = y := by
  rw [natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem natCast_mem_insert_natCast {x y : ℕ} (hx : x < n) (hy : y < n)
    {s : Finset (ZMod n)} : (x : ZMod n) ∈ insert (y : ZMod n) s ↔ x = y ∨ (x : ZMod n) ∈ s := by
  rw [Finset.mem_insert, natCast_eq_natCast_iff_of_lt hx hy]

/-- If a family `w` of natural numbers below `n` is injective where nonzero, so is the family of
its casts to `ZMod n`. -/
theorem injOn_natCast_of_lt {ι : Type*} {w : ι → ℕ} (hw : ∀ j, w j < n)
    (hinj : Set.InjOn w {j | w j ≠ 0}) :
    Set.InjOn (fun j ↦ (w j : ZMod n)) {j | (w j : ZMod n) ≠ 0} := by
  intro i hi j hj hij
  refine hinj (fun h ↦ hi (by simp [h])) (fun h ↦ hj (by simp [h])) ?_
  exact (natCast_eq_natCast_iff_of_lt (hw i) (hw j)).1 hij

/-- If a family `w : Fin n → ℕ` of natural numbers below `n` vanishes exactly on the indices
`k, …, k'`, then its casts to `ZMod n` vanish on `k' + 1 - k` indices. -/
theorem card_filter_natCast_eq_zero {w : Fin n → ℕ} (hw : ∀ j, w j < n) {k k' : ℕ}
    (hkk' : k ≤ k') (hk' : k' < n) (hzero : ∀ j : Fin n, w j = 0 ↔ k ≤ (j : ℕ) ∧ (j : ℕ) ≤ k') :
    #{j | (w j : ZMod n) = 0} = k' + 1 - k := by
  have : ({j | (w j : ZMod n) = 0} : Finset (Fin n)) = Finset.Icc ⟨k, by omega⟩ ⟨k', hk'⟩ := by
    ext j
    rw [Finset.mem_filter, Finset.mem_Icc, ← Nat.cast_zero,
      natCast_eq_natCast_iff_of_lt (hw j) (by omega), hzero, Fin.le_def, Fin.le_def]
    simp
  rw [this, Fin.card_Icc]

end NatCastLT

end ZMod
