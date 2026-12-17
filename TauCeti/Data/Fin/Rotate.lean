/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.Data.Fin.SuccAbove


/-!
# Cyclic rotation of finite ordinal types

This file collects facts about the cyclic permutation `finRotate n` of `Fin n`: its powers and
iterates, its interaction with reversal, `Fin.castSucc` and `Fin.succAbove`, and indices read
modulo `n`.

## Main results

* `Fin.rev_finRotate_rev` and `Fin.rev_finRotate_symm`: reversal carries forward rotation to
  backward rotation and conversely.
* `Fin.finRotate_rev_finRotate_rev`: negation modulo `n`, written as `i ↦ finRotate n i.rev`, is
  an involution.
* `Fin.finRotate_neg_finRotate`: negation modulo `n` reverses the rotation, `-(i + 1) + 1 = -i`.
* `Fin.coe_finRotate_pow`: a power of the rotation `finRotate n` adds its exponent modulo `n`;
  `Fin.coe_finRotate_of_add_one_lt` is the step away from the last index, where no wrapping occurs.
* `Fin.iterate_finRotate_apply`: the same for the iterates `(finRotate n)^[k]`.
* `Fin.forall_iff_forall_mod`: a statement about every `i : Fin n` is one about every `i % n`,
  `i : ℕ`.
* `Fin.finRotate_pow_apply_zero`: the `k`-th power of `finRotate (n + 1)` sends `0` to `k`;
  so a function invariant under `finRotate n` is constant
  (`Fin.apply_eq_apply_of_forall_apply_finRotate_eq`).
* `Fin.coe_finRotate_pow_rev_lt_iff`: reversal followed by rotation by `n` keeps the first `n`
  indices of `Fin (n + m)` among themselves.
* `Fin.coe_finRotate_eq_ite`: the value of `finRotate n` on any `Fin n`, with wrap-around
  determined by whether the index plus one equals `n`.
* `Fin.finCongr_finRotate`: transport along an equality of lengths commutes with rotation.
* `Fin.finRotate_ofNat`: reading natural times modulo `k`, `finRotate k` moves to the next time;
  `Fin.image_range_ofNat_eq_image_univ`: at least `k` consecutive times visit every entry of a
  tuple of length `k`.
* `Fin.finRotate_succ_eq_succ_succAbove` and `Fin.finRotate_succ_succAbove_of_ne`: the cyclic
  successor of `Fin (n + 1)` against the embeddings `Fin.succ` and `i.succ.succAbove` of `Fin n`,
  as used when a new entry is inserted into a cyclic sequence.
* `Fin.finRotate_castSucc`: the cyclic successor of a non-last index `i.castSucc` is `i.succ`.
* `Fin.ite_even_comp_finRotate_symm`: rotating a tuple of even length alternating between two
  entries swaps the two entries.
* `Fin.succAbove_adjacent_cases`: the positions `p` of `Fin (n + 1)` cyclically adjacent to
  `p.succAbove i`.
-/

public section

namespace Fin

/-- Conjugating forward rotation of a finite ordinal by reversal gives backward rotation. -/
@[simp]
theorem rev_finRotate_rev {n : ℕ} (i : Fin n) :
    haveI := i.neZero
    rev (rev i + 1) = (finRotate n).symm i := by
  cases n with
  | zero => exact elim0 i
  | succ n =>
    rw [finRotate_symm_apply, ← last_sub, ← last_sub]
    have hlast : last n = (-1 : Fin (n + 1)) := by
      apply Fin.ext
      simp
    simp [sub_eq_add_neg, hlast, add_comm, add_left_comm]

/-- Reversal carries backward rotation of a finite ordinal to forward rotation. -/
@[simp]
theorem rev_finRotate_symm {n : ℕ} (i : Fin n) :
    haveI := i.neZero
    rev (i - 1) = finRotate n (rev i) := by
  apply rev_injective
  simp only [rev_rev]
  simpa only [finRotate_apply, finRotate_symm_apply] using (rev_finRotate_rev i).symm

/-- The map `i ↦ finRotate n i.rev`, which is negation modulo `n`, is an involution. -/
theorem finRotate_rev_finRotate_rev {n : ℕ} (i : Fin n) :
    finRotate n (finRotate n i.rev).rev = i := by
  cases n with
  | zero => exact elim0 i
  | succ n =>
    have := i.isLt
    ext
    simp only [coe_finRotate, Fin.ext_iff, val_last, val_rev]
    split_ifs <;> omega

/-- Negation modulo `n` reverses the cyclic rotation: `-(i + 1) + 1 = -i`. -/
theorem finRotate_neg_finRotate {n : ℕ} (i : Fin n) : finRotate n (-finRotate n i) = -i := by
  have := i.neZero
  rw [finRotate_apply, finRotate_apply, neg_add, neg_add_cancel_right]

/-- The value of a power of the cyclic permutation `finRotate n`: it adds `k` modulo `n`. -/
theorem coe_finRotate_pow {n : ℕ} (k : ℕ) (c : Fin n) :
    ((finRotate n ^ k) c : ℕ) = (c + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt c.isLt]
  | succ k ih =>
    have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp c.pos⟩
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, val_add, ih, val_one',
      ← Nat.add_mod, ← add_assoc]

/-- Iterating the cyclic rotation `finRotate n` `k` times adds `k` modulo `n`. -/
theorem iterate_finRotate_apply {n : ℕ} (k : ℕ) (c : Fin n) :
    (finRotate n)^[k] c = ⟨(c + k) % n, Nat.mod_lt _ c.pos⟩ :=
  Fin.ext (by rw [← Equiv.Perm.coe_pow, coe_finRotate_pow])

/-- A statement holds at every `i : Fin n` exactly when it holds at `i % n` for every natural
number `i`. -/
theorem forall_iff_forall_mod {n : ℕ} [NeZero n] {P : Fin n → Prop} :
    (∀ i, P i) ↔ ∀ i : ℕ, P ⟨i % n, Nat.mod_lt _ (Nat.pos_of_neZero n)⟩ :=
  ⟨fun h _ ↦ h _, fun h i ↦ by simpa only [Nat.mod_eq_of_lt i.isLt] using h i⟩

/-- The `k`-th power of the cyclic permutation `finRotate (n + 1)` sends `0` to `k`. -/
@[simp]
theorem finRotate_pow_apply_zero {n : ℕ} (k : Fin (n + 1)) :
    (finRotate (n + 1) ^ (k : ℕ)) 0 = k := by
  ext
  rw [coe_finRotate_pow, val_zero, zero_add, Nat.mod_eq_of_lt k.isLt]

/-- A function on `Fin n` that is invariant under the cyclic rotation `finRotate n` is constant. -/
theorem apply_eq_apply_of_forall_apply_finRotate_eq {α : Type*} {n : ℕ} {x : Fin n → α}
    (h : ∀ i, x (finRotate n i) = x i) (i j : Fin n) : x i = x j := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have hpow (k : ℕ) : x ((finRotate (n + 1) ^ k) 0) = x 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, h, ih]
    rw [← finRotate_pow_apply_zero i, ← finRotate_pow_apply_zero j, hpow, hpow]

/-- Reversing `Fin (n + m)` and then rotating by `n` sends `a` to `n - 1 - a` modulo `n + m`.
This keeps the two blocks `0, …, n - 1` and `n, …, n + m - 1` in place. -/
theorem coe_finRotate_pow_rev_lt_iff {n m : ℕ} (a : Fin (n + m)) :
    ((finRotate (n + m) ^ n) a.rev : ℕ) < n ↔ (a : ℕ) < n := by
  rw [coe_finRotate_pow, val_rev]
  have := a.isLt
  by_cases ha : (a : ℕ) < n
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- Away from the last index, the cyclic permutation `finRotate n` adds one without wrapping
around. -/
theorem coe_finRotate_of_add_one_lt {n : ℕ} {i : Fin n} (h : (i : ℕ) + 1 < n) :
    (finRotate n i : ℕ) = i + 1 := by
  have := coe_finRotate_pow 1 i
  rwa [pow_one, Nat.mod_eq_of_lt h] at this

/-- The cyclic rotation `finRotate n` adds one to the value of an index, except that it sends the
last index `n - 1` to `0`. -/
theorem coe_finRotate_eq_ite {n : ℕ} (i : Fin n) :
    (finRotate n i : ℕ) = if (i : ℕ) + 1 = n then 0 else (i : ℕ) + 1 := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [coe_finRotate]
    simp [Fin.ext_iff]

/-- Transport along an equality of lengths commutes with cyclic rotation. -/
theorem finCongr_finRotate {m n : ℕ} (i : Fin m) (h : m = n) :
    finCongr h (finRotate m i) = finRotate n (finCongr h i) := by
  subst h
  rfl

/-- Reading the times `i : ℕ` modulo `k`, the cyclic successor `finRotate k` of the index at time
`i` is the index at time `i + 1`. -/
theorem finRotate_ofNat {k : ℕ} [NeZero k] (i : ℕ) :
    finRotate k (Fin.ofNat k i) = Fin.ofNat k (i + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := NeZero.ne k; omega⟩
  simp [finRotate_apply, Fin.ext_iff, Fin.val_add, Fin.ofNat_eq_cast, Nat.add_mod]

/-- Reading a tuple of length `k` along at least `k` consecutive times modulo `k` visits exactly
the entries of the tuple. -/
theorem image_range_ofNat_eq_image_univ {α : Type*} [DecidableEq α] {k m : ℕ} [NeZero k]
    (w : Fin k → α) (hkm : k ≤ m) :
    (Finset.range m).image (fun i => w (Fin.ofNat k i)) = Finset.univ.image w := by
  ext x
  constructor
  · rintro hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  · rintro hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr (by omega), by simp⟩

/-- The cyclic successor of `i.succ` in `Fin (n + 1)` is the cyclic successor of `i` in `Fin n`,
read through the embedding `i.succ.succAbove` that skips `i.succ`. -/
theorem finRotate_succ_eq_succ_succAbove {n : ℕ} (i : Fin n) :
    finRotate (n + 1) i.succ = i.succ.succAbove (finRotate n i) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  have := i.isLt
  ext
  simp only [succAbove]
  split_ifs <;> simp only [lt_def, val_castSucc, val_succ, coe_finRotate, Fin.ext_iff,
    val_last] at * <;> split_ifs at * <;> omega

/-- Away from `i`, the embedding `i.succ.succAbove : Fin n → Fin (n + 1)`, which skips `i.succ`,
commutes with the cyclic successors. -/
theorem finRotate_succ_succAbove_of_ne {n : ℕ} {i k : Fin n} (hk : k ≠ i) :
    finRotate (n + 1) (i.succ.succAbove k) = i.succ.succAbove (finRotate n k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  rw [Ne, Fin.ext_iff] at hk
  have := k.isLt
  have := i.isLt
  ext
  simp only [succAbove]
  split_ifs <;> simp only [lt_def, val_castSucc, val_succ, coe_finRotate, Fin.ext_iff,
    val_last] at * <;> split_ifs at * <;> omega

/-- The cyclic successor of a non-last index `i.castSucc` of `Fin (n + 1)` is `i.succ`. -/
theorem finRotate_castSucc {n : ℕ} (i : Fin n) : finRotate (n + 1) i.castSucc = i.succ :=
  finRotate_of_lt i.isLt

/-- The inverse cyclic rotation sends `k.succ` to `k.castSucc`. -/
theorem finRotate_symm_succ {m : ℕ} (k : Fin m) :
    (finRotate (m + 1)).symm k.succ = k.castSucc :=
  (finRotate _).symm_apply_eq.mpr (finRotate_castSucc k).symm

/-- The inverse cyclic rotation sends `0` to `Fin.last m`. -/
theorem finRotate_symm_zero {m : ℕ} : (finRotate (m + 1)).symm 0 = last m :=
  (finRotate _).symm_apply_eq.mpr finRotate_last.symm

/-- Rotating a tuple of even length alternating between two entries swaps the two entries. -/
theorem ite_even_comp_finRotate_symm {α : Type*} {n : ℕ} (hn : Even n) (x y : α) :
    (fun k : Fin n ↦ if Even (k : ℕ) then x else y) ∘ (finRotate n).symm =
      fun k : Fin n ↦ if Even (k : ℕ) then y else x := by
  funext k
  cases n with
  | zero => exact k.elim0
  | succ n =>
    cases k using cases with
    | zero =>
      rw [Function.comp_apply, finRotate_symm_zero]
      simp [Nat.even_add_one.1 hn]
    | succ k =>
      rw [Function.comp_apply, finRotate_symm_succ]
      by_cases hk : Even (k : ℕ) <;> simp [hk, Nat.even_add_one]

/-- A position `p` of `Fin (n + 1)` cyclically adjacent to `p.succAbove i` is `i.castSucc` or
`i.succ`, or wraps around: `p` is last and `p.succAbove i` is `0`, or `p` is `0` and
`p.succAbove i` is last. -/
theorem succAbove_adjacent_cases {n : ℕ} {p : Fin (n + 1)} {i : Fin n}
    (h : finRotate (n + 1) p = p.succAbove i ∨ finRotate (n + 1) (p.succAbove i) = p) :
    p = i.castSucc ∨ p = i.succ ∨ (p = last n ∧ i.castSucc = 0) ∨ (p = 0 ∧ i.succ = last n) := by
  have hv := val_succAbove p i
  have := i.isLt
  simp only [Fin.ext_iff, coe_finRotate, val_last, val_zero, val_castSucc, val_succ] at h hv ⊢
  split_ifs at h hv <;> omega

end Fin
