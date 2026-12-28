/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Blocks of a sequence

A tuple of consecutive entries `(bᵢ, …, bᵢ₊ⱼ₋₁)` of a sequence `b : ℕ → X` is a block
(`TauCeti.seqBlock b i j`). Every tuple is such a block (`TauCeti.exists_eq_seqBlock`), and
splitting a block into consecutive pieces only moves the endpoints of blocks, so identities that
split a tuple in many ways at once are easiest to check on blocks.

Updating a sequence before or after a block leaves the block unchanged
(`TauCeti.seqBlock_update_of_lt`, `TauCeti.seqBlock_update_of_le`). Contracting two adjacent
entries into their product (`TauCeti.seqContract`) after a block leaves it unchanged
(`TauCeti.seqBlock_seqContract_of_le`), and contracting before it moves it down by one
(`TauCeti.seqBlock_seqContract_of_lt`).

Replacing a block by a single entry (`TauCeti.replaceBlock`) moves the later entries down. The
replacements of two disjoint blocks commute (`TauCeti.replaceBlock_replaceBlock_comm`), and
replacing a block and then a block containing the new entry is replacing one block
(`TauCeti.replaceBlock_replaceBlock_add`). Replacing a block of one entry is `Function.update`
(`TauCeti.replaceBlock_one`), and contracting two adjacent entries is replacing them by their
product (`TauCeti.seqContract_eq_replaceBlock`).

## Main definitions

* `TauCeti.seqBlock`: the block `(bᵢ, …, bᵢ₊ⱼ₋₁)` of a sequence, as a tuple of length `j`.
* `TauCeti.replaceBlock`: the sequence with a block replaced by a single entry.
* `TauCeti.seqContract`: the sequence with two adjacent entries replaced by their product.

## Main results

* `TauCeti.exists_eq_seqBlock`: every tuple is the initial block of a sequence.
* `TauCeti.append_seqBlock` and `TauCeti.exists_eq_seqBlock_and_eq_seqBlock`: two consecutive blocks
  append to one block, and any two tuples are consecutive blocks of one sequence.
* `TauCeti.seqBlock_update` and `TauCeti.seqContract_seqContract`: updating an entry inside a block,
  and contracting twice.
-/

public section

namespace TauCeti

variable {X : Type*}

/-- The **block** `(bᵢ, …, bᵢ₊ⱼ₋₁)` of length `j` of a sequence `b` starting at `bᵢ`, as a
tuple. -/
def seqBlock (b : ℕ → X) (i j : ℕ) : Fin j → X := fun l => b (i + l)

@[simp]
theorem seqBlock_apply (b : ℕ → X) (i j : ℕ) (l : Fin j) : seqBlock b i j l = b (i + l) :=
  (rfl)

/-- Every tuple is the initial block of a sequence. -/
theorem exists_eq_seqBlock [Nonempty X] {n : ℕ} (a : Fin n → X) : ∃ b : ℕ → X, a = seqBlock b 0 n :=
  let ⟨b, hb⟩ := Fin.val_injective.surjective_comp_right a
  ⟨b, funext fun l => by simp [← hb]⟩

/-- Changing a sequence before a block does not change the block. -/
theorem seqBlock_update_of_lt {b : ℕ → X} {p i : ℕ} (j : ℕ) (x : X) (hp : p < i) :
    seqBlock (Function.update b p x) i j = seqBlock b i j :=
  funext fun _ => Function.update_of_ne (by omega) _ _

/-- Changing a sequence after a block does not change the block. -/
theorem seqBlock_update_of_le {b : ℕ → X} {p i j : ℕ} (x : X) (hp : i + j ≤ p) :
    seqBlock (Function.update b p x) i j = seqBlock b i j :=
  funext fun l => Function.update_of_ne (by have := l.isLt; omega) _ _

/-- Two consecutive blocks append to one block. -/
theorem append_seqBlock (b : ℕ → X) (i j k : ℕ) :
    Fin.append (seqBlock b i j) (seqBlock b (i + j) k) = seqBlock b i (j + k) := by
  funext l
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;> simp [Nat.add_assoc]

/-- Any two tuples are adjacent blocks of one sequence. -/
theorem exists_eq_seqBlock_and_eq_seqBlock [Nonempty X] {p q : ℕ} (a : Fin p → X) (c : Fin q → X) :
    ∃ b : ℕ → X, a = seqBlock b 0 p ∧ c = seqBlock b p q := by
  obtain ⟨b, hb⟩ := exists_eq_seqBlock (Fin.append a c)
  exact ⟨b, funext fun l => by simpa using congrFun hb (Fin.castAdd q l),
    funext fun l => by simpa using congrFun hb (Fin.natAdd p l)⟩

/-- Changing an entry of a sequence inside a block changes that entry of the block. -/
theorem seqBlock_update {b : ℕ → X} {i j : ℕ} (l : Fin j) (x : X) :
    seqBlock (Function.update b (i + l) x) i j = Function.update (seqBlock b i j) l x := by
  funext t
  rcases eq_or_ne t l with rfl | h
  · simp
  · rw [Function.update_of_ne h, seqBlock_apply, seqBlock_apply,
      Function.update_of_ne (by simpa [Fin.ext_iff] using h)]

/-- Appending an entry to a block sets the next entry of the sequence and lengthens the block. -/
theorem snoc_seqBlock (b : ℕ → X) (i j : ℕ) (x : X) :
    (Fin.snoc (seqBlock b i j) x : Fin (j + 1) → X) =
      seqBlock (Function.update b (i + j) x) i (j + 1) := by
  funext l
  refine Fin.lastCases (by simp) (fun l => ?_) l
  rw [Fin.snoc_castSucc, seqBlock_apply, seqBlock_apply, Fin.val_castSucc,
    Function.update_of_ne (by omega)]

/-! ### Replacing a block by one entry -/

/-- Replace the block of `s` entries at position `p` of a natural-indexed family by `v`. -/
def replaceBlock {α : Type*} (x : ℕ → α) (p s : ℕ) (v : α) : ℕ → α := fun i ↦
  if i < p then x i else if i = p then v else x (i + s - 1)

@[simp]
theorem replaceBlock_of_lt {α : Type*} (x : ℕ → α) (p s : ℕ) (v : α) {i : ℕ} (h : i < p) :
    replaceBlock x p s v i = x i := by simp [replaceBlock, h]

@[simp]
theorem replaceBlock_self {α : Type*} (x : ℕ → α) (p s : ℕ) (v : α) :
    replaceBlock x p s v p = v := by simp [replaceBlock]

@[simp]
theorem replaceBlock_of_gt {α : Type*} (x : ℕ → α) (p s : ℕ) (v : α) {i : ℕ} (h : p < i) :
    replaceBlock x p s v i = x (i + s - 1) := by
  simp only [replaceBlock]
  split_ifs with h₁ h₂
  · exact absurd h₁ (by omega)
  · exact absurd h₂ (by omega)
  · rfl

/-- `replaceBlock` as a case distinction on the position relative to the block. -/
theorem replaceBlock_apply {α : Type*} (x : ℕ → α) (p s : ℕ) (v : α) (i : ℕ) :
    replaceBlock x p s v i = if i < p then x i else if i = p then v else x (i + s - 1) :=
  (rfl)

/-- Replacing a block of a family of length `n` by its last entry leaves the last entry
of the family unchanged. -/
theorem replaceBlock_last {α : Type*} (a : ℕ → α) {n p d : ℕ} (hpd : p + d ≤ n) :
    replaceBlock a p d (a (p + d - 1)) (p + 1 + (n - p - d) - 1) = a (n - 1) := by
  rcases Nat.eq_or_lt_of_le (show p ≤ p + 1 + (n - p - d) - 1 by omega) with he | hlt
  · rw [← he, replaceBlock_self, show p + d - 1 = n - 1 by omega]
  · rw [replaceBlock_of_gt _ _ _ _ hlt, show p + 1 + (n - p - d) - 1 + d - 1 = n - 1 by omega]

/-- Replacing a block by its first entry leaves the first entry of the family unchanged. -/
theorem replaceBlock_zero {α : Type*} (b : ℕ → α) (p d : ℕ) :
    replaceBlock b p d (b p) 0 = b 0 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact replaceBlock_self _ _ _ _
  · exact replaceBlock_of_lt _ _ _ _ hp

/-- After replacing a block at the start of a family by one entry, the entries after it are those
of the family shifted by the length of the block. -/
theorem replaceBlock_zero_succ {α : Type*} (x : ℕ → α) (s : ℕ) (v : α) (i : ℕ) :
    replaceBlock x 0 s v (i + 1) = x (i + s) := by
  rw [replaceBlock_of_gt _ _ _ _ (Nat.succ_pos i)]
  congr 1
  omega

/-- Replacing a block from the position `p` on commutes with dropping the first `p` entries of a
family. -/
theorem replaceBlock_add_apply_add {α : Type*} (x : ℕ → α) (p m d : ℕ) (w : α) (l : ℕ) :
    replaceBlock x (p + m) d w (p + l) = replaceBlock (fun l ↦ x (p + l)) m d w l := by
  simp only [replaceBlock_apply]
  split_ifs <;> first | rfl | omega | exact congrArg x (by omega)

/-- Replacing a block commutes with dropping the first entry of a family. -/
theorem replaceBlock_succ_succ {α : Type*} (x : ℕ → α) (p s : ℕ) (v : α) (i : ℕ) :
    replaceBlock x (p + 1) s v (i + 1) = replaceBlock (fun j ↦ x (j + 1)) p s v i := by
  simpa only [Nat.add_comm 1] using replaceBlock_add_apply_add x 1 p s v i

/-- **Replacing two disjoint blocks commutes.** The position of the second block after the first
one is replaced takes into account that the first block has become one entry. -/
theorem replaceBlock_replaceBlock_comm {α : Type*} (x : ℕ → α) (p t s d : ℕ) (v w : α) :
    replaceBlock (replaceBlock x p s v) (p + 1 + t) d w =
      replaceBlock (replaceBlock x (p + s + t) d w) p s v := by
  funext j
  simp only [replaceBlock_apply]
  split_ifs <;> first | rfl | omega | exact congrArg x (by omega)

/-- Replacing a block of `d` entries by one entry, and then a block of `s + 1` entries containing
that entry, is replacing the block of `s + d` entries of the original family. -/
theorem replaceBlock_replaceBlock_add {α : Type*} (x : ℕ → α) {m s : ℕ} (h : m ≤ s) (p d : ℕ)
    (v w : α) :
    replaceBlock (replaceBlock x (p + m) d w) p (s + 1) v = replaceBlock x p (s + d) v := by
  funext j
  simp only [replaceBlock_apply]
  split_ifs <;> first | rfl | omega | exact congrArg x (by omega)

/-- A function applied entrywise commutes with replacing a block of entries. -/
theorem apply_replaceBlock {α β : Type*} (g : α → β) (x : ℕ → α) (p s : ℕ) (v : α) (i : ℕ) :
    g (replaceBlock x p s v i) = replaceBlock (fun j ↦ g (x j)) p s (g v) i := by
  simp only [replaceBlock]
  split_ifs <;> rfl

/-- A function of two arguments applied entrywise to two families commutes with replacing the
same block of entries in both. -/
theorem apply₂_replaceBlock {α β γ : Type*} (g : α → β → γ) (x : ℕ → α) (y : ℕ → β) (p s : ℕ)
    (v : α) (w : β) (i : ℕ) :
    g (replaceBlock x p s v i) (replaceBlock y p s w i) =
      replaceBlock (fun j ↦ g (x j) (y j)) p s (g v w) i := by
  simp only [replaceBlock]
  split_ifs <;> rfl

/-- Replacing a block of one entry is updating that entry. -/
theorem replaceBlock_one {α : Type*} (x : ℕ → α) (p : ℕ) (v : α) :
    replaceBlock x p 1 v = Function.update x p v := by
  funext i
  rcases Nat.lt_trichotomy i p with h | rfl | h
  · rw [replaceBlock_of_lt _ _ _ _ h, Function.update_of_ne (Nat.ne_of_lt h)]
  · rw [replaceBlock_self, Function.update_self]
  · rw [replaceBlock_of_gt _ _ _ _ h, Nat.add_sub_cancel, Function.update_of_ne (Nat.ne_of_gt h)]

/-- On the first `u` entries of a family, changing the value which replaces a block at a position
`p < u` is updating the entry at `p`. -/
theorem replaceBlock_val_eq_update {α : Type*} (x : ℕ → α) {p u : ℕ} (hp : p < u) (s : ℕ)
    (v w : α) :
    (fun i : Fin u ↦ replaceBlock x p s w i) =
      Function.update (fun i : Fin u ↦ replaceBlock x p s v i) ⟨p, hp⟩ w := by
  funext i
  simp only [replaceBlock_apply, Function.update_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

/-- Replacing an entry by itself does not change a family. -/
@[simp]
theorem replaceBlock_one_self {α : Type*} (x : ℕ → α) (p : ℕ) :
    replaceBlock x p 1 (x p) = x := by
  rw [replaceBlock_one, Function.update_eq_self]

/-! ### Contracting two adjacent entries -/

variable [Mul X]

/-- The sequence `b` with the adjacent entries `bₚ` and `bₚ₊₁` replaced by their product
`bₚ bₚ₊₁`, the later entries moving down by one. -/
def seqContract (b : ℕ → X) (p : ℕ) : ℕ → X := fun t =>
  if t < p then b t else if t = p then b p * b (p + 1) else b (t + 1)

/-- The entries of a contracted sequence before the contraction are unchanged. -/
theorem seqContract_of_lt {b : ℕ → X} {p t : ℕ} (h : t < p) : seqContract b p t = b t := by
  simp [seqContract, h]

/-- The entry of a contracted sequence at the contraction is the product of the two adjacent
entries. -/
@[simp]
theorem seqContract_self (b : ℕ → X) (p : ℕ) : seqContract b p p = b p * b (p + 1) := by
  simp [seqContract]

/-- The entries of a contracted sequence after the contraction move down by one. -/
theorem seqContract_of_gt {b : ℕ → X} {p t : ℕ} (h : p < t) : seqContract b p t = b (t + 1) := by
  simp [seqContract, show ¬ t < p by omega, show t ≠ p by omega]

/-- Contracting a sequence before a block moves the block down by one. -/
theorem seqBlock_seqContract_of_lt {b : ℕ → X} {p i : ℕ} (j : ℕ) (hp : p < i) :
    seqBlock (seqContract b p) i j = seqBlock b (i + 1) j :=
  funext fun l => by
    rw [seqBlock_apply, seqBlock_apply, seqContract_of_gt (by omega), Nat.add_right_comm]

/-- Contracting a sequence after a block does not change the block. -/
theorem seqBlock_seqContract_of_le {b : ℕ → X} {p i j : ℕ} (hp : i + j ≤ p) :
    seqBlock (seqContract b p) i j = seqBlock b i j :=
  funext fun l => by
    rw [seqBlock_apply, seqBlock_apply, seqContract_of_lt (by have := l.isLt; omega)]

/-- Contracting a sequence at the last entry of a block replaces that entry by the product. -/
theorem seqBlock_seqContract_of_le_succ {b : ℕ → X} {p i j : ℕ} (hp : i + j ≤ p + 1) :
    seqBlock (seqContract b p) i j = seqBlock (Function.update b p (b p * b (p + 1))) i j :=
  funext fun l => by
    rw [seqBlock_apply, seqBlock_apply]
    rcases Nat.lt_or_eq_of_le (show i + l ≤ p by omega) with h | h
    · rw [seqContract_of_lt h, Function.update_of_ne h.ne]
    · rw [h, seqContract_self, Function.update_self]

/-- Contracting two adjacent entries commutes with changing an earlier entry. -/
theorem seqContract_update_of_lt {b : ℕ → X} {p l : ℕ} (x : X) (h : l < p) :
    seqContract (Function.update b l x) p = Function.update (seqContract b p) l x := by
  funext t
  simp only [seqContract, Function.update_apply]
  split_ifs <;> first | rfl | omega

/-- Changing the first of two adjacent entries and contracting them changes the product. -/
theorem seqContract_update_self (b : ℕ → X) (p : ℕ) (x : X) :
    seqContract (Function.update b p x) p =
      Function.update (seqContract b p) p (x * b (p + 1)) := by
  funext t
  simp only [seqContract, Function.update_apply]
  split_ifs <;> first | rfl | omega

/-- Changing the second of two adjacent entries and contracting them changes the product. -/
theorem seqContract_update_succ (b : ℕ → X) (p : ℕ) (x : X) :
    seqContract (Function.update b (p + 1) x) p =
      Function.update (seqContract b p) p (b p * x) := by
  funext t
  simp only [seqContract, Function.update_apply]
  split_ifs <;> first | rfl | omega

/-- Contracting two adjacent entries moves a change of a later entry down by one. -/
theorem seqContract_update_of_gt {b : ℕ → X} {p l : ℕ} (x : X) (h : p < l) :
    seqContract (Function.update b (l + 1) x) p = Function.update (seqContract b p) l x := by
  funext t
  simp only [seqContract, Function.update_apply]
  split_ifs <;> first | rfl | omega

/-- Contracting two adjacent entries of a sequence replaces the block of these entries by their
product. -/
theorem seqContract_eq_replaceBlock (x : ℕ → X) (p : ℕ) :
    seqContract x p = replaceBlock x p 2 (x p * x (p + 1)) := by
  funext i
  rcases Nat.lt_trichotomy i p with h | rfl | h
  · rw [seqContract_of_lt h, replaceBlock_of_lt _ _ _ _ h]
  · rw [seqContract_self, replaceBlock_self]
  · rw [seqContract_of_gt h, replaceBlock_of_gt _ _ _ _ h, Nat.add_succ_sub_one]

/-- **Two contractions commute**, the position of the later one moving down by one: contracting at
`q + 1` and then at `p ≤ q` is contracting at `p` and then at `q`. For `p = q` this is
associativity. -/
theorem seqContract_seqContract {S : Type*} [Semigroup S] (b : ℕ → S) {p q : ℕ} (h : p ≤ q) :
    seqContract (seqContract b (q + 1)) p = seqContract (seqContract b p) q := by
  funext t
  simp only [seqContract]
  split_ifs <;> first | rfl | omega | (obtain rfl : p = q := (by omega); simp [mul_assoc])

end TauCeti
