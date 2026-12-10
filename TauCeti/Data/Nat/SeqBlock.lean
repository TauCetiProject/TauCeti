/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Fin.Basic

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

## Main definitions

* `TauCeti.seqBlock`: the block `(bᵢ, …, bᵢ₊ⱼ₋₁)` of a sequence, as a tuple of length `j`.
* `TauCeti.seqContract`: the sequence with two adjacent entries replaced by their product.

## Main results

* `TauCeti.exists_eq_seqBlock`: every tuple is the initial block of a sequence.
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

end TauCeti
