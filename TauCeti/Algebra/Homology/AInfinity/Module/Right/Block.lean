/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Ungraded

/-!
# The terms of ungraded `A∞` relations on blocks of a sequence

Identities between the relations of ungraded `A∞` modules, bimodules and their morphisms split a
tuple of inputs into consecutive pieces in many ways at once. They are easiest to check on inputs
written as blocks `(bᵢ, …, bᵢ₊ⱼ₋₁)` of one sequence `b : ℕ → A` (`TauCeti.seqBlock b i j`): every
tuple is such a block (`TauCeti.exists_eq_seqBlock`), splitting a block only moves the endpoints of
blocks, and the arities of the operations become natural numbers on which no tuple depends.

In this form the differential terms `TauCeti.ungradedStasheffDiff` of a relation on a block replace
the entry `bᵢ₊ₗ` of the sequence by its differential (`TauCeti.ungradedStasheffDiff_seqBlock`), and
the product terms `TauCeti.ungradedStasheffMul` replace two adjacent entries by their product, the
sequence `TauCeti.seqContract b (i + l)` (`TauCeti.ungradedStasheffMul_seqBlock`). Changing the
sequence at a position outside a block does not change the block
(`TauCeti.seqBlock_update_of_lt`, `TauCeti.seqBlock_seqContract_of_le` and their companions).

## Main definitions

* `TauCeti.seqBlock`: the block `(bᵢ, …, bᵢ₊ⱼ₋₁)` of a sequence, as a tuple of length `j`.
* `TauCeti.seqContract`: the sequence with two adjacent entries replaced by their product.

## Main results

* `TauCeti.exists_eq_seqBlock`: every tuple is the initial block of a sequence.
* `TauCeti.ungradedStasheffDiff_seqBlock` and `TauCeti.ungradedStasheffMul_seqBlock`: the
  differential and product terms of a relation on a block.
-/

public section

open Finset

namespace TauCeti

section Sequence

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
  simp [seqContract, show ¬ t < p by omega, h.ne']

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

end Sequence

variable {R A V : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup V] [Module R V]
  (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) V)

/-- **The differential terms on a block**: the differential terms of the relation of length `s` on
the block of `b` starting at `bᵢ` replace one entry `bᵢ₊ₗ` of the sequence by its differential. -/
theorem ungradedStasheffDiff_seqBlock (d : A →ₗ[R] A) (b : ℕ → A) (i s : ℕ) :
    ungradedStasheffDiff φ d s (seqBlock b i s) =
      ∑ l ∈ range s, φ s (seqBlock (Function.update b (i + l) (d (b (i + l)))) i s) := by
  rw [ungradedStasheffDiff_def, ← Fin.sum_univ_eq_sum_range
    (fun l => φ s (seqBlock (Function.update b (i + l) (d (b (i + l)))) i s))]
  refine sum_congr rfl fun l _ => congrArg (φ s) (funext fun t => ?_)
  by_cases ht : t = l
  · subst ht
    simp
  · have ht' : (t : ℕ) ≠ l := fun h => ht (Fin.ext h)
    rw [Function.update_of_ne ht, seqBlock_apply, seqBlock_apply,
      Function.update_of_ne (by omega)]

/-- **The product terms on a block**: the product terms of the relation of length `s` on the block
of `b` starting at `bᵢ` replace two adjacent entries `bᵢ₊ₗ` and `bᵢ₊ₗ₊₁` of the sequence by their
product, leaving a block of length `s - 1`. -/
theorem ungradedStasheffMul_seqBlock (b : ℕ → A) (i s : ℕ) :
    ungradedStasheffMul φ s (seqBlock b i s) =
      ∑ l ∈ range (s - 1), φ (s - 1) (seqBlock (seqContract b (i + l)) i (s - 1)) := by
  cases s with
  | zero => simp
  | succ s =>
    rw [ungradedStasheffMul_succ, Nat.add_sub_cancel, ← Fin.sum_univ_eq_sum_range
      (fun l => φ s (seqBlock (seqContract b (i + l)) i s))]
    refine sum_congr rfl fun l _ => congrArg (φ s) (funext fun t => ?_)
    rcases lt_trichotomy (t : ℕ) l with h | h | h
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using h)]
      simp only [seqBlock_apply]
      rw [seqContract_of_lt (by omega)]
      simp
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simpa using h)]
      simp only [seqBlock_apply, h, seqContract_self]
      simp [add_assoc, h]
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using h)]
      simp only [seqBlock_apply]
      rw [seqContract_of_gt (by omega)]
      simp [add_assoc]

end TauCeti
