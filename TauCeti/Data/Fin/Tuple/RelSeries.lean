/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Set.Card.Arithmetic

import Mathlib.Data.Set.Finite.Lattice

/-!
# Counting sequences along a relation

For a relation `r` on `α`, consider the sequences `x₀, x₁, …, xₙ` with `r xᵢ xᵢ₊₁` for every `i`.
These are the series of Mathlib's `RelSeries`, here with a fixed length `n` and recorded as
functions `Fin (n + 1) → α`, so that the ones with prescribed ends form a set of functions.
If every element has finitely many `r`-predecessors, there are finitely many such sequences with a
given last entry, and those with given first and last entries are counted by recursion on `n`, by
removing the last entry.

The relation is arbitrary. For the covering relation of a partial order the sequences are the
saturated chains.

## Main results

* `TauCeti.setOf_forall_rel_zero`, `TauCeti.setOf_forall_rel_succ`: the sequences with one entry,
  and the decomposition of longer sequences by removing the last entry.
* `TauCeti.finite_setOf_forall_rel`: finiteness of the set of sequences with a given last entry.
* `TauCeti.ncard_setOf_forall_rel_zero`, `TauCeti.ncard_setOf_forall_rel_succ`: the recursion for
  the number of sequences.
-/

public section

open Set

namespace TauCeti

variable {α : Type*} {r : α → α → Prop} {n : ℕ}

/-- The only sequence with one entry which starts in `S` and ends at `b` is the constant one, and it
is one of them exactly when `b ∈ S`. -/
theorem setOf_forall_rel_zero (S : Set α) (b : α) :
    {x : Fin 1 → α | x 0 ∈ S ∧ x (Fin.last 0) = b ∧
        ∀ i : Fin 0, r (x i.castSucc) (x i.succ)} = {x | b ∈ S ∧ x = fun _ ↦ b} := by
  ext x
  simp only [mem_ofPred_eq, IsEmpty.forall_iff, and_true, funext_iff, Fin.forall_fin_one,
    Fin.last_zero]
  exact ⟨fun ⟨h, hb⟩ ↦ ⟨hb ▸ h, hb⟩, fun ⟨h, hb⟩ ↦ ⟨hb ▸ h, hb⟩⟩

/-- The sequences along `r` with `n + 2` entries which start in `S` and end at `b` are obtained from
the sequences with `n + 1` entries which start in `S` and end at a predecessor `c` of `b`, by
appending `b`. -/
theorem setOf_forall_rel_succ (S : Set α) (b : α) :
    {x : Fin (n + 2) → α | x 0 ∈ S ∧ x (Fin.last (n + 1)) = b ∧
        ∀ i : Fin (n + 1), r (x i.castSucc) (x i.succ)} =
      ⋃ c ∈ {c | r c b}, (fun y : Fin (n + 1) → α ↦ (Fin.snoc y b : Fin (n + 2) → α)) ''
        {y | y 0 ∈ S ∧ y (Fin.last n) = c ∧ ∀ i : Fin n, r (y i.castSucc) (y i.succ)} := by
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, mem_image, exists_prop]
  constructor
  · rintro ⟨h0, rfl, hx⟩
    refine ⟨x (Fin.last n).castSucc, by simpa using hx (Fin.last n), Fin.init x,
      ⟨h0, rfl, fun i ↦ ?_⟩, Fin.snoc_init_self x⟩
    simpa [Fin.init] using hx i.castSucc
  · rintro ⟨_, hc, y, ⟨h0, rfl, hy⟩, rfl⟩
    refine ⟨by rwa [← Fin.castSucc_zero, Fin.snoc_castSucc], Fin.snoc_last _ _,
      Fin.lastCases ?_ fun i ↦ ?_⟩
    · simpa using hc
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hy i

/-- If every element has finitely many `r`-predecessors, then there are finitely many sequences
with `n` steps, all of them along `r`, and with last entry `b`. -/
theorem finite_setOf_forall_rel (h : ∀ b, {a | r a b}.Finite) (n : ℕ) (b : α) :
    {x : Fin (n + 1) → α | x (Fin.last n) = b ∧
      ∀ i : Fin n, r (x i.castSucc) (x i.succ)}.Finite := by
  induction n generalizing b with
  | zero =>
    have := setOf_forall_rel_zero (r := r) univ b
    simp only [mem_univ, true_and] at this
    rw [this]
    exact finite_singleton _
  | succ n ih =>
    have := setOf_forall_rel_succ (r := r) (n := n) univ b
    simp only [mem_univ, true_and] at this
    rw [this]
    exact (h b).biUnion fun c _ ↦ (ih c).image _

/-- There is one sequence with one entry from `a` to `a`, and there is none from `a` to any other
element. -/
theorem ncard_setOf_forall_rel_zero [DecidableEq α] (a b : α) :
    {x : Fin 1 → α | x 0 = a ∧ x (Fin.last 0) = b ∧
        ∀ i : Fin 0, r (x i.castSucc) (x i.succ)}.ncard = (Pi.single a 1 : α → ℕ) b := by
  have := setOf_forall_rel_zero (r := r) {a} b
  simp only [mem_singleton_iff] at this
  rw [this, Pi.single_apply]
  split_ifs with h <;> simp [h]

/-- If every element has finitely many `r`-predecessors, then the number of sequences from `a` to
`b` with `n + 1` steps, all of them along `r`, is the sum over the predecessors `c` of `b` of the
numbers of such sequences from `a` to `c` with `n` steps. -/
theorem ncard_setOf_forall_rel_succ (h : ∀ b, {a | r a b}.Finite) (n : ℕ) (a b : α) :
    {x : Fin (n + 2) → α | x 0 = a ∧ x (Fin.last (n + 1)) = b ∧
        ∀ i : Fin (n + 1), r (x i.castSucc) (x i.succ)}.ncard =
      ∑ᶠ c ∈ {c | r c b}, {x : Fin (n + 1) → α | x 0 = a ∧ x (Fin.last n) = c ∧
        ∀ i : Fin n, r (x i.castSucc) (x i.succ)}.ncard := by
  have hinj : Function.Injective
      fun y : Fin (n + 1) → α ↦ (Fin.snoc y b : Fin (n + 2) → α) := fun y z hyz ↦ by
    simpa using congrArg Fin.init hyz
  have := setOf_forall_rel_succ (r := r) (n := n) {a} b
  simp only [mem_singleton_iff] at this
  rw [this, (h b).ncard_biUnion]
  · exact finsum_mem_congr rfl fun c _ ↦ ncard_image_of_injective _ hinj
  · exact fun c _ ↦ ((finite_setOf_forall_rel h n c).subset fun _ ↦ And.right).image _
  · intro c _ d _ hcd
    refine disjoint_image_of_injective hinj (disjoint_left.2 fun x hx hx' ↦ hcd ?_)
    exact hx.2.1.symm.trans hx'.2.1

end TauCeti
