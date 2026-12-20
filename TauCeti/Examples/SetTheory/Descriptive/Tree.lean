/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.SetTheory.Descriptive.Tree.Descending

/-!
# Regression examples: the rank convention for trees

The tree of strictly decreasing sequences below `n` has rank `n + 1`. Over a nonempty alphabet,
the tree of sequences of length at most `n` also has rank `n + 1`, and for `n = 0` it is the
one-node tree, of rank `1`. An ill-founded tree has rank `0`, the same as the empty tree. The
decreasing sequences of natural numbers form a tree of rank `ω + 1`, and the limit clause bounds
each of its children by a successor of some natural number.
-/

open Descriptive Descriptive.Tree Order

-- The tree of strictly decreasing sequences below `n` has rank `n + 1`.
example (n : ℕ) : rank (descendingTree (α := Fin n) (· < ·)) = n + 1 := by
  rw [rank_descendingTree_eq_succ_type, Ordinal.type_fin, Order.succ_eq_add_one]

-- The tree of sequences of length at most `n`, over a nonempty alphabet, has rank `n + 1`; for
-- `n = 0` it is the one-node tree, of rank `1`.
example {A : Type} [Nonempty A] (n : ℕ) :
    rank (⟨{l : List A | l.length ≤ n}, fun _ _ h => by simp at h ⊢; omega⟩ : tree A) = n + 1 := by
  induction n with
  | zero =>
    rw [IsWellFounded.rank_eq_succ_iSup
      (isWellFounded_iff_forall_exists_notMem.2 fun f => ⟨1, show ¬ _ ≤ 0 by simp⟩)
      (show [].length ≤ 0 from le_rfl), Ordinal.iSup_eq_zero_iff.2 fun a =>
        rank_subAt_eq_zero_of_notMem fun h => absurd (h : [a].length ≤ 0) (by simp)]
    simp
  | succ n ih =>
    rw [IsWellFounded.rank_eq_succ_iSup
      (isWellFounded_iff_forall_exists_notMem.2 fun f => ⟨n + 2, show ¬ _ ≤ n + 1 by simp⟩)
      (show [].length ≤ n + 1 by simp)]
    -- below a one-term sequence, the sequences of length at most `n + 1` leave those of length
    -- at most `n`
    have hsub (a : A) : Tree.subAt (⟨{l : List A | l.length ≤ n + 1},
        fun _ _ h => by simp at h ⊢; omega⟩ : tree A) [a] =
        ⟨{l : List A | l.length ≤ n}, fun _ _ h => by simp at h ⊢; omega⟩ := by
      ext l
      rw [mem_subAt]
      change ([a] ++ l).length ≤ n + 1 ↔ l.length ≤ n
      simp
    simp only [hsub, ih, ciSup_const, Order.succ_eq_add_one]
    push_cast
    rfl

-- An ill-founded tree has rank `0`, the same as the empty tree.
example {A : Type} [Nonempty A] : rank (⊤ : tree A) = rank (⊥ : tree A) := by
  inhabit A
  rw [rank_bot, rank_of_not_isWellFounded
    (not_isWellFounded_iff.2 ⟨fun _ => default, fun _ => trivial⟩)]

-- The limit clause, for the decreasing sequences of natural numbers, of rank `ω + 1`: every child
-- is bounded by a successor of some `m`.
example : ∀ a : ℕ, [a] ∈ descendingTree (α := ℕ) (· < ·) → ∃ m : ℕ,
    IsWellFounded (Tree.subAt (descendingTree (α := ℕ) (· < ·)) [a]) ∧
      rank (Tree.subAt (descendingTree (α := ℕ) (· < ·)) [a]) ≤ succ (m : Ordinal) := by
  refine (rank_le_succ_iSup_iff (α := fun m : ℕ => (m : Ordinal)) fun _ _ h => Nat.cast_lt.2 h).1
    ⟨isWellFounded_descendingTree_iff.2 wellFounded_lt, ?_⟩
  rw [rank_descendingTree_eq_succ_type, Ordinal.iSup_natCast, Ordinal.type_nat_lt]
