/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Descriptive.Tree.Descending

/-!
# Regression examples: the rank convention for trees

The tree of strictly decreasing sequences below `n` has rank `n + 1`. Over a nonempty alphabet,
the tree of sequences of length at most `n` also has rank `n + 1`, and for `n = 0` it is the
one-node tree, of rank `1`. An ill-founded tree has rank `0`, the same as the empty tree. The
decreasing sequences of natural numbers form a tree of rank `ω + 1`, and the limit clause bounds
each of its children by a successor of some natural number.
-/

public section

open Descriptive Descriptive.Tree Order

-- The tree of strictly decreasing sequences below `n` has rank `n + 1`.
example (n : ℕ) : rank (descendingTree (α := Fin n) (· < ·)) = n + 1 := by
  rw [rank_descendingTree_eq_succ_type, Ordinal.type_fin, Order.succ_eq_add_one]

/-- The tree of sequences of length at most `n`. -/
def lengthTree (A : Type) (n : ℕ) : tree A :=
  ⟨{l | l.length ≤ n}, fun _ _ h => by simp at h ⊢; omega⟩

@[simp]
theorem mem_lengthTree {A : Type} {n : ℕ} {l : List A} : l ∈ lengthTree A n ↔ l.length ≤ n :=
  Iff.rfl

theorem isWellFounded_lengthTree (A : Type) (n : ℕ) : IsWellFounded (lengthTree A n) :=
  isWellFounded_iff_forall_exists_notMem.2 fun _ => ⟨n + 1, by simp⟩

-- Over a nonempty alphabet, the tree of sequences of length at most `n` has rank `n + 1`; for
-- `n = 0` it is the one-node tree, of rank `1`.
example {A : Type} [Nonempty A] (n : ℕ) : rank (lengthTree A n) = n + 1 := by
  induction n with
  | zero =>
    rw [(isWellFounded_lengthTree A 0).rank_eq_succ_iSup (by simp),
      Ordinal.iSup_eq_zero_iff.2 fun a => rank_subAt_eq_zero_of_notMem (by simp)]
    simp
  | succ n ih =>
    -- below a one-term sequence, the sequences of length at most `n + 1` leave those of length
    -- at most `n`
    have hsub (a : A) : Tree.subAt (lengthTree A (n + 1)) [a] = lengthTree A n := by
      ext l
      simp [mem_subAt]
    rw [(isWellFounded_lengthTree A (n + 1)).rank_eq_succ_iSup (by simp)]
    simp only [hsub, ih, ciSup_const, Order.succ_eq_add_one, Nat.cast_succ]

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
  refine (isWellFounded_and_rank_le_succ_iSup_iff (α := fun m : ℕ => (m : Ordinal))
    fun _ _ h => Nat.cast_lt.2 h).1
    ⟨isWellFounded_descendingTree_iff.2 wellFounded_lt, ?_⟩
  rw [rank_descendingTree_eq_succ_type, Ordinal.iSup_natCast, Ordinal.type_nat_lt]
