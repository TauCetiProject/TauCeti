/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Finite sets are joins of singletons

The atoms of `Finset α` are the singletons (`Finset.isAtom_iff`), so every finite set is the join of
the atoms below it. As `Finset α` is a distributive lattice, it is a geometric lattice when `α` is
finite.
-/

public section

/-- The lattice of finite subsets of a type is atomistic: a finite set is the union of its
singletons. -/
instance Finset.instIsAtomistic {α : Type*} : IsAtomistic (Finset α) where
  isLUB_atoms s := by
    classical
    refine ⟨singleton '' (s : Set α), ?_, ?_⟩
    · simpa only [sup_singleton_eq_self] using isLUB_sup (s := s) (f := (singleton : α → Finset α))
    · rintro _ ⟨a, -, rfl⟩
      exact isAtom_singleton a
