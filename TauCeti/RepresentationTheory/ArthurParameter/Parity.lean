/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Units
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Multiset.Count

/-!
# Parity of self-dual Arthur blocks

Use a type of self-dual cuspidal labels up to isomorphism. A pair `(μ, k)` represents
μ tensored with the irreducible SL₂ representation of dimension k + 1. A multiset of
such pairs records a formal sum, retaining multiplicities even when labels coincide.
We isolate the parity condition for Ψ(G) from the dimension and determinant constraints.
-/

namespace TauCeti.ArthurParameter

variable {α : Type*}

/-- The sign of a block is the sign of its cuspidal label times the sign of the
SL₂ factor. Orthogonal type has sign +1 and symplectic type has sign −1. -/
@[expose] public def blockSign (ε : α → ℤˣ) (a : α × ℕ) : ℤˣ :=
  ε a.1 * (-1) ^ a.2

variable [DecidableEq α] (ε : α → ℤˣ) (δ : ℤˣ)

/-- The multiplicity condition for a dual group of sign δ. Each block of the
opposite type must occur evenly, counted by the entire pair, not just its sign. -/
@[expose] public def HasParity (s : Multiset (α × ℕ)) : Prop :=
  ∀ a, blockSign ε a ≠ δ → Even (s.count a)

/-- In a multiplicity-free sum, every block must have the target sign. -/
public theorem hasParity_iff_of_nodup {s : Multiset (α × ℕ)} (hs : s.Nodup) :
    HasParity ε δ s ↔ ∀ a ∈ s, blockSign ε a = δ := by
  constructor
  · intro h a ha
    by_contra hne
    simpa [Multiset.count_eq_one_of_mem hs ha] using h a hne
  · intro h a hne
    rw [Multiset.count_eq_zero_of_notMem (mt (h a) hne)]
    exact Even.zero

/-- A simple parameter passes precisely when its block has the required sign. -/
@[simp] public theorem hasParity_singleton (a : α × ℕ) :
    HasParity ε δ {a} ↔ blockSign ε a = δ := by
  simpa using hasParity_iff_of_nodup ε δ (Multiset.nodup_singleton a)

/-- Two equal blocks always pass. Distinct blocks must both have the required sign. -/
public theorem hasParity_pair (a b : α × ℕ) :
    HasParity ε δ (a ::ₘ {b}) ↔ a = b ∨ blockSign ε a = δ ∧ blockSign ε b = δ := by
  by_cases e : a = b
  · subst b
    simp only [eq_self, true_or, iff_true]
    intro c _
    exact ⟨Multiset.count c {a}, by simp [Multiset.count_cons, Multiset.count_singleton]⟩
  · have hs : (a ::ₘ ({b} : Multiset (α × ℕ))).Nodup := by simp [e]
    rw [hasParity_iff_of_nodup ε δ hs]
    simp [e]

end TauCeti.ArthurParameter
