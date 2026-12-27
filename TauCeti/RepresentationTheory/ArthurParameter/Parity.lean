/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Units
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.Data.Multiset.Count

/-!
# Parity of self-dual Arthur blocks

Use a type of self-dual cuspidal labels up to isomorphism. A pair `(μ, k)` represents
μ tensored with the irreducible SL₂ representation of dimension k + 1. A multiset of
such pairs records a formal sum, retaining multiplicities even when labels coincide.
We isolate the parity condition for Ψ(G) from the dimension and determinant constraints.

## References

* J. Arthur, *The Endoscopic Classification of Representations: Orthogonal and Symplectic
  Groups*, AMS Colloquium Publications 61 (2013), §1.4.
* C. P. Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*,
  Memoirs of the AMS 235 (2015), Definitions 2.4.3 and 2.4.5.
-/

namespace TauCeti.ArthurParameter

variable {α : Type*}

/-- The sign of a block is the sign of its cuspidal label times the sign of the
SL₂ factor. Orthogonal type has sign +1 and symplectic type has sign −1. -/
public def blockSign (ε : α → ℤˣ) (a : α × ℕ) : ℤˣ :=
  ε a.1 * (-1) ^ a.2

/-- Evaluate the sign on a label and a dimension predecessor. -/
@[simp] public theorem blockSign_apply (ε : α → ℤˣ) (μ : α) (k : ℕ) :
    blockSign ε (μ, k) = ε μ * (-1) ^ k := (rfl)

variable [DecidableEq α] (ε : α → ℤˣ) (δ : ℤˣ)

/-- The multiplicity condition for a dual group of sign δ. Each block of the
opposite type must occur evenly, counted by the entire pair, not just its sign. -/
public def HasParity (s : Multiset (α × ℕ)) : Prop :=
  ∀ a, blockSign ε a ≠ δ → Even (s.count a)

/-- Test parity by counting each block of the opposite sign. -/
public theorem hasParity_iff {s : Multiset (α × ℕ)} :
    HasParity ε δ s ↔ ∀ a, blockSign ε a ≠ δ → Even (s.count a) := Iff.rfl

/-- The empty formal sum satisfies either parity condition. -/
@[simp] public theorem hasParity_zero : HasParity ε δ 0 := by
  simp [hasParity_iff]

/-- An even number of copies of any formal sum satisfies either parity condition. -/
public theorem hasParity_nsmul_of_even {n : ℕ} (hn : Even n) (s : Multiset (α × ℕ)) :
    HasParity ε δ (n • s) := by
  intro a _
  rw [Multiset.count_nsmul]
  exact Nat.even_mul.mpr (.inl hn)

variable {ε δ} {s t : Multiset (α × ℕ)}

/-- Adding a sum of the required parity preserves and reflects parity. -/
public theorem HasParity.add_iff_right (hs : HasParity ε δ s) :
    HasParity ε δ (s + t) ↔ HasParity ε δ t := by
  simp only [hasParity_iff, Multiset.count_add, Nat.even_add]
  exact forall_congr' fun a ↦ forall_congr' fun ha ↦ by simp [hs a ha]

/-- Formal sums of the required parity are closed under addition. -/
public theorem HasParity.add (hs : HasParity ε δ s) (ht : HasParity ε δ t) :
    HasParity ε δ (s + t) :=
  hs.add_iff_right.mpr ht

variable (ε δ)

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
