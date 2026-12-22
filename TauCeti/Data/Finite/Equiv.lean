/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Perm

/-!
# Counting equivalences between finite types

Two finite types of the same cardinality `n` have `n!` equivalences between them, and two finite
types of different cardinalities have none (`Nat.card_equiv`).
-/

public section

namespace Nat

/-- Two finite types `α` and `β` have `#β!` equivalences between them if they have the same
cardinality, and none otherwise. -/
theorem card_equiv (α β : Type*) [Finite α] [Finite β] :
    Nat.card (α ≃ β) = if Nat.card α = Nat.card β then (Nat.card β).factorial else 0 := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  split_ifs with h
  · simp only [Nat.card_eq_fintype_card] at h ⊢
    rw [Fintype.card_equiv (Fintype.equivOfCardEq h), h]
  · exact Nat.card_eq_zero.2 <| Or.inl ⟨fun e ↦ h (Nat.card_congr e)⟩

end Nat
