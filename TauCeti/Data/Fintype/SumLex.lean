/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Sum.Order
import Mathlib.Logic.Equiv.Sum

/-!
# Sums over lexicographic sums

`Fintype.sum_lex_ne_inl` splits a sum after deleting a left index into the remaining left indices
and all right indices, using `Equiv.subtypeSum`.
-/

public section

namespace Fintype

/-- A sum over a lexicographic sum with one left index removed splits into a sum over
the remaining left indices and a sum over all right indices. -/
theorem sum_lex_ne_inl {α β γ : Type*} [Fintype α] [Fintype β] [AddCommMonoid γ] (a : α)
    [DecidablePred (fun i : α ↦ i ≠ a)]
    [DecidablePred (fun x : α ⊕ₗ β ↦ x ≠ toLex (Sum.inl a))]
    (f : {x : α ⊕ₗ β // x ≠ toLex (Sum.inl a)} → γ) :
    ∑ x, f x = (∑ i : {i : α // i ≠ a}, f ⟨toLex (Sum.inl i.val), by simpa using i.property⟩) +
      ∑ j : β, f ⟨toLex (Sum.inr j), by simp⟩ := by
  let e : {x : α ⊕ₗ β // x ≠ toLex (Sum.inl a)} ≃ {i : α // i ≠ a} ⊕ β :=
    ((toLex : α ⊕ β ≃ α ⊕ₗ β).subtypeEquivOfSubtype.symm.trans
      (Equiv.subtypeSum (p := fun x ↦ toLex x ≠ toLex (Sum.inl a)))).trans
      ((Equiv.subtypeEquivRight fun _ ↦ by simp).sumCongr (Equiv.subtypeUnivEquiv fun _ ↦ by simp))
  exact (e.symm.sum_comp f).symm.trans (Fintype.sum_sum_type (f ∘ e.symm))

end Fintype
