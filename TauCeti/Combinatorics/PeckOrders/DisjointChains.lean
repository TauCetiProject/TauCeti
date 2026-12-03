/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Logic.Embedding.Set
public import Mathlib.Order.Grade

/-!
# Disjoint chains between adjacent grades

Using Mathlib’s `GradeOrder`, `exists_orderMatching_of_injective_coverMap` restricts an
injective cover map on one grade to an embedding into the next grade. The pairs in
this matching are disjoint saturated chains of length one.
-/

public section

namespace TauCeti.PeckOrders

/-- An injective map sending each element of grade `i` to an element covering it gives an
order matching into grade `i + 1`. No finiteness is needed for this restriction.

This is the cover-map case of the adjacent-level matching in Stanley,
*Algebraic Combinatorics*, Lemma 4.5. -/
theorem exists_orderMatching_of_injective_coverMap {α : Type*} [Preorder α] [GradeOrder ℕ α]
    {i : ℕ} {f : {x : α // grade ℕ x = i} → α} (hf : Function.Injective f)
    (hcover : ∀ x, x.val ⋖ f x) :
    ∃ e : {x : α // grade ℕ x = i} ↪ {y : α // grade ℕ y = i + 1},
      ∀ x, x.val ⋖ (e x).val := by
  have hgrade (x : {x : α // grade ℕ x = i}) : grade ℕ (f x) = i + 1 := by
    have hsucc : grade ℕ x.val + 1 = grade ℕ (f x) :=
      Nat.covBy_iff_add_one_eq.mp ((hcover x).grade ℕ)
    rw [x.property] at hsucc
    exact hsucc.symm
  -- Restricting the codomain leaves each image unchanged after projecting to `α`.
  exact ⟨Function.Embedding.codRestrict {y | grade ℕ y = i + 1} ⟨f, hf⟩ hgrade, hcover⟩

end TauCeti.PeckOrders
