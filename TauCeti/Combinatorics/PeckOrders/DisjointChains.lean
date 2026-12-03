/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Logic.Embedding.Set
public import TauCeti.Order.Grade

/-!
# Disjoint chains between adjacent grades

`exists_embedding_grade_add_one_of_injective_of_covBy` uses `CovBy.grade_eq_add_one`
to restrict the codomain of a given injective map whose images cover their preimages.
The original elements and their images form disjoint two-element saturated chains.
-/

public section

namespace TauCeti.PeckOrders

/-- An injective map sending each element of grade `i` to an element covering it restricts
to an embedding into grade `i + 1` with the same underlying values. -/
theorem exists_embedding_grade_add_one_of_injective_of_covBy {α : Type*}
    [Preorder α] [GradeOrder ℕ α] {i : ℕ} {f : {x : α // grade ℕ x = i} → α}
    (hf : Function.Injective f) (hcover : ∀ x, x.val ⋖ f x) :
    ∃ e : {x : α // grade ℕ x = i} ↪ {y : α // grade ℕ y = i + 1},
      ∀ x, (e x).val = f x := by
  have hgrade (x : {x : α // grade ℕ x = i}) : grade ℕ (f x) = i + 1 :=
    (hcover x).grade_eq_add_one.trans (congrArg (· + 1) x.property)
  exact ⟨Function.Embedding.codRestrict {y | grade ℕ y = i + 1} ⟨f, hf⟩ hgrade, fun _ ↦ rfl⟩

end TauCeti.PeckOrders
