/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Finite.Basic

/-!
# Finitely many values of a family satisfying a predicate

Let `f i` be a family of elements, `F` a map and `P` a predicate on its values. If the members
`f i` whose values `F (f i)` satisfy `P` form a finite set, then only finitely many values
satisfying `P` are of the form `F (f i)` (`Set.Finite.setOf_exists_eq_and`).

This is how finiteness below a level passes from a family to its values: for instance, if the
solutions of a Floer equation whose classes `f i -ᵥ κ` have area less than `L` represent finitely
many cap classes `f i`, then only finitely many classes of area less than `L` are represented.
-/

public section

namespace Set.Finite

/-- **Finitely many values satisfying a predicate.** If the members `f i` of a family whose values
`F (f i)` satisfy `P` form a finite set, then only finitely many values satisfying `P` are of the
form `F (f i)`. -/
theorem setOf_exists_eq_and {ι α β : Type*} {f : ι → α} {F : α → β} {P : β → Prop}
    (hf : (range fun i : {i // P (F (f i))} ↦ f i).Finite) :
    {b | (∃ i, F (f i) = b) ∧ P b}.Finite := by
  refine (hf.image F).subset ?_
  rintro _ ⟨⟨i, rfl⟩, hb⟩
  exact ⟨f i, ⟨⟨i, hb⟩, rfl⟩, rfl⟩

end Set.Finite
