/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Finite sets of values and of representatives

Let `f i` be a family of elements, `F` a map and `P` a predicate on its values. If the members
`f i` whose values `F (f i)` satisfy `P` form a finite set, then only finitely many values
satisfying `P` are of the form `F (f i)` (`Set.Finite.setOf_exists_eq_and`).

This is how finiteness below a level passes from a family to its values: for instance, if the
solutions of a Floer equation whose classes `f i -ᵥ κ` have area less than `L` represent finitely
many cap classes `f i`, then only finitely many classes of area less than `L` are represented.

If every point of a set `s` is related to a point of a finite set `t`, then finitely many points of
`s` represent all of `s`, in the sense that every point of `s` has a related point in common with
one of them (`Set.Finite.exists_finite_subset_forall_exists_rel`). For instance, if the solutions of
an equation lie on finitely many lines, one solution on each line that carries any is enough.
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

/-- **Finitely many representatives.** If every point of `s` is related by `r` to a point of the
finite set `t`, then there is a finite subset `u` of `s` such that every point of `s` has a related
point in common with some point of `u`. -/
theorem exists_finite_subset_forall_exists_rel {α β : Type*} {s : Set α} {t : Set β}
    (ht : t.Finite) {r : α → β → Prop} (h : ∀ x ∈ s, ∃ y ∈ t, r x y) :
    ∃ u ⊆ s, u.Finite ∧ ∀ x ∈ s, ∃ z ∈ u, ∃ y, r x y ∧ r z y := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨∅, subset_rfl, Set.finite_empty, by simp⟩
  have : Nonempty β := let ⟨y₀, _⟩ := h x₀ hx₀; ⟨y₀⟩
  choose! f hft hf using h
  obtain ⟨u, hus, hu, hfu⟩ :=
    (ht.subset (Set.image_subset_iff.2 hft)).exists_subset_finite_image_eq subset_rfl
  refine ⟨u, hus, hu, fun x hx ↦ ?_⟩
  obtain ⟨z, hz, hzx⟩ : f x ∈ f '' u := hfu ▸ Set.mem_image_of_mem f hx
  exact ⟨z, hz, f x, hf x hx, hzx ▸ hf z (hus hz)⟩

end Set.Finite
