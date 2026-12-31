/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Interval.Set.Infinite

/-!
# Separating the points of a finite set

In a densely ordered preorder every nonempty open interval is infinite, so it contains a point
outside any given finite set. Hence finitely many points, none of them in a finite set `s`, separate
the points of `s` (`Set.Finite.exists_finite_disjoint_inter_Ioo_nonempty`).
-/

public section

open Set

/-- **Separating finitely many points.** In a densely ordered preorder, for every finite set `s`
there is a finite set `C` disjoint from `s` that contains a point strictly between any two points
of `s`. -/
theorem Set.Finite.exists_finite_disjoint_inter_Ioo_nonempty {α : Type*} [Preorder α]
    [DenselyOrdered α] {s : Set α} (hs : s.Finite) :
    ∃ C : Set α, C.Finite ∧ Disjoint C s ∧ ∀ a ∈ s, ∀ b ∈ s, a < b → (C ∩ Ioo a b).Nonempty := by
  rcases isEmpty_or_nonempty α with _ | _
  · exact ⟨∅, finite_empty, empty_disjoint s, fun a ↦ isEmptyElim a⟩
  have hex (p : α × α) (hp : p.1 < p.2) : ∃ x, x ∈ Ioo p.1 p.2 \ s :=
    ((Ioo_infinite hp).sdiff hs).nonempty
  choose! x hx using hex
  refine ⟨x '' ((s ×ˢ s) ∩ {p | p.1 < p.2}), ((hs.prod hs).inter_of_left _).image x, ?_,
    fun a ha b hb hab ↦ ⟨x (a, b), mem_image_of_mem x ⟨⟨ha, hb⟩, hab⟩, (hx (a, b) hab).1⟩⟩
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩
  exact (hx p hp.2).2
