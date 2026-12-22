/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Cylinders

/-!
# Singletons in product σ-algebras

In a product of nontrivial spaces, a measurable singleton forces the index type to be countable.
Measurable sets depend on countably many coordinates, whereas specifying a point must constrain
every coordinate.
-/

public section

open MeasureTheory Set

/-- If a singleton is measurable in the product σ-algebra of nontrivial spaces, then there are
only countably many factors. -/
theorem MeasurableSet.countable_index_of_singleton_pi {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, Nontrivial (X i)] {x : ∀ i, X i}
    (hx : MeasurableSet ({x} : Set (∀ i, X i))) : Countable ι := by
  classical
  obtain ⟨I, t, hI, ht⟩ := hx.eq_preimage_restrict_countable
  refine countable_univ_iff.1 (hI.mono fun i _ => ?_)
  by_contra hi
  obtain ⟨y, hy⟩ := exists_ne (x i)
  have heq : I.domRestrict (Function.update x i y) = I.domRestrict x := by
    funext j
    exact Function.update_of_ne (a := (j : ι)) (a' := i) (by rintro rfl; exact hi j.property) y x
  have hmem : Function.update x i y ∈ ({x} : Set (∀ i, X i)) := by
    rw [ht, mem_preimage, heq, ← mem_preimage, ← ht]
    exact mem_singleton x
  exact hy (by simpa using congrFun (mem_singleton_iff.1 hmem) i)
