/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Cylinders
import TauCeti.Data.Set.Pi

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
  obtain ⟨I, t, hI, ht⟩ := hx.eq_preimage_restrict_countable
  have h : (I.pi fun i => {x i}) ⊆ {x} := by
    intro y hy
    have heq : I.domRestrict y = I.domRestrict x :=
      domRestrict_eq_iff.2 fun i hi => mem_singleton_iff.1 (hy i hi)
    have hxmem : x ∈ I.domRestrict ⁻¹' t := ht ▸ mem_singleton x
    rw [ht, mem_preimage, heq]
    exact hxmem
  rwa [eq_univ_of_pi_singleton_subset h, countable_univ_iff] at hI
