/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.CoeSort
public import Mathlib.Order.Monotone.Defs
import Mathlib.Order.BooleanAlgebra.Set

/-!
# Objects of a family over a set of indices

Taking the isomorphism closure of the restricted family gives the object property
used to specify allowed factors in a filtration. It is monotone in the set of indices.
-/

public section

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] {I : Type*} (F : I → C)

/-- Objects isomorphic to a member of the family with index in `s`. -/
abbrev ofObjOn (s : Set I) : ObjectProperty C :=
  (ofObj fun j : s ↦ F j).isoClosure

/-- An allowed index and an isomorphism witness membership. -/
theorem ofObjOn_iff {s : Set I} {M : C} :
    ofObjOn F s M ↔ ∃ j ∈ s, Nonempty (M ≅ F j) := by
  simp only [ofObjOn, prop_isoClosure_iff, ofObj_iff]
  exact ⟨fun ⟨_, ⟨j, rfl⟩, e⟩ ↦ ⟨j, j.property, e⟩,
    fun ⟨j, hj, e⟩ ↦ ⟨_, ⟨⟨j, hj⟩, rfl⟩, e⟩⟩

/-- The family contains the object at any allowed index. -/
theorem ofObjOn_apply {s : Set I} {j : I} (hj : j ∈ s) : ofObjOn F s (F j) :=
  (ofObjOn_iff F).mpr ⟨j, hj, ⟨Iso.refl _⟩⟩

/-- Enlarging the set of indices enlarges the class of objects. -/
theorem ofObjOn_monotone : Monotone (ofObjOn F) := by
  intro s t h M hM
  obtain ⟨j, hj, e⟩ := (ofObjOn_iff F).mp hM
  exact (ofObjOn_iff F).mpr ⟨j, h hj, e⟩

/-- Restricting a family to a union gives the join of the two restricted classes. -/
theorem ofObjOn_union (s t : Set I) :
    ofObjOn F (s ∪ t) = ofObjOn F s ⊔ ofObjOn F t := by
  unfold ofObjOn
  rw [← isoClosure_sup]
  apply congrArg ObjectProperty.isoClosure
  funext M
  simp only [prop_sup_iff, ofObj_iff, Subtype.exists, exists_prop, Set.mem_union,
    or_and_right, exists_or]

/-- Split the family into the indices in a set and those outside it. -/
theorem ofObjOn_univ_eq_sup_compl (s : Set I) :
    ofObjOn F Set.univ = ofObjOn F s ⊔ ofObjOn F sᶜ := by
  rw [← ofObjOn_union, Set.union_compl_self]

/-- Pointwise isomorphisms on the allowed labels preserve the restricted family
up to isomorphism. -/
theorem ofObjOn_congr {F G : I → C} {s : Set I} (h : ∀ i ∈ s, Nonempty (F i ≅ G i)) :
    ofObjOn F s = ofObjOn G s := by
  funext M
  apply propext
  rw [ofObjOn_iff, ofObjOn_iff]
  exact ⟨fun ⟨i, hi, ⟨e⟩⟩ ↦ ⟨i, hi, ⟨e ≪≫ (h i hi).some⟩⟩,
    fun ⟨i, hi, ⟨e⟩⟩ ↦ ⟨i, hi, ⟨e ≪≫ (h i hi).some.symm⟩⟩⟩

end CategoryTheory.ObjectProperty
