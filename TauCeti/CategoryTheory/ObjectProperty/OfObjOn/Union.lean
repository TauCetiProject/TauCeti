/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice
public import TauCeti.CategoryTheory.ObjectProperty.OfObjOn
import Mathlib.Order.BooleanAlgebra.Set

/-!
# Unions of indexed families of objects

Restricting a family to two sets of indices and taking the join gives the class
over their union. In particular a cut and its complement recover the whole family.
Separating these identities keeps the complete lattice of object properties out
of the basic definition of `ofObjOn`.
-/

public section

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] {I : Type*} (F : I → C)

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

end CategoryTheory.ObjectProperty
