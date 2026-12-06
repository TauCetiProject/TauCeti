/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# Whiskering coherence in strict bicategories

In a strict bicategory, whiskering identities involving associators reduce to
heterogeneous equalities (`HEq`) because the boundary `1`-cells coincide up to
definitional or propositional associativity.

## Main results

* `CategoryTheory.Bicategory.whiskerLeft_whiskerLeft_whiskerRight_heq`: left
  whiskering a doubly whiskered `2`-cell agrees heterogeneously with merging the
  two left-whiskering `1`-cells.

## References

* Mathlib's `CategoryTheory.Bicategory.Strict` strictness laws.
-/

public section

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- In a strict bicategory, left whiskering a doubly whiskered `2`-cell agrees
heterogeneously with merging the two left-whiskering `1`-cells. -/
theorem whiskerLeft_whiskerLeft_whiskerRight_heq {a b c d e : B}
    (p : a ⟶ b) (q : b ⟶ c) {u v : c ⟶ d} (α : u ⟶ v) (r : d ⟶ e) :
    p ◁ ((q ◁ α) ▷ r) ≍ ((p ≫ q) ◁ α) ▷ r := by
  rw [whisker_assoc_symm]
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  rw [comp_whiskerLeft_symm]
  simp only [comp_whiskerRight, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_whiskerRight, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, heq_eq_eq]

end CategoryTheory.Bicategory
