/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import TauCeti.CategoryTheory.Bicategory.Basic

/-!
# Whiskering coherence in strict bicategories

In a strict bicategory, whiskering identities involving associators reduce to
heterogeneous equalities (`HEq`) because the boundary `1`-cells coincide up to
definitional or propositional associativity.

## Main results

* `CategoryTheory.Bicategory.whisker_assoc_heq`: left and right whiskering associate
  heterogeneously.
* `CategoryTheory.Bicategory.comp_whiskerLeft_heq`: left whiskering by a composite
  agrees heterogeneously with iterated left whiskering.
* `CategoryTheory.Bicategory.whiskerRight_comp_heq`: right whiskering by a composite
  agrees heterogeneously with iterated right whiskering.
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

/-- In a strict bicategory, left and right whiskering associate heterogeneously. -/
theorem whisker_assoc_heq {a b c d : B} (p : a ⟶ b) {u v : b ⟶ c} (α : u ⟶ v) (r : c ⟶ d) :
    (p ◁ α) ▷ r ≍ p ◁ (α ▷ r) := by
  rw [whisker_assoc]
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, heq_eq_eq]

/-- In a strict bicategory, left whiskering by a composite agrees heterogeneously with
iterated left whiskering. -/
theorem comp_whiskerLeft_heq {a b c d : B}
    (p : a ⟶ b) (q : b ⟶ c) {u v : c ⟶ d} (α : u ⟶ v) :
    (p ≫ q) ◁ α ≍ p ◁ (q ◁ α) := by
  rw [comp_whiskerLeft]
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, heq_eq_eq]

/-- In a strict bicategory, right whiskering by a composite agrees heterogeneously with
iterated right whiskering. -/
theorem whiskerRight_comp_heq {a b c d : B}
    {u v : a ⟶ b} (α : u ⟶ v) (r : b ⟶ c) (s : c ⟶ d) :
    α ▷ (r ≫ s) ≍ (α ▷ r) ▷ s := by
  rw [whiskerRight_comp]
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, heq_eq_eq]

/-- In a strict bicategory, left whiskering a doubly whiskered `2`-cell agrees
heterogeneously with merging the two left-whiskering `1`-cells. -/
theorem whiskerLeft_whiskerLeft_whiskerRight_heq {a b c d e : B}
    (p : a ⟶ b) (q : b ⟶ c) {u v : c ⟶ d} (α : u ⟶ v) (r : d ⟶ e) :
    p ◁ ((q ◁ α) ▷ r) ≍ ((p ≫ q) ◁ α) ▷ r :=
  (whisker_assoc_heq p (q ◁ α) r).symm.trans <|
    whiskerRight_heq (Strict.assoc p q u).symm (Strict.assoc p q v).symm
      (comp_whiskerLeft_heq p q α).symm rfl

end CategoryTheory.Bicategory
