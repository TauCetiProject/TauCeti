/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Class

/-!
# Transitive sets and ordinals in the language of set theory

This file writes, as formulas of the first-order language of set theory
`FirstOrder.Language.set`, the assertions that a set is transitive, every member of a member of
`x` being a member of `x`, and that a set is a von Neumann ordinal, a transitive set of
transitive sets (Mathlib's `ZFSet.IsTransitive` and `ZFSet.IsOrdinal`). Both formulas are `Δ₀`:
all their quantifiers are bounded by membership. They hold in the universe of sets exactly when
the assertion they express holds, and, by the absoluteness of `Δ₀` formulas
(`FirstOrder.Language.BoundedFormula.IsDeltaZero.formula_realize_val_comp`), so they do in every
transitive set with the inherited membership. In particular a transitive set and the universe of
sets agree on which of its elements are ordinals; this is the first step towards comparing the
ordinals of a ground model with those of an extension.

## Main declarations

* `FirstOrder.Language.set.isTransitiveFormula`, `FirstOrder.Language.set.isOrdinalFormula`: the
  formulas `x` is transitive and `x` is an ordinal.
* `FirstOrder.Language.set.isDeltaZero_isTransitiveFormula`,
  `FirstOrder.Language.set.isDeltaZero_isOrdinalFormula`: they are `Δ₀`.
* `ZFSet.realize_isTransitiveFormula`, `ZFSet.realize_isOrdinalFormula`: their satisfaction in
  the universe of sets.
* `ZFSet.IsTransitive.realize_isTransitiveFormula`, `ZFSet.IsTransitive.realize_isOrdinalFormula`:
  absoluteness of the two formulas for a transitive set. The ordinal formula is also absolute for
  transitive classes (`ZFClass.IsTransitive.realize_isOrdinalFormula`).

## References

* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 12, Lemma 12.10
  (being transitive and being an ordinal are `Δ₀`, hence absolute for transitive models).
* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter IV, Theorem 3.3.
-/

public section

universe u

namespace FirstOrder

namespace Language

open BoundedFormula

namespace set

/-- The formula saying that the set `x` (variable `0`) is transitive:
`∀ y ∈ x, ∀ z ∈ y, z ∈ x`. -/
def isTransitiveFormula : Language.set.Formula (Fin 1) :=
  ((mem.boundedFormula₂ (var (Sum.inr (Fin.last 1))) (var (Sum.inl 0))).allMem &0).allMem
    (var (Sum.inl 0))

/-- The formula saying that the set `x` (variable `0`) is an ordinal: it is transitive, and so is
each of its elements, `∀ w ∈ x, ∀ z ∈ w, ∀ y ∈ z, y ∈ w`. -/
def isOrdinalFormula : Language.set.Formula (Fin 1) :=
  isTransitiveFormula ⊓
    (((mem.boundedFormula₂ (var (Sum.inr (Fin.last 2))) &0).allMem
      (var (Sum.inr (Fin.last 1)))).allMem &0).allMem (var (Sum.inl 0))

@[simp]
theorem isDeltaZero_isTransitiveFormula : isTransitiveFormula.IsDeltaZero := by
  simp [isTransitiveFormula]

@[simp]
theorem isDeltaZero_isOrdinalFormula : isOrdinalFormula.IsDeltaZero := by
  simp [isOrdinalFormula]

end set

end Language

end FirstOrder

namespace ZFSet

open FirstOrder Language BoundedFormula

variable {M : ZFSet.{u}}

/-- In the universe of sets, the formula `x` is transitive holds exactly when `x` is a transitive
set. -/
@[simp]
theorem realize_isTransitiveFormula (v : Fin 1 → ZFSet.{u}) :
    set.isTransitiveFormula.Realize v ↔ (v 0).IsTransitive := by
  simp only [set.isTransitiveFormula, Formula.Realize, realize_allMem, realize_rel₂,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last]
  simp [IsTransitive, subset_def, relMap_mem, Fin.snoc_zero]

/-- In the universe of sets, the formula `x` is an ordinal holds exactly when `x` is a von Neumann
ordinal. -/
@[simp]
theorem realize_isOrdinalFormula (v : Fin 1 → ZFSet.{u}) :
    set.isOrdinalFormula.Realize v ↔ (v 0).IsOrdinal := by
  rw [set.isOrdinalFormula, Formula.realize_inf, realize_isTransitiveFormula,
    isOrdinal_iff_forall_mem_isTransitive]
  simp only [Formula.Realize, realize_allMem, realize_rel₂, Term.realize_var, Sum.elim_inr,
    Fin.snoc_last]
  simp [IsTransitive, subset_def, relMap_mem, Fin.snoc_zero]

/-- **Absoluteness of transitivity**: in a transitive set, an element satisfies the formula `x` is
transitive exactly when it is a transitive set. -/
theorem IsTransitive.realize_isTransitiveFormula (hM : M.IsTransitive) (v : Fin 1 → M) :
    set.isTransitiveFormula.Realize v ↔ (v 0 : ZFSet.{u}).IsTransitive := by
  rw [← set.isDeltaZero_isTransitiveFormula.formula_realize_val_comp hM,
    ZFSet.realize_isTransitiveFormula, Function.comp_apply]

/-- **Absoluteness of ordinals**: in a transitive set, an element satisfies the formula `x` is an
ordinal exactly when it is a von Neumann ordinal. -/
theorem IsTransitive.realize_isOrdinalFormula (hM : M.IsTransitive) (v : Fin 1 → M) :
    set.isOrdinalFormula.Realize v ↔ (v 0 : ZFSet.{u}).IsOrdinal := by
  rw [← set.isDeltaZero_isOrdinalFormula.formula_realize_val_comp hM,
    ZFSet.realize_isOrdinalFormula, Function.comp_apply]

end ZFSet

namespace ZFClass

open FirstOrder Language BoundedFormula

/-- In a transitive class, an element satisfies the formula for being an ordinal exactly when it
is a von Neumann ordinal. -/
theorem IsTransitive.realize_isOrdinalFormula {C : ZFClass.{u}} (hC : C.IsTransitive)
    (v : Fin 1 → C) : set.isOrdinalFormula.Realize v ↔ (v 0 : ZFSet.{u}).IsOrdinal := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_isOrdinalFormula,
    ZFSet.realize_isOrdinalFormula, Function.comp_apply]

end ZFClass
