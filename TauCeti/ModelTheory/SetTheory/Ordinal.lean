/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Class

/-!
# Inclusion, transitive sets and ordinals in the language of set theory

This file writes, as formulas of the first-order language of set theory
`FirstOrder.Language.set`, the assertions that a set is a subset of another, that a set is
transitive, every member of a member of `x` being a member of `x`, and that a set is a von Neumann
ordinal, a transitive set of transitive sets (Mathlib's `ZFSet.IsTransitive` and
`ZFSet.IsOrdinal`). The three formulas are `Δ₀`: all their quantifiers are bounded by membership.
They hold in the universe of sets exactly when the assertion they express holds, and, by the
absoluteness of `Δ₀` formulas
(`FirstOrder.Language.BoundedFormula.IsDeltaZero.formula_realize_val_comp` and
`ZFClass.IsTransitive.formula_realize_val_comp`), so they do in every transitive set and every
transitive class with the inherited membership. In particular a transitive set and the universe of
sets agree on which of its elements are ordinals; this is the first step towards comparing the
ordinals of a ground model with those of an extension.

## Main declarations

* `FirstOrder.Language.set.subsetFormula`, `FirstOrder.Language.set.isTransitiveFormula`,
  `FirstOrder.Language.set.isOrdinalFormula`: the formulas `x ⊆ y`, `x` is transitive and `x` is an
  ordinal.
* `FirstOrder.Language.set.realize_subsetFormula`: the meaning of the formula `x ⊆ y` in a structure
  for the language of set theory.
* `FirstOrder.Language.set.isDeltaZero_subsetFormula`,
  `FirstOrder.Language.set.isDeltaZero_isTransitiveFormula`,
  `FirstOrder.Language.set.isDeltaZero_isOrdinalFormula`: they are `Δ₀`.
* `ZFSet.realize_subsetFormula`, `ZFSet.realize_isTransitiveFormula`,
  `ZFSet.realize_isOrdinalFormula`: their satisfaction in the universe of sets.
* `ZFSet.IsTransitive.realize_subsetFormula`, `ZFSet.IsTransitive.realize_isTransitiveFormula`,
  `ZFSet.IsTransitive.realize_isOrdinalFormula`: absoluteness of the three formulas for a transitive
  set.
* `ZFClass.IsTransitive.realize_subsetFormula`, `ZFClass.IsTransitive.realize_isTransitiveFormula`,
  `ZFClass.IsTransitive.realize_isOrdinalFormula`: absoluteness of the three formulas for a
  transitive class.
* `ZFClass.IsTransitive.isOrdinal_apply_iff`: a map between transitive classes preserving and
  reflecting `isOrdinalFormula` preserves and reflects being a von Neumann ordinal.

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

variable {α : Type*}

/-- The formula saying that the set `x` (variable `i`) is a subset of the set `y` (variable `j`):
`∀ t ∈ x, t ∈ y`. -/
def subsetFormula (i j : α) : Language.set.Formula α :=
  (mem.boundedFormula₂ &0 (var (Sum.inl j))).allMem (var (Sum.inl i))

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
theorem isDeltaZero_subsetFormula (i j : α) : (subsetFormula i j).IsDeltaZero := by
  simp [subsetFormula]

/-- The formula `x ⊆ y` holds in a structure for the language of set theory when every member of `x`
in the structure is a member of `y`. -/
theorem realize_subsetFormula {N : Type*} [Language.set.Structure N] (v : α → N) (i j : α) :
    (subsetFormula i j).Realize v ↔
      ∀ t, Structure.RelMap mem ![t, v i] → Structure.RelMap mem ![t, v j] := by
  simp [subsetFormula, Formula.Realize, Fin.snoc_zero]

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

variable {M : ZFSet.{u}} {α : Type*}

/-- In the universe of sets, the formula `x ⊆ y` holds exactly when `x` is a subset of `y`. -/
@[simp]
theorem realize_subsetFormula (v : α → ZFSet.{u}) (i j : α) :
    (set.subsetFormula i j).Realize v ↔ v i ⊆ v j := by
  simp [set.realize_subsetFormula, subset_def]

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

/-- **Absoluteness of inclusion**: in a transitive set, two elements satisfy the formula `x ⊆ y`
exactly when the first is a subset of the second. -/
theorem IsTransitive.realize_subsetFormula (hM : M.IsTransitive) (v : α → M) (i j : α) :
    (set.subsetFormula i j).Realize v ↔ (v i : ZFSet.{u}) ⊆ v j := by
  rw [← (set.isDeltaZero_subsetFormula i j).formula_realize_val_comp hM,
    ZFSet.realize_subsetFormula, Function.comp_apply, Function.comp_apply]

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

open FirstOrder Language

variable {C : ZFClass.{u}} {α : Type*}

/-- **Absoluteness of inclusion**: in a transitive class, two elements satisfy the formula `x ⊆ y`
exactly when the first is a subset of the second. -/
theorem IsTransitive.realize_subsetFormula (hC : C.IsTransitive) (v : α → C) (i j : α) :
    (set.subsetFormula i j).Realize v ↔ (v i : ZFSet.{u}) ⊆ (v j : ZFSet.{u}) := by
  rw [← hC.formula_realize_val_comp (set.isDeltaZero_subsetFormula i j),
    ZFSet.realize_subsetFormula, Function.comp_apply, Function.comp_apply]

/-- **Absoluteness of transitivity**: in a transitive class, an element satisfies the formula `x` is
transitive exactly when it is a transitive set. -/
theorem IsTransitive.realize_isTransitiveFormula (hC : C.IsTransitive) (v : Fin 1 → C) :
    set.isTransitiveFormula.Realize v ↔ (v 0 : ZFSet.{u}).IsTransitive := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_isTransitiveFormula,
    ZFSet.realize_isTransitiveFormula, Function.comp_apply]

/-- **Absoluteness of ordinals**: in a transitive class, an element satisfies the formula `x` is an
ordinal exactly when it is a von Neumann ordinal. -/
theorem IsTransitive.realize_isOrdinalFormula (hC : C.IsTransitive) (v : Fin 1 → C) :
    set.isOrdinalFormula.Realize v ↔ (v 0 : ZFSet.{u}).IsOrdinal := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_isOrdinalFormula,
    ZFSet.realize_isOrdinalFormula, Function.comp_apply]

/-- A map between transitive classes that preserves and reflects `isOrdinalFormula` preserves
and reflects being a von Neumann ordinal. -/
theorem IsTransitive.isOrdinal_apply_iff (hC : C.IsTransitive) {D : ZFClass.{u}}
    (hD : D.IsTransitive) {g : C → D}
    (hg : ∀ x : C, set.isOrdinalFormula.Realize (g ∘ ![x]) ↔ set.isOrdinalFormula.Realize ![x])
    (x : C) : (g x : ZFSet.{u}).IsOrdinal ↔ (x : ZFSet.{u}).IsOrdinal := by
  have hcomp : g ∘ ![x] = ![g x] := (FinVec.map_eq g ![x]).symm
  have h : set.isOrdinalFormula.Realize ![g x] ↔ set.isOrdinalFormula.Realize ![x] :=
    hcomp ▸ hg x
  simpa only [Matrix.cons_val_zero] using
    (hD.realize_isOrdinalFormula ![g x]).symm.trans (h.trans (hC.realize_isOrdinalFormula ![x]))

end ZFClass
