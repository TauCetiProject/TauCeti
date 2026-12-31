/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Class
import TauCeti.SetTheory.ZFC.Basic

/-!
# Formulas for singletons, pairs and ordered pairs, and their absoluteness

This file writes the basic set-forming assertions of set theory as `Δ₀` formulas of the
first-order language of set theory `FirstOrder.Language.set`: that a set is the singleton of a set,
that it is the unordered pair of two sets, that it is their Kuratowski ordered pair
`⟨x, y⟩ = {{x}, {x, y}}` (Mathlib's `ZFSet.pair`), that the ordered pair of two sets belongs
to a set, that a set is a Kuratowski ordered pair, and that every element of a set is a Kuratowski
ordered pair. The first four formulas are stated with explicit variables indexed by `Fin 2` or
`Fin 3`, the set being described coming last, so that they can be placed in a larger formula by
relabelling.

All six formulas have every quantifier bounded by membership, so they are `Δ₀`. In an arbitrary
structure for the language of set theory the singleton and unordered-pair formulas are
characterized through the interpretation `RelMap mem ![x, y]` of membership. In the universe of
sets, and hence by absoluteness of `Δ₀` formulas in every transitive set and every transitive
class with the inherited membership, all six formulas hold exactly when the assertion they express
holds in the universe of sets.

These formulas are how a structure coded inside a transitive set or class by sets of ordered pairs,
such as a relation or a preorder of forcing conditions, is described in the first-order language of
set theory.

## Main declarations

* `FirstOrder.Language.set.singletonFormula`, `FirstOrder.Language.set.upairFormula`,
  `FirstOrder.Language.set.pairFormula`, `FirstOrder.Language.set.pairMemFormula`,
  `FirstOrder.Language.set.isPairFormula`, `FirstOrder.Language.set.isPairSetFormula`: the `Δ₀`
  formulas `y = {x}`, `z = {x, y}`, `z = ⟨x, y⟩`, `⟨x, y⟩ ∈ r`, `p` is an ordered pair, and `x` is
  a set of ordered pairs.
* `FirstOrder.Language.set.isDeltaZero_singletonFormula`,
  `FirstOrder.Language.set.isDeltaZero_upairFormula`,
  `FirstOrder.Language.set.isDeltaZero_pairFormula`,
  `FirstOrder.Language.set.isDeltaZero_pairMemFormula`,
  `FirstOrder.Language.set.isDeltaZero_isPairFormula`,
  `FirstOrder.Language.set.isDeltaZero_isPairSetFormula`: they are `Δ₀`.
* `FirstOrder.Language.set.realize_singletonFormula`,
  `FirstOrder.Language.set.realize_upairFormula`: their satisfaction in any structure.
* `ZFSet.realize_singletonFormula`, `ZFSet.realize_upairFormula`,
  `ZFSet.realize_pairFormula`, `ZFSet.realize_pairMemFormula`,
  `ZFSet.realize_isPairFormula`, `ZFSet.realize_isPairSetFormula`: their satisfaction in the
  universe of sets.
* `ZFSet.IsTransitive.realize_singletonFormula`, `ZFSet.IsTransitive.realize_upairFormula`,
  `ZFSet.IsTransitive.realize_pairFormula`, `ZFSet.IsTransitive.realize_pairMemFormula`,
  `ZFSet.IsTransitive.realize_isPairFormula`, `ZFSet.IsTransitive.realize_isPairSetFormula`:
  absoluteness of the six formulas for a transitive set.
* `ZFClass.IsTransitive.realize_singletonFormula`, `ZFClass.IsTransitive.realize_upairFormula`,
  `ZFClass.IsTransitive.realize_pairFormula`, `ZFClass.IsTransitive.realize_pairMemFormula`,
  `ZFClass.IsTransitive.realize_isPairFormula`, `ZFClass.IsTransitive.realize_isPairSetFormula`:
  absoluteness of the six formulas for a transitive class.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter I (ordered pairs) and Chapter IV (absoluteness for transitive models).
-/

public section

universe u

namespace FirstOrder

namespace Language

open Structure BoundedFormula

namespace set

/-- The `Δ₀` formula `y = {x}` in the variables `x = 0` and `y = 1`:
`x ∈ y ∧ ∀ t ∈ y, t = x`. -/
def singletonFormula : Language.set.Formula (Fin 2) :=
  mem.boundedFormula₂ (var (Sum.inl 0)) (var (Sum.inl 1)) ⊓
    (&0 =' var (Sum.inl 0)).allMem (var (Sum.inl 1))

/-- The `Δ₀` formula `z = {x, y}` in the variables `x = 0`, `y = 1` and `z = 2`:
`x ∈ z ∧ y ∈ z ∧ ∀ t ∈ z, t = x ∨ t = y`. -/
def upairFormula : Language.set.Formula (Fin 3) :=
  mem.boundedFormula₂ (var (Sum.inl 0)) (var (Sum.inl 2)) ⊓
    mem.boundedFormula₂ (var (Sum.inl 1)) (var (Sum.inl 2)) ⊓
    (&0 =' var (Sum.inl 0) ⊔ &0 =' var (Sum.inl 1)).allMem (var (Sum.inl 2))

/-- The `Δ₀` formula `z = ⟨x, y⟩` in the variables `x = 0`, `y = 1` and `z = 2`, for the
Kuratowski ordered pair `⟨x, y⟩ = {{x}, {x, y}}`: some element of `z` is `{x}`, some element of `z`
is `{x, y}`, and every element of `z` is `{x}` or `{x, y}`. -/
def pairFormula : Language.set.Formula (Fin 3) :=
  (BoundedFormula.relabel (k := 0) ![Sum.inl 0, Sum.inr 0] singletonFormula).exMem
      (var (Sum.inl 2)) ⊓
    (BoundedFormula.relabel (k := 0) ![Sum.inl 0, Sum.inl 1, Sum.inr 0] upairFormula).exMem
      (var (Sum.inl 2)) ⊓
    (BoundedFormula.relabel (k := 0) ![Sum.inl 0, Sum.inr 0] singletonFormula ⊔
      BoundedFormula.relabel (k := 0) ![Sum.inl 0, Sum.inl 1, Sum.inr 0] upairFormula).allMem
      (var (Sum.inl 2))

/-- The `Δ₀` formula `⟨x, y⟩ ∈ r` in the variables `x = 0`, `y = 1` and `r = 2`: some element of
`r` is the Kuratowski ordered pair of `x` and `y`. -/
def pairMemFormula : Language.set.Formula (Fin 3) :=
  (BoundedFormula.relabel (k := 0) ![Sum.inl 0, Sum.inl 1, Sum.inr 0] pairFormula).exMem
    (var (Sum.inl 2))

/-- The `Δ₀` formula saying that `p` (variable `0`) is a Kuratowski ordered pair. -/
def isPairFormula : Language.set.Formula (Fin 1) :=
  ((((BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 3, Sum.inl 0] pairFormula).exMem
    &2).exMem (var (Sum.inl 0))).exMem &0).exMem (var (Sum.inl 0))

/-- The `Δ₀` formula saying that `x` (variable `0`) is a set of Kuratowski ordered pairs. -/
def isPairSetFormula : Language.set.Formula (Fin 1) :=
  (BoundedFormula.relabel (k := 0) ![Sum.inr 0] isPairFormula).allMem (var (Sum.inl 0))

@[simp]
theorem isDeltaZero_singletonFormula : singletonFormula.IsDeltaZero := by
  simp [singletonFormula]

@[simp]
theorem isDeltaZero_upairFormula : upairFormula.IsDeltaZero := by
  simp [upairFormula]

@[simp]
theorem isDeltaZero_pairFormula : pairFormula.IsDeltaZero :=
  (((isDeltaZero_singletonFormula.relabel _).exMem _).inf
    ((isDeltaZero_upairFormula.relabel _).exMem _)).inf
    (((isDeltaZero_singletonFormula.relabel _).sup
      (isDeltaZero_upairFormula.relabel _)).allMem _)

@[simp]
theorem isDeltaZero_pairMemFormula : pairMemFormula.IsDeltaZero :=
  (isDeltaZero_pairFormula.relabel _).exMem _

@[simp]
theorem isDeltaZero_isPairFormula : isPairFormula.IsDeltaZero := by
  simp [isPairFormula, IsDeltaZero.relabel]

@[simp]
theorem isDeltaZero_isPairSetFormula : isPairSetFormula.IsDeltaZero := by
  simp [isPairSetFormula, IsDeltaZero.relabel]

variable {M : Type*} [Language.set.Structure M]

/-- In any structure for the language of set theory, `y = {x}` holds when the elements of `y`
are exactly `x`. -/
theorem realize_singletonFormula (v : Fin 2 → M) :
    singletonFormula.Realize v ↔ ∀ t, RelMap mem ![t, v 1] ↔ t = v 0 := by
  simp only [singletonFormula, Formula.Realize, realize_inf, realize_rel₂, Term.realize_var,
    Sum.elim_inl, realize_allMem, realize_bdEqual, Matrix.empty_eq (default : Fin 0 → M)]
  simp only [Fin.snoc_zero, Function.comp_apply]
  exact ⟨fun ⟨h0, hall⟩ t ↦ ⟨fun ht ↦ hall t ht, fun h ↦ by simpa [h] using h0⟩,
    fun h ↦ ⟨by simpa using (h (v 0)).2 rfl, fun t ht ↦ (h t).1 ht⟩⟩

/-- In any structure for the language of set theory, `z = {x, y}` holds when the elements of `z`
are exactly `x` and `y`. -/
theorem realize_upairFormula (v : Fin 3 → M) :
    upairFormula.Realize v ↔ ∀ t, RelMap mem ![t, v 2] ↔ t = v 0 ∨ t = v 1 := by
  simp only [upairFormula, Formula.Realize, realize_inf, realize_rel₂, Term.realize_var,
    Sum.elim_inl, realize_allMem, realize_sup, realize_bdEqual,
    Matrix.empty_eq (default : Fin 0 → M)]
  simp only [Fin.snoc_zero, Function.comp_apply]
  refine ⟨fun ⟨⟨h0, h1⟩, hall⟩ t ↦ ⟨fun ht ↦ hall t ht, ?_⟩,
    fun h ↦ ⟨⟨by simpa using (h (v 0)).2 (.inl rfl), by simpa using (h (v 1)).2 (.inr rfl)⟩,
      fun t ht ↦ (h t).1 ht⟩⟩
  rintro (rfl | rfl) <;> simpa

end set

end Language

end FirstOrder

namespace ZFSet

open FirstOrder Language Structure

variable {M : ZFSet.{u}}

/-- In the universe of sets, `y = {x}` holds exactly when `y` is the singleton of `x`. -/
@[simp]
theorem realize_singletonFormula (v : Fin 2 → ZFSet.{u}) :
    set.singletonFormula.Realize v ↔ v 1 = {v 0} := by
  rw [set.realize_singletonFormula, ZFSet.ext_iff]
  simp [relMap_mem]

/-- In the universe of sets, `z = {x, y}` holds exactly when `z` is the unordered pair of `x` and
`y`. -/
@[simp]
theorem realize_upairFormula (v : Fin 3 → ZFSet.{u}) :
    set.upairFormula.Realize v ↔ v 2 = {v 0, v 1} := by
  rw [set.realize_upairFormula, ZFSet.ext_iff]
  simp [relMap_mem]

/-- In the universe of sets, `z = ⟨x, y⟩` holds exactly when `z` is the Kuratowski ordered pair of
`x` and `y`. -/
@[simp]
theorem realize_pairFormula (v : Fin 3 → ZFSet.{u}) :
    set.pairFormula.Realize v ↔ v 2 = pair (v 0) (v 1) := by
  rw [set.pairFormula, Formula.Realize, ZFSet.ext_iff]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_exMem,
    BoundedFormula.realize_allMem, BoundedFormula.realize_sup, Term.realize_var, Sum.elim_inl,
    relMap_mem, Matrix.cons_val_zero, Matrix.cons_val_one,
    Formula.boundedFormula_realize_relabel, ZFSet.realize_singletonFormula,
    ZFSet.realize_upairFormula, Fin.snoc_zero,
    Function.comp_apply, Sum.elim_inr, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
    pair, mem_insert_iff, mem_singleton]
  constructor
  · rintro ⟨⟨⟨_, ha, rfl⟩, ⟨_, hab, rfl⟩⟩, hall⟩ t
    exact ⟨hall t, fun h ↦ h.elim (· ▸ ha) (· ▸ hab)⟩
  · intro h
    exact ⟨⟨⟨{v 0}, (h _).2 (.inl rfl), rfl⟩, ⟨{v 0, v 1}, (h _).2 (.inr rfl), rfl⟩⟩,
      fun t ht ↦ (h t).1 ht⟩

/-- In the universe of sets, `⟨x, y⟩ ∈ r` holds exactly when the Kuratowski ordered pair of `x` and
`y` belongs to `r`. -/
@[simp]
theorem realize_pairMemFormula (v : Fin 3 → ZFSet.{u}) :
    set.pairMemFormula.Realize v ↔ pair (v 0) (v 1) ∈ v 2 := by
  rw [set.pairMemFormula, Formula.Realize]
  simp [Formula.boundedFormula_realize_relabel, relMap_mem, Fin.snoc_zero]

/-- In the universe of sets, `isPairFormula` holds of `p` exactly when `p` is a Kuratowski
ordered pair. -/
@[simp]
theorem realize_isPairFormula (v : Fin 1 → ZFSet.{u}) :
    set.isPairFormula.Realize v ↔ ∃ a b, v 0 = pair a b := by
  have hr : set.isPairFormula.Realize v ↔
      ∃ s ∈ v 0, ∃ a ∈ s, ∃ t ∈ v 0, ∃ b ∈ t, v 0 = pair a b := by
    rw [set.isPairFormula, Formula.Realize]
    simp [relMap_mem, Fin.snoc]
  rw [hr]
  exact ⟨fun ⟨_, _, a, _, _, _, b, _, h⟩ ↦ ⟨a, b, h⟩,
    fun ⟨a, b, h⟩ ↦ ⟨_, h ▸ singleton_mem_pair a b, a, mem_singleton.2 rfl,
      _, h ▸ pair_mem_pair a b, b, mem_pair.2 (.inr rfl), h⟩⟩

/-- In the universe of sets, `isPairSetFormula` holds of `x` exactly when every element of `x` is
a Kuratowski ordered pair. -/
@[simp]
theorem realize_isPairSetFormula (v : Fin 1 → ZFSet.{u}) :
    set.isPairSetFormula.Realize v ↔ ∀ p ∈ v 0, ∃ a b, p = pair a b := by
  rw [set.isPairSetFormula, Formula.Realize]
  simp [relMap_mem, Fin.snoc]

/-- In a transitive set, `y = {x}` holds exactly when `y` is the singleton of `x`. -/
theorem IsTransitive.realize_singletonFormula (hM : M.IsTransitive) (v : Fin 2 → M) :
    set.singletonFormula.Realize v ↔ (v 1 : ZFSet.{u}) = {(v 0 : ZFSet.{u})} := by
  rw [← set.isDeltaZero_singletonFormula.formula_realize_val_comp hM,
    ZFSet.realize_singletonFormula, Function.comp_apply, Function.comp_apply]

/-- In a transitive set, `z = {x, y}` holds exactly when `z` is the unordered pair of `x` and
`y`. -/
theorem IsTransitive.realize_upairFormula (hM : M.IsTransitive) (v : Fin 3 → M) :
    set.upairFormula.Realize v ↔ (v 2 : ZFSet.{u}) = {(v 0 : ZFSet.{u}), (v 1 : ZFSet.{u})} := by
  rw [← set.isDeltaZero_upairFormula.formula_realize_val_comp hM,
    ZFSet.realize_upairFormula, Function.comp_apply, Function.comp_apply, Function.comp_apply]

/-- In a transitive set, `z = ⟨x, y⟩` holds exactly when `z` is the Kuratowski ordered pair of
`x` and `y`. -/
theorem IsTransitive.realize_pairFormula (hM : M.IsTransitive) (v : Fin 3 → M) :
    set.pairFormula.Realize v ↔ (v 2 : ZFSet.{u}) = pair (v 0 : ZFSet.{u}) (v 1 : ZFSet.{u}) := by
  rw [← set.isDeltaZero_pairFormula.formula_realize_val_comp hM,
    ZFSet.realize_pairFormula, Function.comp_apply, Function.comp_apply, Function.comp_apply]

/-- In a transitive set, `⟨x, y⟩ ∈ r` holds exactly when the Kuratowski ordered pair of `x` and
`y` belongs to `r`. -/
theorem IsTransitive.realize_pairMemFormula (hM : M.IsTransitive) (v : Fin 3 → M) :
    set.pairMemFormula.Realize v ↔
      pair (v 0 : ZFSet.{u}) (v 1 : ZFSet.{u}) ∈ (v 2 : ZFSet.{u}) := by
  rw [← set.isDeltaZero_pairMemFormula.formula_realize_val_comp hM,
    ZFSet.realize_pairMemFormula, Function.comp_apply, Function.comp_apply, Function.comp_apply]

/-- In a transitive set, `isPairFormula` holds of `p` exactly when `p` is a Kuratowski ordered
pair. -/
theorem IsTransitive.realize_isPairFormula (hM : M.IsTransitive) (v : Fin 1 → M) :
    set.isPairFormula.Realize v ↔ ∃ a b, (v 0 : ZFSet.{u}) = pair a b := by
  rw [← set.isDeltaZero_isPairFormula.formula_realize_val_comp hM, ZFSet.realize_isPairFormula]
  rfl

/-- In a transitive set, `isPairSetFormula` holds of `x` exactly when every element of `x` is a
Kuratowski ordered pair. -/
theorem IsTransitive.realize_isPairSetFormula (hM : M.IsTransitive) (v : Fin 1 → M) :
    set.isPairSetFormula.Realize v ↔ ∀ p ∈ (v 0 : ZFSet.{u}), ∃ a b, p = pair a b := by
  rw [← set.isDeltaZero_isPairSetFormula.formula_realize_val_comp hM,
    ZFSet.realize_isPairSetFormula]
  rfl

end ZFSet

namespace ZFClass

open FirstOrder Language

variable {C : ZFClass.{u}}

/-- In a transitive class, `y = {x}` holds exactly when `y` is the singleton of `x`. -/
theorem IsTransitive.realize_singletonFormula (hC : C.IsTransitive) (v : Fin 2 → C) :
    set.singletonFormula.Realize v ↔ (v 1 : ZFSet.{u}) = {(v 0 : ZFSet.{u})} := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_singletonFormula,
    ZFSet.realize_singletonFormula, Function.comp_apply, Function.comp_apply]

/-- In a transitive class, `z = {x, y}` holds exactly when `z` is the unordered pair of `x` and
`y`. -/
theorem IsTransitive.realize_upairFormula (hC : C.IsTransitive) (v : Fin 3 → C) :
    set.upairFormula.Realize v ↔ (v 2 : ZFSet.{u}) = {(v 0 : ZFSet.{u}), (v 1 : ZFSet.{u})} := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_upairFormula,
    ZFSet.realize_upairFormula, Function.comp_apply, Function.comp_apply, Function.comp_apply]

/-- In a transitive class, `z = ⟨x, y⟩` holds exactly when `z` is the Kuratowski ordered pair of
`x` and `y`. -/
theorem IsTransitive.realize_pairFormula (hC : C.IsTransitive) (v : Fin 3 → C) :
    set.pairFormula.Realize v ↔ (v 2 : ZFSet.{u}) = ZFSet.pair (v 0 : ZFSet.{u}) (v 1) := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_pairFormula,
    ZFSet.realize_pairFormula, Function.comp_apply, Function.comp_apply, Function.comp_apply]

/-- In a transitive class, `⟨x, y⟩ ∈ r` holds exactly when the Kuratowski ordered pair of `x` and
`y` belongs to `r`. -/
theorem IsTransitive.realize_pairMemFormula (hC : C.IsTransitive) (v : Fin 3 → C) :
    set.pairMemFormula.Realize v ↔
      ZFSet.pair (v 0 : ZFSet.{u}) (v 1) ∈ (v 2 : ZFSet.{u}) := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_pairMemFormula,
    ZFSet.realize_pairMemFormula, Function.comp_apply, Function.comp_apply, Function.comp_apply]

/-- Absoluteness of being a Kuratowski ordered pair for transitive classes. -/
theorem IsTransitive.realize_isPairFormula (hC : C.IsTransitive) (v : Fin 1 → C) :
    set.isPairFormula.Realize v ↔ ∃ a b, (v 0 : ZFSet.{u}) = ZFSet.pair a b := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_isPairFormula, ZFSet.realize_isPairFormula]
  rfl

/-- Absoluteness of being a set of ordered pairs for transitive classes. -/
theorem IsTransitive.realize_isPairSetFormula (hC : C.IsTransitive) (v : Fin 1 → C) :
    set.isPairSetFormula.Realize v ↔
      ∀ p ∈ (v 0 : ZFSet.{u}), ∃ a b, p = ZFSet.pair a b := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_isPairSetFormula,
    ZFSet.realize_isPairSetFormula]
  rfl

end ZFClass
