/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.ZFSet

/-!
# Formulas for singletons, pairs and ordered pairs, and their absoluteness

This file writes the basic set-forming assertions of set theory as formulas of the first-order
language of set theory `FirstOrder.Language.set`: that a set is the singleton of a set, that it
is the unordered pair of two sets, that it is their Kuratowski ordered pair
`⟨x, y⟩ = {{x}, {x, y}}` (Mathlib's `ZFSet.pair`), and that the ordered pair of two sets belongs
to a set. Each formula is stated with explicit variables indexed by `Fin 2` or `Fin 3`, the set
being described coming last, so that it can be placed in a larger formula by relabelling.

In an arbitrary structure for the language of set theory the singleton and unordered-pair
formulas are characterized through the interpretation `RelMap mem ![x, y]` of membership. In a
transitive set `M` with the inherited membership all four formulas are absolute: they hold of
elements of `M` exactly when the assertion they express holds in the universe of sets. The
ordered-pair formula is written with its witnesses bounded by the pair being described, so that
its absoluteness needs no closure property of `M` beyond transitivity: a transitive set need not
contain the singleton of each of its elements, but it contains the elements of each of its
elements.

These formulas are how a structure coded inside a transitive set by sets of ordered pairs, such as
a relation or a preorder of forcing conditions, is described in the first-order language of set
theory.

## Main declarations

* `FirstOrder.Language.set.singletonFormula`, `FirstOrder.Language.set.upairFormula`,
  `FirstOrder.Language.set.pairFormula`, `FirstOrder.Language.set.pairMemFormula`: the formulas
  `y = {x}`, `z = {x, y}`, `z = ⟨x, y⟩` and `⟨x, y⟩ ∈ r`.
* `FirstOrder.Language.set.realize_singletonFormula`,
  `FirstOrder.Language.set.realize_upairFormula`: their satisfaction in any structure.
* `ZFSet.IsTransitive.realize_singletonFormula`, `ZFSet.IsTransitive.realize_upairFormula`,
  `ZFSet.IsTransitive.realize_pairFormula`, `ZFSet.IsTransitive.realize_pairMemFormula`:
  absoluteness of the four formulas for a transitive set.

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

/-- The formula `y = {x}` in the variables `x = 0` and `y = 1`: the elements of `y` are exactly
`x`, `∀ t, t ∈ y ↔ t = x`. -/
def singletonFormula : Language.set.Formula (Fin 2) :=
  ∀' (mem.boundedFormula₂ &0 (var (Sum.inl 1)) ⇔ &0 =' var (Sum.inl 0))

/-- The formula `z = {x, y}` in the variables `x = 0`, `y = 1` and `z = 2`: the elements of `z`
are exactly `x` and `y`, `∀ t, t ∈ z ↔ t = x ∨ t = y`. -/
def upairFormula : Language.set.Formula (Fin 3) :=
  ∀' (mem.boundedFormula₂ &0 (var (Sum.inl 2)) ⇔
    (&0 =' var (Sum.inl 0) ⊔ &0 =' var (Sum.inl 1)))

/-- The formula `z = ⟨x, y⟩` in the variables `x = 0`, `y = 1` and `z = 2`, for the Kuratowski
ordered pair `⟨x, y⟩ = {{x}, {x, y}}`: some element of `z` is `{x}`, some element of `z` is
`{x, y}`, and every element of `z` is `{x}` or `{x, y}`. The existential witnesses are elements
of `z`, which makes the formula absolute for transitive sets
(`ZFSet.IsTransitive.realize_pairFormula`). -/
def pairFormula : Language.set.Formula (Fin 3) :=
  ∃' (mem.boundedFormula₂ &0 (var (Sum.inl 2)) ⊓
      BoundedFormula.relabel (k := 0) ![Sum.inl 0, Sum.inr 0] singletonFormula) ⊓
    ∃' (mem.boundedFormula₂ &0 (var (Sum.inl 2)) ⊓
      BoundedFormula.relabel (k := 0) ![Sum.inl 0, Sum.inl 1, Sum.inr 0] upairFormula) ⊓
    ∀' (mem.boundedFormula₂ &0 (var (Sum.inl 2)) ⟹
      (BoundedFormula.relabel (k := 0) ![Sum.inl 0, Sum.inr 0] singletonFormula ⊔
        BoundedFormula.relabel (k := 0) ![Sum.inl 0, Sum.inl 1, Sum.inr 0] upairFormula))

/-- The formula `⟨x, y⟩ ∈ r` in the variables `x = 0`, `y = 1` and `r = 2`: some element of `r`
is the Kuratowski ordered pair of `x` and `y`. -/
def pairMemFormula : Language.set.Formula (Fin 3) :=
  ∃' (mem.boundedFormula₂ &0 (var (Sum.inl 2)) ⊓
    BoundedFormula.relabel (k := 0) ![Sum.inl 0, Sum.inl 1, Sum.inr 0] pairFormula)

variable {M : Type*} [Language.set.Structure M]

/-- In any structure for the language of set theory, `y = {x}` holds when the elements of `y`
are exactly `x`. -/
@[simp]
theorem realize_singletonFormula (v : Fin 2 → M) :
    singletonFormula.Realize v ↔ ∀ t, RelMap mem ![t, v 1] ↔ t = v 0 := by
  simp [singletonFormula, Formula.Realize, Matrix.empty_eq (default : Fin 0 → M)]

/-- In any structure for the language of set theory, `z = {x, y}` holds when the elements of `z`
are exactly `x` and `y`. -/
@[simp]
theorem realize_upairFormula (v : Fin 3 → M) :
    upairFormula.Realize v ↔ ∀ t, RelMap mem ![t, v 2] ↔ t = v 0 ∨ t = v 1 := by
  simp [upairFormula, Formula.Realize, Matrix.empty_eq (default : Fin 0 → M)]

end set

end Language

end FirstOrder

namespace ZFSet

open FirstOrder Language Structure

variable {M : ZFSet.{u}}

/-- In a transitive set, `y = {x}` holds exactly when `y` is the singleton of `x`. -/
theorem IsTransitive.realize_singletonFormula (hM : M.IsTransitive) (v : Fin 2 → M) :
    set.singletonFormula.Realize v ↔ (v 1 : ZFSet.{u}) = {(v 0 : ZFSet.{u})} := by
  rw [set.realize_singletonFormula,
    hM.coe_eq_iff_forall_mem _ fun z hz ↦ mem_singleton.1 hz ▸ SetLike.coe_mem _]
  simp only [relMap_mem_coe, Matrix.cons_val_zero, Matrix.cons_val_one, mem_singleton,
    SetLike.coe_eq_coe]

/-- In a transitive set, `z = {x, y}` holds exactly when `z` is the unordered pair of `x` and
`y`. -/
theorem IsTransitive.realize_upairFormula (hM : M.IsTransitive) (v : Fin 3 → M) :
    set.upairFormula.Realize v ↔ (v 2 : ZFSet.{u}) = {(v 0 : ZFSet.{u}), (v 1 : ZFSet.{u})} := by
  rw [set.realize_upairFormula, hM.coe_eq_iff_forall_mem _ fun z hz ↦ by
    rcases mem_pair.1 hz with rfl | rfl <;> exact SetLike.coe_mem _]
  simp only [relMap_mem_coe, Matrix.cons_val_zero, Matrix.cons_val_one, mem_pair,
    SetLike.coe_eq_coe]

/-- In a transitive set, `z = ⟨x, y⟩` holds exactly when `z` is the Kuratowski ordered pair of
`x` and `y`. The witnesses `{x}` and `{x, y}` of the formula are elements of the pair, hence of
the transitive set. -/
theorem IsTransitive.realize_pairFormula (hM : M.IsTransitive) (v : Fin 3 → M) :
    set.pairFormula.Realize v ↔ (v 2 : ZFSet.{u}) = pair (v 0 : ZFSet.{u}) (v 1 : ZFSet.{u}) := by
  rw [set.pairFormula, Formula.Realize]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_ex, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_sup, Formula.boundedFormula_realize_relabel,
    hM.realize_singletonFormula, hM.realize_upairFormula, Matrix.empty_eq (default : Fin 0 → M),
    Function.comp_apply, Matrix.Fin.snoc_vecEmpty, BoundedFormula.realize_rel₂, Term.realize_var,
    Sum.elim_inr, Matrix.cons_val_fin_one, Sum.elim_inl, relMap_mem_coe, Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.cons_val, Subtype.exists, Subtype.forall, exists_prop,
    hM.exists_mem_and_iff_exists_mem (v 2).prop, hM.forall_mem_imp_iff_forall_mem (v 2).prop,
    exists_eq_right]
  refine ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ ↦ ext fun w ↦ ?_, fun h ↦ ?_⟩
  · rw [pair, mem_pair]
    exact ⟨h₃ w, by rintro (rfl | rfl) <;> assumption⟩
  · simp [h, pair]

/-- In a transitive set, `⟨x, y⟩ ∈ r` holds exactly when the Kuratowski ordered pair of `x` and
`y` belongs to `r`. The pair, as an element of `r`, is an element of the transitive set. -/
theorem IsTransitive.realize_pairMemFormula (hM : M.IsTransitive) (v : Fin 3 → M) :
    set.pairMemFormula.Realize v ↔
      pair (v 0 : ZFSet.{u}) (v 1 : ZFSet.{u}) ∈ (v 2 : ZFSet.{u}) := by
  rw [set.pairMemFormula, Formula.Realize]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    Formula.boundedFormula_realize_relabel, hM.realize_pairFormula,
    Matrix.empty_eq (default : Fin 0 → M), Function.comp_apply, Matrix.Fin.snoc_vecEmpty,
    BoundedFormula.realize_rel₂, Term.realize_var, Sum.elim_inr, Matrix.cons_val_fin_one,
    Sum.elim_inl, relMap_mem_coe, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val,
    Subtype.exists, exists_prop, hM.exists_mem_and_iff_exists_mem (v 2).prop, exists_eq_right]

end ZFSet
