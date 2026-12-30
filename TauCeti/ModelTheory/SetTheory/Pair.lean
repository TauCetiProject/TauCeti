/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Class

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
* `ZFClass.IsTransitive.realize_singletonFormula`, `ZFClass.IsTransitive.realize_upairFormula`,
  `ZFClass.IsTransitive.realize_pairFormula`, `ZFClass.IsTransitive.realize_pairMemFormula`:
  absoluteness of the four formulas for a transitive class.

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
  have hv (x : ZFSet.{u}) : x ∈ (v 2 : ZFSet.{u}) ∧ x ∈ M ↔ x ∈ (v 2 : ZFSet.{u}) :=
    and_iff_left_of_imp (hM.mem_trans · (v 2).prop)
  rw [set.pairFormula, Formula.Realize, ZFSet.ext_iff]
  simp [Formula.boundedFormula_realize_relabel, hM.realize_singletonFormula,
    hM.realize_upairFormula, Matrix.empty_eq (default : Fin 0 → M),
    hM.forall_mem_imp_iff_forall_mem (v 2).prop, hv, pair, iff_def, forall_and, or_imp, and_comm]

/-- In a transitive set, `⟨x, y⟩ ∈ r` holds exactly when the Kuratowski ordered pair of `x` and
`y` belongs to `r`. The pair, as an element of `r`, is an element of the transitive set. -/
theorem IsTransitive.realize_pairMemFormula (hM : M.IsTransitive) (v : Fin 3 → M) :
    set.pairMemFormula.Realize v ↔
      pair (v 0 : ZFSet.{u}) (v 1 : ZFSet.{u}) ∈ (v 2 : ZFSet.{u}) := by
  rw [set.pairMemFormula, Formula.Realize]
  calc _ ↔ ∃ a ∈ M, a ∈ (v 2 : ZFSet.{u}) ∧ a = pair (v 0 : ZFSet.{u}) (v 1 : ZFSet.{u}) := by
        simp [Formula.boundedFormula_realize_relabel, hM.realize_pairFormula,
          Matrix.empty_eq (default : Fin 0 → M), and_comm]
    _ ↔ _ := by rw [hM.exists_mem_and_iff_exists_mem (v 2).prop, exists_eq_right]

end ZFSet

namespace ZFClass

open FirstOrder Language Structure

variable {C : ZFClass.{u}}

/-- In a transitive class, `y = {x}` holds exactly when `y` is the singleton of `x`. -/
theorem IsTransitive.realize_singletonFormula (hC : C.IsTransitive) (v : Fin 2 → C) :
    set.singletonFormula.Realize v ↔ (v 1 : ZFSet.{u}) = {(v 0 : ZFSet.{u})} := by
  rw [set.realize_singletonFormula]
  refine ⟨fun h ↦ ZFSet.ext fun z ↦ ?_, fun h t ↦ ?_⟩
  · rw [ZFSet.mem_singleton]
    refine ⟨fun hz ↦ by simpa [Subtype.ext_iff] using (h ⟨z, hC.mem_trans hz (v 1).prop⟩).1 hz,
      fun hz ↦ ?_⟩
    subst hz
    exact (h (v 0)).2 rfl
  · simp only [relMap_mem, Matrix.cons_val_zero, Matrix.cons_val_one, h, ZFSet.mem_singleton,
      Subtype.ext_iff]

/-- In a transitive class, `z = {x, y}` holds exactly when `z` is the unordered pair of `x` and
`y`. -/
theorem IsTransitive.realize_upairFormula (hC : C.IsTransitive) (v : Fin 3 → C) :
    set.upairFormula.Realize v ↔ (v 2 : ZFSet.{u}) = {(v 0 : ZFSet.{u}), (v 1 : ZFSet.{u})} := by
  rw [set.realize_upairFormula]
  refine ⟨fun h ↦ ZFSet.ext fun z ↦ ?_, fun h t ↦ ?_⟩
  · rw [ZFSet.mem_pair]
    refine ⟨fun hz ↦ by simpa [Subtype.ext_iff] using (h ⟨z, hC.mem_trans hz (v 2).prop⟩).1 hz,
      ?_⟩
    rintro (rfl | rfl)
    · exact (h (v 0)).2 (.inl rfl)
    · exact (h (v 1)).2 (.inr rfl)
  · simp only [relMap_mem, Matrix.cons_val_zero, Matrix.cons_val_one, h, ZFSet.mem_pair,
      Subtype.ext_iff]

/-- In a transitive class, `z = ⟨x, y⟩` holds exactly when `z` is the Kuratowski ordered pair of
`x` and `y`. -/
theorem IsTransitive.realize_pairFormula (hC : C.IsTransitive) (v : Fin 3 → C) :
    set.pairFormula.Realize v ↔
      (v 2 : ZFSet.{u}) = ZFSet.pair (v 0 : ZFSet.{u}) (v 1 : ZFSet.{u}) := by
  have hmem (z : ZFSet.{u}) :
      (∃ a ∈ C, a ∈ (v 2 : ZFSet.{u}) ∧ a = z) ↔ z ∈ (v 2 : ZFSet.{u}) :=
    ⟨fun ⟨_, _, ha, h⟩ ↦ h ▸ ha, fun hz ↦ ⟨z, hC.mem_trans hz (v 2).prop, hz, rfl⟩⟩
  rw [set.pairFormula, Formula.Realize, ZFSet.ext_iff]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_ex, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_sup, BoundedFormula.realize_rel₂,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.empty_eq (default : Fin 0 → C),
    Formula.boundedFormula_realize_relabel, relMap_mem, Matrix.cons_val_zero, Matrix.cons_val_one,
    Function.comp_def, Fin.snoc_zero, Matrix.cons_val_fin_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, hC.realize_singletonFormula, hC.realize_upairFormula,
    Subtype.forall, Subtype.exists, exists_prop, ZFSet.pair, ZFSet.mem_pair]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩ t
    refine ⟨fun ht ↦ h3 t (hC.mem_trans ht (v 2).prop) ht, ?_⟩
    rintro (rfl | rfl)
    · exact (hmem _).1 h1
    · exact (hmem _).1 h2
  · intro h
    exact ⟨⟨(hmem _).2 ((h _).2 (.inl rfl)), (hmem _).2 ((h _).2 (.inr rfl))⟩,
      fun t _ ht ↦ (h t).1 ht⟩

/-- In a transitive class, `⟨x, y⟩ ∈ r` holds exactly when the Kuratowski ordered pair of `x` and
`y` belongs to `r`. -/
theorem IsTransitive.realize_pairMemFormula (hC : C.IsTransitive) (v : Fin 3 → C) :
    set.pairMemFormula.Realize v ↔
      ZFSet.pair (v 0 : ZFSet.{u}) (v 1 : ZFSet.{u}) ∈ (v 2 : ZFSet.{u}) := by
  have hex {p : ZFSet.{u} → Prop} :
      (∃ a ∈ C, a ∈ (v 2 : ZFSet.{u}) ∧ p a) ↔ ∃ a ∈ (v 2 : ZFSet.{u}), p a :=
    ⟨fun ⟨a, _, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, hC.mem_trans ha (v 2).prop, ha, h⟩⟩
  rw [set.pairMemFormula, Formula.Realize]
  calc _ ↔ ∃ a ∈ C, a ∈ (v 2 : ZFSet.{u}) ∧ a = ZFSet.pair (v 0 : ZFSet.{u}) (v 1 : ZFSet.{u}) :=
        by simp [Formula.boundedFormula_realize_relabel, hC.realize_pairFormula,
          Matrix.empty_eq (default : Fin 0 → C), and_comm]
    _ ↔ _ := by rw [hex, exists_eq_right]

end ZFClass
