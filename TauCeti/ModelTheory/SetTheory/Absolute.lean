/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Function
public import TauCeti.ModelTheory.SetTheory.Ordinal
public import TauCeti.SetTheory.ZFC.Ordinal

/-!
# `Δ₀` formulas for the standard notions of set theory

This file defines `Δ₀` formulas of the language of set theory `FirstOrder.Language.set` for the
standard set-theoretic operations and predicates, proves that each formula is `Δ₀`, and computes
its truth value in the universe of sets and in every transitive class `C` with the inherited
membership:

* Boolean and basic set-forming operations: `x = ∅`, `z = x ∪ y`, `z = x ∩ y`, `y = ⋃₀ x`,
  `y = x ∪ {x}`, and `z = x × y`.
* Ordinals and `ω`: successor ordinals, limit ordinals, natural numbers (`x ∈ ω`), and `x = ω`.
* Ordered pairs and functions: being an ordered pair, being a set of ordered pairs, being a
  function graph (`ZFSet.IsFunction`), domain, range, restriction of a relation to a set, image of
  a set under a relation, function application `f(x) = y`, and injecting a set into the power set
  of another set.

Because every quantifier in each formula is bounded by membership, absoluteness of `Δ₀` formulas
(`ZFClass.IsTransitive.formula_realize_val_comp`) transfers every universe characterization
directly to every transitive class.

## Main declarations

* `FirstOrder.Language.set.emptyFormula`, `unionFormula`, `interFormula`, `sUnionFormula`,
  `succFormula`, `prodFormula`: `Δ₀` formulas for basic set operations.
* `FirstOrder.Language.set.isSuccOrdinalFormula`, `isLimitOrdinalFormula`, `isNatFormula`,
  `omegaFormula`: `Δ₀` formulas for ordinal classification and `ω`.
* `FirstOrder.Language.set.isPairFormula`, `isPairSetFormula`, `isFunctionFormula`, `domFormula`,
  `ranFormula`, `restrictFormula`, `imageFormula`, `applyFormula`, `isInjToPowersetFormula`: `Δ₀`
  formulas for ordered pairs, relations, and functions.
* `ZFSet.realize_*` and `ZFClass.IsTransitive.realize_*`: realization lemmas in the universe and
  in transitive classes.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapters 12 and 13
  (absoluteness of standard notions for transitive models).
* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter IV (absoluteness lemmas).
-/

public section

universe u

namespace FirstOrder.Language.set

open BoundedFormula

/-! ### `Δ₀` formulas for basic set operations -/

/-- The `Δ₀` formula `x = ∅` in the variable `x = 0`: `∀ t ∈ x, ⊥`. -/
def emptyFormula : Language.set.Formula (Fin 1) :=
  (⊥ : Language.set.BoundedFormula (Fin 1) 1).allMem (var (Sum.inl 0))

/-- The `Δ₀` formula `z = x ∪ y` in the variables `x = 0`, `y = 1`, and `z = 2`. -/
def unionFormula : Language.set.Formula (Fin 3) :=
  subsetFormula 0 2 ⊓ subsetFormula 1 2 ⊓
    (mem.boundedFormula₂ &0 (var (Sum.inl 0)) ⊔
      mem.boundedFormula₂ &0 (var (Sum.inl 1))).allMem (var (Sum.inl 2))

/-- The `Δ₀` formula `z = x ∩ y` in the variables `x = 0`, `y = 1`, and `z = 2`. -/
def interFormula : Language.set.Formula (Fin 3) :=
  subsetFormula 2 0 ⊓ subsetFormula 2 1 ⊓
    (mem.boundedFormula₂ &0 (var (Sum.inl 1)) ⟹
      mem.boundedFormula₂ &0 (var (Sum.inl 2))).allMem (var (Sum.inl 0))

/-- The `Δ₀` formula `y = ⋃₀ x` in the variables `x = 0` and `y = 1`. -/
def sUnionFormula : Language.set.Formula (Fin 2) :=
  ((mem.boundedFormula₂ &1 (var (Sum.inl 1))).allMem &0).allMem (var (Sum.inl 0)) ⊓
    ((mem.boundedFormula₂ &0 &1).exMem (var (Sum.inl 0))).allMem (var (Sum.inl 1))

/-- The `Δ₀` formula `y = x ∪ {x}` in the variables `x = 0` and `y = 1`. -/
def succFormula : Language.set.Formula (Fin 2) :=
  mem.boundedFormula₂ (var (Sum.inl 0)) (var (Sum.inl 1)) ⊓ subsetFormula 0 1 ⊓
    (&0 =' var (Sum.inl 0) ⊔ mem.boundedFormula₂ &0 (var (Sum.inl 0))).allMem (var (Sum.inl 1))

@[simp]
theorem isDeltaZero_emptyFormula : emptyFormula.IsDeltaZero := by
  simp [emptyFormula]

@[simp]
theorem isDeltaZero_unionFormula : unionFormula.IsDeltaZero := by
  simp [unionFormula]

@[simp]
theorem isDeltaZero_interFormula : interFormula.IsDeltaZero := by
  simp [interFormula]

@[simp]
theorem isDeltaZero_sUnionFormula : sUnionFormula.IsDeltaZero := by
  simp [sUnionFormula]

@[simp]
theorem isDeltaZero_succFormula : succFormula.IsDeltaZero := by
  simp [succFormula]

/-! ### `Δ₀` formulas for ordinals and `ω` -/

/-- The `Δ₀` formula saying that `x` (variable `0`) is a successor ordinal. -/
def isSuccOrdinalFormula : Language.set.Formula (Fin 1) :=
  isOrdinalFormula ⊓
    (BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inl 0] succFormula).exMem (var (Sum.inl 0))

/-- The `Δ₀` formula saying that `x` (variable `0`) is a limit ordinal: a nonempty ordinal with no
largest element. -/
def isLimitOrdinalFormula : Language.set.Formula (Fin 1) :=
  isOrdinalFormula ⊓ emptyFormula.not ⊓
    ((mem.boundedFormula₂ &0 &1).exMem (var (Sum.inl 0))).allMem (var (Sum.inl 0))

/-- The `Δ₀` formula saying that `x` (variable `0`) is a natural number (a member of `ω`): an
ordinal that is neither a limit ordinal nor contains a limit ordinal. -/
def isNatFormula : Language.set.Formula (Fin 1) :=
  isOrdinalFormula ⊓ isLimitOrdinalFormula.not ⊓
    (BoundedFormula.relabel (k := 0) ![Sum.inr 0] isLimitOrdinalFormula.not).allMem
      (var (Sum.inl 0))

/-- The `Δ₀` formula saying that `x` (variable `0`) equals `ω`: a limit ordinal all of whose
elements are natural numbers. -/
def omegaFormula : Language.set.Formula (Fin 1) :=
  isLimitOrdinalFormula ⊓
    (BoundedFormula.relabel (k := 0) ![Sum.inr 0] isNatFormula).allMem (var (Sum.inl 0))

@[simp]
theorem isDeltaZero_isSuccOrdinalFormula : isSuccOrdinalFormula.IsDeltaZero :=
  isDeltaZero_isOrdinalFormula.inf ((isDeltaZero_succFormula.relabel _).exMem _)

@[simp]
theorem isDeltaZero_isLimitOrdinalFormula : isLimitOrdinalFormula.IsDeltaZero := by
  simp [isLimitOrdinalFormula]

@[simp]
theorem isDeltaZero_isNatFormula : isNatFormula.IsDeltaZero :=
  (isDeltaZero_isOrdinalFormula.inf isDeltaZero_isLimitOrdinalFormula.not).inf
    ((isDeltaZero_isLimitOrdinalFormula.not.relabel _).allMem _)

@[simp]
theorem isDeltaZero_omegaFormula : omegaFormula.IsDeltaZero :=
  isDeltaZero_isLimitOrdinalFormula.inf ((isDeltaZero_isNatFormula.relabel _).allMem _)

/-! ### `Δ₀` formulas for ordered pairs, relations, products, and functions -/

/-- Helper `Δ₀` formula in `f = 0`, `a = 1`, `b = 2`: `∀ b', ⟨a, b'⟩ ∈ f → b' = b`. -/
private def uniqueValAtFormula : Language.set.Formula (Fin 3) :=
  (((BoundedFormula.relabel (k := 0) ![Sum.inl 1, Sum.inr 2, Sum.inr 0] pairFormula ⟹
    &2 =' var (Sum.inl 2)).allMem &1).allMem &0).allMem (var (Sum.inl 0))

/-- Helper `Δ₀` formula in `x = 0`, `a = 1`: `∃ b, ⟨a, b⟩ ∈ x`. -/
private def memDomFormula : Language.set.Formula (Fin 2) :=
  (((BoundedFormula.relabel (k := 0) ![Sum.inl 1, Sum.inr 2, Sum.inr 0] pairFormula).exMem
    &1).exMem &0).exMem (var (Sum.inl 0))

/-- Helper `Δ₀` formula in `x = 0`, `b = 1`: `∃ a, ⟨a, b⟩ ∈ x`. -/
private def memRanFormula : Language.set.Formula (Fin 2) :=
  (((BoundedFormula.relabel (k := 0) ![Sum.inr 2, Sum.inl 1, Sum.inr 0] pairFormula).exMem
    &1).exMem &0).exMem (var (Sum.inl 0))

/-- Helper `Δ₀` formula in `x = 0`, `f = 1`, `a = 2`, `b = 3`:
`∀ a' ∈ x, ⟨a', b⟩ ∈ f → a' = a`. -/
private def uniqueArgAtFormula : Language.set.Formula (Fin 4) :=
  (BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inl 3, Sum.inl 1] pairMemFormula ⟹
    &0 =' var (Sum.inl 2)).allMem (var (Sum.inl 0))

private theorem isDeltaZero_uniqueValAtFormula : uniqueValAtFormula.IsDeltaZero :=
  ((((isDeltaZero_pairFormula.relabel _).imp (isDeltaZero_equal _ _)).allMem _).allMem _).allMem _

private theorem isDeltaZero_memDomFormula : memDomFormula.IsDeltaZero :=
  (((isDeltaZero_pairFormula.relabel _).exMem _).exMem _).exMem _

private theorem isDeltaZero_memRanFormula : memRanFormula.IsDeltaZero :=
  (((isDeltaZero_pairFormula.relabel _).exMem _).exMem _).exMem _

private theorem isDeltaZero_uniqueArgAtFormula : uniqueArgAtFormula.IsDeltaZero :=
  ((isDeltaZero_pairMemFormula.relabel _).imp (isDeltaZero_equal _ _)).allMem _

/-- The `Δ₀` formula saying that `p` (variable `0`) is a Kuratowski ordered pair. -/
def isPairFormula : Language.set.Formula (Fin 1) :=
  ((((BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 3, Sum.inl 0] pairFormula).exMem
    &2).exMem (var (Sum.inl 0))).exMem &0).exMem (var (Sum.inl 0))

/-- The `Δ₀` formula saying that `x` (variable `0`) is a set of Kuratowski ordered pairs. -/
def isPairSetFormula : Language.set.Formula (Fin 1) :=
  (BoundedFormula.relabel (k := 0) ![Sum.inr 0] isPairFormula).allMem (var (Sum.inl 0))

/-- The `Δ₀` formula saying that `f` (variable `0`) is the graph of a function
(`ZFSet.IsFunction`). -/
def isFunctionFormula : Language.set.Formula (Fin 1) :=
  isPairSetFormula ⊓
    (((((BoundedFormula.relabel (k := 0) ![Sum.inr 2, Sum.inr 4, Sum.inr 0] pairFormula ⟹
      BoundedFormula.relabel (k := 0) ![Sum.inl 0, Sum.inr 2, Sum.inr 4] uniqueValAtFormula
      ).allMem &3).allMem &0).allMem &1).allMem &0).allMem (var (Sum.inl 0))

/-- The `Δ₀` formula saying that `y` (variable `1`) is the domain of `x` (variable `0`). -/
def domFormula : Language.set.Formula (Fin 2) :=
  (BoundedFormula.relabel (k := 0) ![Sum.inl 0, Sum.inr 0] memDomFormula).allMem (var (Sum.inl 1)) ⊓
    (((((BoundedFormula.relabel (k := 0) ![Sum.inr 2, Sum.inr 4, Sum.inr 0] pairFormula ⟹
      mem.boundedFormula₂ &2 (var (Sum.inl 1))).allMem &3).allMem &0).allMem &1).allMem &0).allMem
      (var (Sum.inl 0))

/-- The `Δ₀` formula saying that `y` (variable `1`) is the range of `x` (variable `0`). -/
def ranFormula : Language.set.Formula (Fin 2) :=
  (BoundedFormula.relabel (k := 0) ![Sum.inl 0, Sum.inr 0] memRanFormula).allMem (var (Sum.inl 1)) ⊓
    (((((BoundedFormula.relabel (k := 0) ![Sum.inr 2, Sum.inr 4, Sum.inr 0] pairFormula ⟹
      mem.boundedFormula₂ &4 (var (Sum.inl 1))).allMem &3).allMem &0).allMem &1).allMem &0).allMem
      (var (Sum.inl 0))

/-- The `Δ₀` formula saying that `z` (variable `2`) is the product `x × y` (`ZFSet.prod`) of `x`
(variable `0`) and `y` (variable `1`). -/
def prodFormula : Language.set.Formula (Fin 3) :=
  (((BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 2, Sum.inr 0] pairFormula).exMem
      (var (Sum.inl 1))).exMem (var (Sum.inl 0))).allMem (var (Sum.inl 2)) ⊓
    ((BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inr 1, Sum.inl 2] pairMemFormula).allMem
      (var (Sum.inl 1))).allMem (var (Sum.inl 0))

/-- The `Δ₀` formula saying that `g` (variable `2`) is the restriction of `f` (variable `0`) to
`x` (variable `1`): the pairs in `f` whose first entry belongs to `x`. -/
def restrictFormula : Language.set.Formula (Fin 3) :=
  subsetFormula 2 0 ⊓
    ((((BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 3, Sum.inr 0] pairFormula).exMem
      &2).exMem &0).exMem (var (Sum.inl 1))).allMem (var (Sum.inl 2)) ⊓
    ((((BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 3, Sum.inr 0] pairFormula ⟹
      mem.boundedFormula₂ &0 (var (Sum.inl 2))).allMem &2).allMem &0).allMem
      (var (Sum.inl 1))).allMem (var (Sum.inl 0))

/-- The `Δ₀` formula saying that `y` (variable `2`) is the image of `x` (variable `1`) under `f`
(variable `0`): the elements `b` such that `⟨a, b⟩ ∈ f` for some `a ∈ x`. -/
def imageFormula : Language.set.Formula (Fin 3) :=
  ((BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 0, Sum.inl 0] pairMemFormula).exMem
    (var (Sum.inl 1))).allMem (var (Sum.inl 2)) ⊓
    ((((BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 3, Sum.inr 0] pairFormula ⟹
      mem.boundedFormula₂ &3 (var (Sum.inl 2))).allMem &2).allMem &0).allMem
      (var (Sum.inl 1))).allMem (var (Sum.inl 0))

/-- The `Δ₀` formula saying that `f` (variable `0`) is a function graph with `⟨x, y⟩ ∈ f`
(`x = 1`, `y = 2`). -/
def applyFormula : Language.set.Formula (Fin 3) :=
  isFunctionFormula.relabel ![0] ⊓ pairMemFormula.relabel ![1, 2, 0]

/-- The `Δ₀` formula saying that `f` (variable `2`) is the graph of an injection from `x`
(variable `0`) into the power set of `b` (variable `1`). -/
def isInjToPowersetFormula : Language.set.Formula (Fin 3) :=
  isFunctionFormula.relabel ![2] ⊓
    ((((BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 3, Sum.inr 0] pairFormula ⊓
      BoundedFormula.relabel (k := 0) ![Sum.inr 3, Sum.inl 1] (subsetFormula 0 1)).exMem
      &2).exMem &0).exMem (var (Sum.inl 0))).allMem (var (Sum.inl 2)) ⊓
    (BoundedFormula.relabel (k := 0) ![Sum.inl 2, Sum.inr 0] memDomFormula).allMem
      (var (Sum.inl 0)) ⊓
    ((((BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 3, Sum.inr 0] pairFormula ⟹
      BoundedFormula.relabel (k := 0) ![Sum.inl 0, Sum.inl 2, Sum.inr 1, Sum.inr 3]
        uniqueArgAtFormula).allMem &2).allMem &0).allMem (var (Sum.inl 0))).allMem
      (var (Sum.inl 2))

@[simp]
theorem isDeltaZero_isPairFormula : isPairFormula.IsDeltaZero := by
  simp [isPairFormula, IsDeltaZero.relabel]

@[simp]
theorem isDeltaZero_isPairSetFormula : isPairSetFormula.IsDeltaZero := by
  simp [isPairSetFormula, IsDeltaZero.relabel]

@[simp]
theorem isDeltaZero_isFunctionFormula : isFunctionFormula.IsDeltaZero := by
  simp [isFunctionFormula, IsDeltaZero.relabel, isDeltaZero_uniqueValAtFormula]

@[simp]
theorem isDeltaZero_domFormula : domFormula.IsDeltaZero := by
  simp [domFormula, IsDeltaZero.relabel, isDeltaZero_memDomFormula]

@[simp]
theorem isDeltaZero_ranFormula : ranFormula.IsDeltaZero := by
  simp [ranFormula, IsDeltaZero.relabel, isDeltaZero_memRanFormula]

@[simp]
theorem isDeltaZero_prodFormula : prodFormula.IsDeltaZero := by
  simp [prodFormula, IsDeltaZero.relabel]

@[simp]
theorem isDeltaZero_restrictFormula : restrictFormula.IsDeltaZero := by
  simp [restrictFormula, IsDeltaZero.relabel]

@[simp]
theorem isDeltaZero_imageFormula : imageFormula.IsDeltaZero := by
  simp [imageFormula, IsDeltaZero.relabel]

@[simp]
theorem isDeltaZero_applyFormula : applyFormula.IsDeltaZero := by
  simp [applyFormula, Formula.relabel, IsDeltaZero.relabel]

@[simp]
theorem isDeltaZero_isInjToPowersetFormula : isInjToPowersetFormula.IsDeltaZero := by
  simp [isInjToPowersetFormula, Formula.relabel, IsDeltaZero.relabel, isDeltaZero_memDomFormula,
    isDeltaZero_uniqueArgAtFormula]

end FirstOrder.Language.set

/-! ### Satisfaction in the universe of sets -/

namespace ZFSet

open FirstOrder Language BoundedFormula
open scoped Ordinal

/-! #### Basic set operations -/

/-- In the universe of sets, `emptyFormula` holds of `x` exactly when `x = ∅`. -/
@[simp]
theorem realize_emptyFormula (v : Fin 1 → ZFSet.{u}) :
    set.emptyFormula.Realize v ↔ v 0 = ∅ := by
  rw [set.emptyFormula, Formula.Realize, ZFSet.eq_empty]
  simp [relMap_mem]

/-- In the universe of sets, `unionFormula` holds of `(x, y, z)` exactly when `z = x ∪ y`. -/
@[simp]
theorem realize_unionFormula (v : Fin 3 → ZFSet.{u}) :
    set.unionFormula.Realize v ↔ v 2 = v 0 ∪ v 1 := by
  rw [set.unionFormula, Formula.realize_inf, Formula.realize_inf,
    realize_subsetFormula, realize_subsetFormula, ZFSet.ext_iff]
  simp only [Formula.Realize, realize_allMem, realize_sup, realize_rel₂, Term.realize_var,
    Sum.elim_inl, relMap_mem, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.snoc_zero,
    subset_def, mem_union]
  refine ⟨fun ⟨⟨h0, h1⟩, hall⟩ t ↦ ⟨fun ht ↦ hall t ht, fun h ↦ h.elim (h0 ·) (h1 ·)⟩,
    fun h ↦ ⟨⟨fun t ht ↦ (h t).2 (.inl ht), fun t ht ↦ (h t).2 (.inr ht)⟩,
      fun t ht ↦ (h t).1 ht⟩⟩

/-- In the universe of sets, `interFormula` holds of `(x, y, z)` exactly when `z = x ∩ y`. -/
@[simp]
theorem realize_interFormula (v : Fin 3 → ZFSet.{u}) :
    set.interFormula.Realize v ↔ v 2 = v 0 ∩ v 1 := by
  rw [set.interFormula, Formula.realize_inf, Formula.realize_inf,
    realize_subsetFormula, realize_subsetFormula, ZFSet.ext_iff]
  simp only [Formula.Realize, realize_allMem, realize_imp, realize_rel₂, Term.realize_var,
    Sum.elim_inl, relMap_mem, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.snoc_zero,
    subset_def, mem_inter]
  refine ⟨fun ⟨⟨h0, h1⟩, hall⟩ t ↦ ⟨fun ht ↦ ⟨h0 ht, h1 ht⟩, fun ⟨ht0, ht1⟩ ↦ hall t ht0 ht1⟩,
    fun h ↦ ⟨⟨fun t ht ↦ ((h t).1 ht).1, fun t ht ↦ ((h t).1 ht).2⟩,
      fun t ht0 ht1 ↦ (h t).2 ⟨ht0, ht1⟩⟩⟩

/-- In the universe of sets, `sUnionFormula` holds of `(x, y)` exactly when `y = ⋃₀ x`. -/
@[simp]
theorem realize_sUnionFormula (v : Fin 2 → ZFSet.{u}) :
    set.sUnionFormula.Realize v ↔ v 1 = ⋃₀ v 0 := by
  rw [set.sUnionFormula, Formula.realize_inf, ZFSet.ext_iff]
  suffices h : (∀ z ∈ v 0, ∀ t ∈ z, t ∈ v 1) ∧ (∀ t ∈ v 1, ∃ z ∈ v 0, t ∈ z) ↔
      ∀ t, t ∈ v 1 ↔ ∃ z ∈ v 0, t ∈ z by
    simpa [Formula.Realize, relMap_mem, mem_sUnion, Fin.snoc] using h
  exact ⟨fun ⟨hsub, hall⟩ t ↦ ⟨hall t, fun ⟨z, hz, htz⟩ ↦ hsub z hz t htz⟩,
    fun h ↦ ⟨fun z hz t htz ↦ (h t).2 ⟨z, hz, htz⟩, fun t ht ↦ (h t).1 ht⟩⟩

/-- In the universe of sets, `succFormula` holds of `(x, y)` exactly when `y = insert x x`. -/
@[simp]
theorem realize_succFormula (v : Fin 2 → ZFSet.{u}) :
    set.succFormula.Realize v ↔ v 1 = insert (v 0) (v 0) := by
  rw [set.succFormula, Formula.realize_inf, Formula.realize_inf,
    realize_subsetFormula, ZFSet.ext_iff]
  suffices h : (v 0 ∈ v 1 ∧ v 0 ⊆ v 1) ∧ (∀ t ∈ v 1, t = v 0 ∨ t ∈ v 0) ↔
      ∀ t, t ∈ v 1 ↔ t = v 0 ∨ t ∈ v 0 by
    simpa [Formula.Realize, relMap_mem, subset_def, mem_insert_iff, Fin.snoc] using h
  refine ⟨fun ⟨⟨h0, hsub⟩, hall⟩ t ↦ ⟨hall t, fun h ↦ h.elim (· ▸ h0) (hsub ·)⟩,
    fun h ↦ ⟨⟨(h (v 0)).2 (.inl rfl), fun t ht ↦ (h t).2 (.inr ht)⟩, fun t ht ↦ (h t).1 ht⟩⟩

/-! #### Ordinals and `ω` -/

/-- In the universe of sets, `isSuccOrdinalFormula` holds of `x` exactly when `x` is the von
Neumann ordinal of a successor ordinal. -/
@[simp]
theorem realize_isSuccOrdinalFormula (v : Fin 1 → ZFSet.{u}) :
    set.isSuccOrdinalFormula.Realize v ↔ ∃ o : Ordinal.{u}, v 0 = (o + 1).toZFSet := by
  rw [set.isSuccOrdinalFormula, Formula.realize_inf, realize_isOrdinalFormula]
  have hr : Formula.Realize
      ((BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inl 0] set.succFormula).exMem
        (var (Sum.inl 0))) v ↔ ∃ y ∈ v 0, v 0 = insert y y := by
    rw [Formula.Realize]
    simp [relMap_mem, Fin.snoc]
  rw [hr]
  constructor
  · rintro ⟨hord, y, hy, hsucc⟩
    have hyord : y.IsOrdinal := hord.mem hy
    exact ⟨rank y, by rw [Ordinal.toZFSet_add_one, hyord.toZFSet_rank_eq, hsucc]⟩
  · rintro ⟨o, ho⟩
    refine ⟨ho ▸ isOrdinal_toZFSet _, o.toZFSet, ?_, by rw [ho, Ordinal.toZFSet_add_one]⟩
    rw [ho]
    exact Ordinal.toZFSet_mem_toZFSet_iff.2 (Order.lt_succ o)

/-- In the universe of sets, `isLimitOrdinalFormula` holds of `x` exactly when `x` is the von
Neumann ordinal of a limit ordinal. -/
@[simp]
theorem realize_isLimitOrdinalFormula (v : Fin 1 → ZFSet.{u}) :
    set.isLimitOrdinalFormula.Realize v ↔
      ∃ o : Ordinal.{u}, Order.IsSuccLimit o ∧ v 0 = o.toZFSet := by
  rw [set.isLimitOrdinalFormula, Formula.realize_inf, Formula.realize_inf,
    realize_isOrdinalFormula, Formula.realize_not, realize_emptyFormula]
  have hr : Formula.Realize
      (((mem.boundedFormula₂ &0 &1).exMem (var (Sum.inl 0))).allMem (var (Sum.inl 0))) v ↔
      ∀ y ∈ v 0, ∃ z ∈ v 0, y ∈ z := by
    rw [Formula.Realize]
    simp [relMap_mem, Fin.snoc]
  rw [hr]
  constructor
  · rintro ⟨⟨hord, hne⟩, hall⟩
    refine ⟨rank (v 0), ?_, hord.toZFSet_rank_eq.symm⟩
    rw [Order.isSuccLimit_iff, Order.isSuccPrelimit_iff_forall_lt_nonempty_Ioo]
    refine ⟨?_, fun a ha ↦ ?_⟩
    · intro hmin
      have hr : rank (v 0) = 0 := le_bot_iff.1 (hmin (bot_le : ⊥ ≤ rank (v 0)))
      exact hne (by rw [← hord.toZFSet_rank_eq, hr, Ordinal.toZFSet_zero])
    · have ha' : a.toZFSet ∈ v 0 := by
        rw [← hord.toZFSet_rank_eq]
        exact Ordinal.toZFSet_mem_toZFSet_iff.2 ha
      obtain ⟨z, hz, haz⟩ := hall a.toZFSet ha'
      exact ⟨rank z, ⟨by simpa [Ordinal.rank_toZFSet] using rank_lt_of_mem haz, rank_lt_of_mem hz⟩⟩
  · rintro ⟨o, ho, hvo⟩
    rw [hvo]
    refine ⟨⟨isOrdinal_toZFSet o, ?_⟩, fun y hy ↦ ?_⟩
    · intro h
      have := congrArg rank h
      rw [Ordinal.rank_toZFSet, rank_empty] at this
      exact ho.ne_bot this
    · obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hy
      exact ⟨(Order.succ a).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.2 (ho.succ_lt ha),
        Ordinal.toZFSet_mem_toZFSet_iff.2 (Order.lt_succ a)⟩

private theorem not_exists_isSuccLimit_toZFSet_natCast (m : ℕ) :
    ¬∃ o : Ordinal.{u}, Order.IsSuccLimit o ∧ (m : Ordinal).toZFSet = o.toZFSet := by
  rintro ⟨o, ho, heq⟩
  have hmo : (m : Ordinal.{u}) = o := Ordinal.toZFSet_injective heq
  rw [← hmo] at ho
  cases m with
  | zero => exact Order.not_isSuccLimit_bot ho
  | succ k =>
    rw [Nat.cast_succ, ← Order.succ_eq_add_one] at ho
    exact Order.not_isSuccLimit_succ _ ho

/-- In the universe of sets, `isNatFormula` holds of `x` exactly when `x ∈ ZFSet.omega`. -/
@[simp]
theorem realize_isNatFormula (v : Fin 1 → ZFSet.{u}) :
    set.isNatFormula.Realize v ↔ v 0 ∈ omega := by
  rw [set.isNatFormula, Formula.realize_inf, Formula.realize_inf,
    realize_isOrdinalFormula, Formula.realize_not, realize_isLimitOrdinalFormula]
  have hr : Formula.Realize
      ((BoundedFormula.relabel (k := 0) ![Sum.inr 0] set.isLimitOrdinalFormula.not).allMem
        (var (Sum.inl 0))) v ↔
      ∀ y ∈ v 0, ¬∃ o : Ordinal.{u}, Order.IsSuccLimit o ∧ y = o.toZFSet := by
    rw [Formula.Realize]
    simp [relMap_mem, Fin.snoc]
  rw [hr]
  constructor
  · rintro ⟨⟨hord, hnotlim⟩, hall⟩
    have hlt : rank (v 0) < (ω : Ordinal.{u}) := by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.1 hge) with heq | hgt
      · exact hnotlim ⟨ω, Ordinal.isSuccLimit_omega0, by rw [← hord.toZFSet_rank_eq, heq]⟩
      · have hmem : (ω : Ordinal.{u}).toZFSet ∈ v 0 := by
          rw [← hord.toZFSet_rank_eq]
          exact Ordinal.toZFSet_mem_toZFSet_iff.2 hgt
        exact hall _ hmem ⟨ω, Ordinal.isSuccLimit_omega0, rfl⟩
    rw [← Ordinal.toZFSet_omega0, ← hord.toZFSet_rank_eq]
    exact Ordinal.toZFSet_mem_toZFSet_iff.2 hlt
  · intro h
    obtain ⟨n, hn⟩ := mem_omega_iff.1 h
    rw [← hn]
    refine ⟨⟨isOrdinal_toZFSet _, not_exists_isSuccLimit_toZFSet_natCast n⟩, fun y hy ↦ ?_⟩
    obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hy
    obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 (ha.trans (Ordinal.natCast_lt_omega0 n))
    exact not_exists_isSuccLimit_toZFSet_natCast m

/-- In the universe of sets, `omegaFormula` holds of `x` exactly when `x = ZFSet.omega`. -/
@[simp]
theorem realize_omegaFormula (v : Fin 1 → ZFSet.{u}) :
    set.omegaFormula.Realize v ↔ v 0 = omega := by
  rw [set.omegaFormula, Formula.realize_inf, realize_isLimitOrdinalFormula]
  have hr : Formula.Realize
      ((BoundedFormula.relabel (k := 0) ![Sum.inr 0] set.isNatFormula).allMem
        (var (Sum.inl 0))) v ↔ ∀ y ∈ v 0, y ∈ omega := by
    rw [Formula.Realize]
    simp [relMap_mem, Fin.snoc]
  rw [hr]
  constructor
  · rintro ⟨⟨o, ho, hvo⟩, hall⟩
    rw [hvo] at hall ⊢
    have hle : o ≤ ω := by
      rw [← Ordinal.toZFSet_subset_toZFSet_iff, Ordinal.toZFSet_omega0]
      exact hall
    have hge : ω ≤ o := by
      by_contra hlt
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 (not_le.1 hlt)
      exact not_exists_isSuccLimit_toZFSet_natCast n ⟨o, ho, by rw [hn]⟩
    rw [le_antisymm hle hge, Ordinal.toZFSet_omega0]
  · intro h
    rw [h, ← Ordinal.toZFSet_omega0]
    exact ⟨⟨ω, Ordinal.isSuccLimit_omega0, rfl⟩, fun y hy ↦ hy⟩

/-! #### Ordered pairs, relations, products, and functions -/

private theorem realize_uniqueValAtFormula (v : Fin 3 → ZFSet.{u}) :
    set.uniqueValAtFormula.Realize v ↔ ∀ b', pair (v 1) b' ∈ v 0 → b' = v 2 := by
  have hr : set.uniqueValAtFormula.Realize v ↔
      ∀ q ∈ v 0, ∀ t ∈ q, ∀ b' ∈ t, q = pair (v 1) b' → b' = v 2 := by
    rw [set.uniqueValAtFormula, Formula.Realize]
    simp [relMap_mem, Fin.snoc]
  rw [hr]
  refine ⟨fun h b' hb' ↦ h _ hb' _ (pair_mem_pair _ _) b' (mem_pair.2 (.inr rfl)) rfl,
    fun h _ hq _ _ b' _ heq ↦ h b' (heq ▸ hq)⟩

private theorem realize_memDomFormula (v : Fin 2 → ZFSet.{u}) :
    set.memDomFormula.Realize v ↔ ∃ b, pair (v 1) b ∈ v 0 := by
  have hr : set.memDomFormula.Realize v ↔
      ∃ p ∈ v 0, ∃ t ∈ p, ∃ b ∈ t, p = pair (v 1) b := by
    rw [set.memDomFormula, Formula.Realize]
    simp [relMap_mem, Fin.snoc]
  rw [hr]
  exact ⟨fun ⟨_, hp, _, _, b, _, heq⟩ ↦ ⟨b, heq ▸ hp⟩,
    fun ⟨b, hb⟩ ↦ ⟨_, hb, _, pair_mem_pair _ _, b, mem_pair.2 (.inr rfl), rfl⟩⟩

private theorem realize_memRanFormula (v : Fin 2 → ZFSet.{u}) :
    set.memRanFormula.Realize v ↔ ∃ a, pair a (v 1) ∈ v 0 := by
  have hr : set.memRanFormula.Realize v ↔
      ∃ p ∈ v 0, ∃ s ∈ p, ∃ a ∈ s, p = pair a (v 1) := by
    rw [set.memRanFormula, Formula.Realize]
    simp [relMap_mem, Fin.snoc]
  rw [hr]
  exact ⟨fun ⟨_, hp, _, _, a, _, heq⟩ ↦ ⟨a, heq ▸ hp⟩,
    fun ⟨a, ha⟩ ↦ ⟨_, ha, _, singleton_mem_pair _ _, a, mem_singleton.2 rfl, rfl⟩⟩

private theorem realize_uniqueArgAtFormula (v : Fin 4 → ZFSet.{u}) :
    set.uniqueArgAtFormula.Realize v ↔ ∀ a' ∈ v 0, pair a' (v 3) ∈ v 1 → a' = v 2 := by
  rw [set.uniqueArgAtFormula, Formula.Realize]
  simp [relMap_mem, Fin.snoc]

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

/-- In the universe of sets, `isFunctionFormula` holds of `f` exactly when `f` is a function
graph (`ZFSet.IsFunction`). -/
@[simp]
theorem realize_isFunctionFormula (v : Fin 1 → ZFSet.{u}) :
    set.isFunctionFormula.Realize v ↔ IsFunction (v 0) := by
  rw [set.isFunctionFormula, Formula.realize_inf, realize_isPairSetFormula, isFunction_iff]
  have hr : Formula.Realize
      ((((((BoundedFormula.relabel (k := 0) ![Sum.inr 2, Sum.inr 4, Sum.inr 0] set.pairFormula ⟹
        BoundedFormula.relabel (k := 0) ![Sum.inl 0, Sum.inr 2, Sum.inr 4]
          set.uniqueValAtFormula).allMem &3).allMem &0).allMem &1).allMem &0).allMem
        (var (Sum.inl 0))) v ↔
      ∀ p ∈ v 0, ∀ s ∈ p, ∀ a ∈ s, ∀ t ∈ p, ∀ b ∈ t, p = pair a b →
        ∀ b', pair a b' ∈ v 0 → b' = b := by
    rw [Formula.Realize]
    simp [realize_uniqueValAtFormula, relMap_mem, Fin.snoc]
  rw [hr]
  refine and_congr_right fun _ ↦ ⟨fun h a b b' hab hab' ↦
    (h _ hab _ (singleton_mem_pair a b) a (mem_singleton.2 rfl)
      _ (pair_mem_pair a b) b (mem_pair.2 (.inr rfl)) rfl b' hab').symm,
    fun h _ hp _ _ a _ _ _ b _ heq b' hb' ↦ (h a b b' (heq ▸ hp) hb').symm⟩

/-- In the universe of sets, `domFormula` holds of `(x, y)` exactly when `y` is the domain of
`x`. -/
@[simp]
theorem realize_domFormula (v : Fin 2 → ZFSet.{u}) :
    set.domFormula.Realize v ↔ ∀ a, a ∈ v 1 ↔ ∃ b, pair a b ∈ v 0 := by
  rw [set.domFormula, Formula.realize_inf]
  have h1 : Formula.Realize
      ((BoundedFormula.relabel (k := 0) ![Sum.inl 0, Sum.inr 0] set.memDomFormula).allMem
        (var (Sum.inl 1))) v ↔ ∀ a ∈ v 1, ∃ b, pair a b ∈ v 0 := by
    rw [Formula.Realize]
    simp [realize_memDomFormula, relMap_mem, Fin.snoc]
  have h2 : Formula.Realize
      ((((((BoundedFormula.relabel (k := 0) ![Sum.inr 2, Sum.inr 4, Sum.inr 0] set.pairFormula ⟹
        mem.boundedFormula₂ &2 (var (Sum.inl 1))).allMem &3).allMem &0).allMem &1).allMem &0).allMem
        (var (Sum.inl 0))) v ↔
      ∀ p ∈ v 0, ∀ s ∈ p, ∀ a ∈ s, ∀ t ∈ p, ∀ b ∈ t, p = pair a b → a ∈ v 1 := by
    rw [Formula.Realize]
    simp [relMap_mem, Fin.snoc]
  rw [h1, h2]
  exact ⟨fun ⟨hsub, hsup⟩ a ↦ ⟨hsub a, fun ⟨b, hb⟩ ↦
      hsup _ hb _ (singleton_mem_pair a b) a (mem_singleton.2 rfl)
        _ (pair_mem_pair a b) b (mem_pair.2 (.inr rfl)) rfl⟩,
    fun h ↦ ⟨fun a ha ↦ (h a).1 ha, fun _ hp _ _ a _ _ _ b _ heq ↦ (h a).2 ⟨b, heq ▸ hp⟩⟩⟩

/-- In the universe of sets, `ranFormula` holds of `(x, y)` exactly when `y` is the range of
`x`. -/
@[simp]
theorem realize_ranFormula (v : Fin 2 → ZFSet.{u}) :
    set.ranFormula.Realize v ↔ ∀ b, b ∈ v 1 ↔ ∃ a, pair a b ∈ v 0 := by
  rw [set.ranFormula, Formula.realize_inf]
  have h1 : Formula.Realize
      ((BoundedFormula.relabel (k := 0) ![Sum.inl 0, Sum.inr 0] set.memRanFormula).allMem
        (var (Sum.inl 1))) v ↔ ∀ b ∈ v 1, ∃ a, pair a b ∈ v 0 := by
    rw [Formula.Realize]
    simp [realize_memRanFormula, relMap_mem, Fin.snoc]
  have h2 : Formula.Realize
      ((((((BoundedFormula.relabel (k := 0) ![Sum.inr 2, Sum.inr 4, Sum.inr 0] set.pairFormula ⟹
        mem.boundedFormula₂ &4 (var (Sum.inl 1))).allMem &3).allMem &0).allMem &1).allMem &0).allMem
        (var (Sum.inl 0))) v ↔
      ∀ p ∈ v 0, ∀ s ∈ p, ∀ a ∈ s, ∀ t ∈ p, ∀ b ∈ t, p = pair a b → b ∈ v 1 := by
    rw [Formula.Realize]
    simp [relMap_mem, Fin.snoc]
  rw [h1, h2]
  exact ⟨fun ⟨hsub, hsup⟩ b ↦ ⟨hsub b, fun ⟨a, ha⟩ ↦
      hsup _ ha _ (singleton_mem_pair a b) a (mem_singleton.2 rfl)
        _ (pair_mem_pair a b) b (mem_pair.2 (.inr rfl)) rfl⟩,
    fun h ↦ ⟨fun b hb ↦ (h b).1 hb, fun _ hp _ _ a _ _ _ b _ heq ↦ (h b).2 ⟨a, heq ▸ hp⟩⟩⟩

/-- In the universe of sets, `prodFormula` holds of `(x, y, z)` exactly when `z = x × y`. -/
@[simp]
theorem realize_prodFormula (v : Fin 3 → ZFSet.{u}) :
    set.prodFormula.Realize v ↔ v 2 = prod (v 0) (v 1) := by
  rw [set.prodFormula, Formula.realize_inf, ZFSet.ext_iff]
  have h1 : Formula.Realize
      ((((BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 2, Sum.inr 0] set.pairFormula).exMem
        (var (Sum.inl 1))).exMem (var (Sum.inl 0))).allMem (var (Sum.inl 2))) v ↔
      ∀ p ∈ v 2, ∃ a ∈ v 0, ∃ b ∈ v 1, p = pair a b := by
    rw [Formula.Realize]
    simp [relMap_mem, Fin.snoc]
  have h2 : Formula.Realize
      (((BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inr 1, Sum.inl 2]
        set.pairMemFormula).allMem (var (Sum.inl 1))).allMem (var (Sum.inl 0))) v ↔
      ∀ a ∈ v 0, ∀ b ∈ v 1, pair a b ∈ v 2 := by
    rw [Formula.Realize]
    simp [relMap_mem, Fin.snoc]
  rw [h1, h2]
  simp only [mem_prod]
  exact ⟨fun ⟨hsub, hsup⟩ p ↦ ⟨hsub p, fun ⟨a, ha, b, hb, hp⟩ ↦ hp ▸ hsup a ha b hb⟩,
    fun h ↦ ⟨fun p hp ↦ (h p).1 hp, fun a ha b hb ↦ (h _).2 ⟨a, ha, b, hb, rfl⟩⟩⟩

/-- In the universe of sets, `restrictFormula` holds of `(f, x, g)` exactly when `g` consists of
the pairs in `f` whose first entry belongs to `x`. -/
@[simp]
theorem realize_restrictFormula (v : Fin 3 → ZFSet.{u}) :
    set.restrictFormula.Realize v ↔ ∀ p, p ∈ v 2 ↔ p ∈ v 0 ∧ ∃ a ∈ v 1, ∃ b, p = pair a b := by
  rw [set.restrictFormula, Formula.realize_inf, Formula.realize_inf, realize_subsetFormula]
  have h1 : Formula.Realize
      (((((BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 3, Sum.inr 0]
        set.pairFormula).exMem &2).exMem &0).exMem (var (Sum.inl 1))).allMem (var (Sum.inl 2))) v ↔
      ∀ p ∈ v 2, ∃ a ∈ v 1, ∃ t ∈ p, ∃ b ∈ t, p = pair a b := by
    rw [Formula.Realize]
    simp [relMap_mem, Fin.snoc]
  have h2 : Formula.Realize
      (((((BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 3, Sum.inr 0] set.pairFormula ⟹
        mem.boundedFormula₂ &0 (var (Sum.inl 2))).allMem &2).allMem &0).allMem
        (var (Sum.inl 1))).allMem (var (Sum.inl 0))) v ↔
      ∀ p ∈ v 0, ∀ a ∈ v 1, ∀ t ∈ p, ∀ b ∈ t, p = pair a b → p ∈ v 2 := by
    rw [Formula.Realize]
    simp [relMap_mem, Fin.snoc]
  rw [h1, h2]
  exact ⟨fun ⟨⟨hsub, hmem⟩, hsup⟩ p ↦ ⟨fun hp ↦ ⟨hsub hp, let ⟨a, ha, _, _, b, _, h⟩ := hmem p hp
      ⟨a, ha, b, h⟩⟩, fun ⟨hp, a, ha, b, h⟩ ↦ hsup p hp a ha _ (h ▸ pair_mem_pair a b)
        b (mem_pair.2 (.inr rfl)) h⟩,
    fun h ↦ ⟨⟨fun p hp ↦ ((h p).1 hp).1, fun p hp ↦
        let ⟨a, ha, b, heq⟩ := ((h p).1 hp).2
        ⟨a, ha, _, heq ▸ pair_mem_pair a b, b, mem_pair.2 (.inr rfl), heq⟩⟩,
      fun p hp a ha _ _ b _ heq ↦ (h p).2 ⟨hp, a, ha, b, heq⟩⟩⟩

/-- In the universe of sets, `imageFormula` holds of `(f, x, y)` exactly when `y` is the image of
`x` under `f`. -/
@[simp]
theorem realize_imageFormula (v : Fin 3 → ZFSet.{u}) :
    set.imageFormula.Realize v ↔ ∀ b, b ∈ v 2 ↔ ∃ a ∈ v 1, pair a b ∈ v 0 := by
  rw [set.imageFormula, Formula.realize_inf]
  have h1 : Formula.Realize
      (((BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 0, Sum.inl 0]
        set.pairMemFormula).exMem (var (Sum.inl 1))).allMem (var (Sum.inl 2))) v ↔
      ∀ b ∈ v 2, ∃ a ∈ v 1, pair a b ∈ v 0 := by
    rw [Formula.Realize]
    simp [relMap_mem, Fin.snoc]
  have h2 : Formula.Realize
      (((((BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 3, Sum.inr 0] set.pairFormula ⟹
        mem.boundedFormula₂ &3 (var (Sum.inl 2))).allMem &2).allMem &0).allMem
        (var (Sum.inl 1))).allMem (var (Sum.inl 0))) v ↔
      ∀ p ∈ v 0, ∀ a ∈ v 1, ∀ t ∈ p, ∀ b ∈ t, p = pair a b → b ∈ v 2 := by
    rw [Formula.Realize]
    simp [relMap_mem, Fin.snoc]
  rw [h1, h2]
  exact ⟨fun ⟨hsub, hsup⟩ b ↦ ⟨hsub b, fun ⟨a, ha, hab⟩ ↦
      hsup _ hab a ha _ (pair_mem_pair a b) b (mem_pair.2 (.inr rfl)) rfl⟩,
    fun h ↦ ⟨fun b hb ↦ (h b).1 hb, fun _ hp a ha _ _ b _ heq ↦ (h b).2 ⟨a, ha, heq ▸ hp⟩⟩⟩

/-- In the universe of sets, `applyFormula` holds of `(f, x, y)` exactly when `f` is a function
graph and `⟨x, y⟩ ∈ f`. -/
@[simp]
theorem realize_applyFormula (v : Fin 3 → ZFSet.{u}) :
    set.applyFormula.Realize v ↔ IsFunction (v 0) ∧ pair (v 1) (v 2) ∈ v 0 := by
  rw [set.applyFormula, Formula.realize_inf]
  simp [Formula.realize_relabel]

/-- In the universe of sets, `isInjToPowersetFormula` holds of `(x, b, f)` exactly when `f` is an
injection from `x` into `ZFSet.powerset b`. -/
@[simp]
theorem realize_isInjToPowersetFormula (v : Fin 3 → ZFSet.{u}) :
    set.isInjToPowersetFormula.Realize v ↔ IsInjFunc (v 0) (powerset (v 1)) (v 2) := by
  have h0 : (set.isFunctionFormula.relabel ![2]).Realize v ↔ IsFunction (v 2) := by
    simp [Formula.realize_relabel]
  have h1 : Formula.Realize
      (((((BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 3, Sum.inr 0] set.pairFormula ⊓
        BoundedFormula.relabel (k := 0) ![Sum.inr 3, Sum.inl 1] (set.subsetFormula 0 1)).exMem
        &2).exMem &0).exMem (var (Sum.inl 0))).allMem (var (Sum.inl 2))) v ↔
      ∀ p ∈ v 2, ∃ a ∈ v 0, ∃ t ∈ p, ∃ y ∈ t, p = pair a y ∧ y ⊆ v 1 := by
    rw [Formula.Realize]; simp [relMap_mem, Fin.snoc]
  have h2 : Formula.Realize
      ((BoundedFormula.relabel (k := 0) ![Sum.inl 2, Sum.inr 0] set.memDomFormula).allMem
        (var (Sum.inl 0))) v ↔ ∀ a ∈ v 0, ∃ y, pair a y ∈ v 2 := by
    rw [Formula.Realize]; simp [realize_memDomFormula, relMap_mem, Fin.snoc]
  have h3 : Formula.Realize
      (((((BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 3, Sum.inr 0] set.pairFormula ⟹
        BoundedFormula.relabel (k := 0) ![Sum.inl 0, Sum.inl 2, Sum.inr 1, Sum.inr 3]
          set.uniqueArgAtFormula).allMem &2).allMem &0).allMem (var (Sum.inl 0))).allMem
        (var (Sum.inl 2))) v ↔
      ∀ p ∈ v 2, ∀ a ∈ v 0, ∀ t ∈ p, ∀ y ∈ t, p = pair a y →
        ∀ a' ∈ v 0, pair a' y ∈ v 2 → a' = a := by
    rw [Formula.Realize]; simp [realize_uniqueArgAtFormula, relMap_mem, Fin.snoc]
  rw [set.isInjToPowersetFormula, Formula.realize_inf, Formula.realize_inf, Formula.realize_inf,
    isInjFunc_iff, h0, h1, h2, h3]
  constructor
  · rintro ⟨⟨⟨hfun, hsub⟩, hdom⟩, hinj⟩
    refine ⟨⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩, fun a a' y ha ha' ↦ ?_⟩
    · obtain ⟨a, ha, _, _, y, _, hpy, hyb⟩ := hsub p hp
      exact hpy ▸ pair_mem_prod.2 ⟨ha, mem_powerset.2 hyb⟩
    · obtain ⟨y, hy⟩ := hdom a ha
      exact ⟨y, hy, fun y' hy' ↦ hfun.eq_of_pair_mem hy' hy⟩
    · obtain ⟨_, ha₁, _, _, _, _, h₁, -⟩ := hsub _ ha
      obtain ⟨rfl, rfl⟩ := pair_inj.1 h₁
      obtain ⟨_, ha₂, _, _, _, _, h₂, -⟩ := hsub _ ha'
      obtain ⟨rfl, -⟩ := pair_inj.1 h₂
      exact (hinj _ ha a ha₁ _ (pair_mem_pair a y) y (mem_pair.2 (.inr rfl)) rfl a' ha₂ ha').symm
  · rintro ⟨hf, hinj⟩
    refine ⟨⟨⟨hf.isFunction, fun p hp ↦ ?_⟩, fun a ha ↦ ?_⟩,
      fun p hp a _ _ _ y _ heq a' _ ha'y ↦ hinj a' a y ha'y (heq ▸ hp)⟩
    · obtain ⟨a, ha, y, hy, rfl⟩ := mem_prod.1 (hf.1 hp)
      exact ⟨a, ha, _, pair_mem_pair a y, y, mem_pair.2 (.inr rfl), rfl, mem_powerset.1 hy⟩
    · obtain ⟨y, -, hy⟩ := hf.exists_mem ha
      exact ⟨y, hy⟩

end ZFSet

/-! ### Absoluteness of `Δ₀` formulas for transitive classes -/

namespace ZFClass

open FirstOrder Language

variable {C : ZFClass.{u}}

/-- Absoluteness of `x = ∅` for transitive classes. -/
theorem IsTransitive.realize_emptyFormula (hC : C.IsTransitive) (v : Fin 1 → C) :
    set.emptyFormula.Realize v ↔ (v 0 : ZFSet.{u}) = ∅ := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_emptyFormula, ZFSet.realize_emptyFormula]
  rfl

/-- Absoluteness of `z = x ∪ y` for transitive classes. -/
theorem IsTransitive.realize_unionFormula (hC : C.IsTransitive) (v : Fin 3 → C) :
    set.unionFormula.Realize v ↔ (v 2 : ZFSet.{u}) = (v 0 : ZFSet.{u}) ∪ (v 1 : ZFSet.{u}) := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_unionFormula, ZFSet.realize_unionFormula]
  rfl

/-- Absoluteness of `z = x ∩ y` for transitive classes. -/
theorem IsTransitive.realize_interFormula (hC : C.IsTransitive) (v : Fin 3 → C) :
    set.interFormula.Realize v ↔ (v 2 : ZFSet.{u}) = (v 0 : ZFSet.{u}) ∩ (v 1 : ZFSet.{u}) := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_interFormula, ZFSet.realize_interFormula]
  rfl

/-- Absoluteness of `y = ⋃₀ x` for transitive classes. -/
theorem IsTransitive.realize_sUnionFormula (hC : C.IsTransitive) (v : Fin 2 → C) :
    set.sUnionFormula.Realize v ↔ (v 1 : ZFSet.{u}) = ZFSet.sUnion (v 0 : ZFSet.{u}) := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_sUnionFormula, ZFSet.realize_sUnionFormula]
  simp only [Function.comp_apply]

/-- Absoluteness of `y = x ∪ {x}` for transitive classes. -/
theorem IsTransitive.realize_succFormula (hC : C.IsTransitive) (v : Fin 2 → C) :
    set.succFormula.Realize v ↔
      (v 1 : ZFSet.{u}) = insert (v 0 : ZFSet.{u}) (v 0 : ZFSet.{u}) := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_succFormula, ZFSet.realize_succFormula]
  rfl

/-- Absoluteness of being a successor ordinal for transitive classes. -/
theorem IsTransitive.realize_isSuccOrdinalFormula (hC : C.IsTransitive) (v : Fin 1 → C) :
    set.isSuccOrdinalFormula.Realize v ↔
      ∃ o : Ordinal.{u}, (v 0 : ZFSet.{u}) = (o + 1).toZFSet := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_isSuccOrdinalFormula,
    ZFSet.realize_isSuccOrdinalFormula]
  rfl

/-- Absoluteness of being a limit ordinal for transitive classes. -/
theorem IsTransitive.realize_isLimitOrdinalFormula (hC : C.IsTransitive) (v : Fin 1 → C) :
    set.isLimitOrdinalFormula.Realize v ↔
      ∃ o : Ordinal.{u}, Order.IsSuccLimit o ∧ (v 0 : ZFSet.{u}) = o.toZFSet := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_isLimitOrdinalFormula,
    ZFSet.realize_isLimitOrdinalFormula]
  rfl

/-- Absoluteness of being a natural number (`x ∈ ω`) for transitive classes. -/
theorem IsTransitive.realize_isNatFormula (hC : C.IsTransitive) (v : Fin 1 → C) :
    set.isNatFormula.Realize v ↔ (v 0 : ZFSet.{u}) ∈ ZFSet.omega := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_isNatFormula, ZFSet.realize_isNatFormula]
  rfl

/-- Absoluteness of `x = ω` for transitive classes. -/
theorem IsTransitive.realize_omegaFormula (hC : C.IsTransitive) (v : Fin 1 → C) :
    set.omegaFormula.Realize v ↔ (v 0 : ZFSet.{u}) = ZFSet.omega := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_omegaFormula, ZFSet.realize_omegaFormula]
  rfl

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

/-- Absoluteness of being a function graph for transitive classes. -/
theorem IsTransitive.realize_isFunctionFormula (hC : C.IsTransitive) (v : Fin 1 → C) :
    set.isFunctionFormula.Realize v ↔ ZFSet.IsFunction (v 0 : ZFSet.{u}) := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_isFunctionFormula,
    ZFSet.realize_isFunctionFormula]
  rfl

/-- Absoluteness of being the domain of a set for transitive classes. -/
theorem IsTransitive.realize_domFormula (hC : C.IsTransitive) (v : Fin 2 → C) :
    set.domFormula.Realize v ↔
      ∀ a, a ∈ (v 1 : ZFSet.{u}) ↔ ∃ b, ZFSet.pair a b ∈ (v 0 : ZFSet.{u}) := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_domFormula, ZFSet.realize_domFormula]
  rfl

/-- Absoluteness of being the range of a set for transitive classes. -/
theorem IsTransitive.realize_ranFormula (hC : C.IsTransitive) (v : Fin 2 → C) :
    set.ranFormula.Realize v ↔
      ∀ b, b ∈ (v 1 : ZFSet.{u}) ↔ ∃ a, ZFSet.pair a b ∈ (v 0 : ZFSet.{u}) := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_ranFormula, ZFSet.realize_ranFormula]
  rfl

/-- Absoluteness of `z = x × y` for transitive classes. -/
theorem IsTransitive.realize_prodFormula (hC : C.IsTransitive) (v : Fin 3 → C) :
    set.prodFormula.Realize v ↔
      (v 2 : ZFSet.{u}) = ZFSet.prod (v 0 : ZFSet.{u}) (v 1 : ZFSet.{u}) := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_prodFormula, ZFSet.realize_prodFormula]
  rfl

/-- Absoluteness of restriction of a relation to a set for transitive classes. -/
theorem IsTransitive.realize_restrictFormula (hC : C.IsTransitive) (v : Fin 3 → C) :
    set.restrictFormula.Realize v ↔
      ∀ p, p ∈ (v 2 : ZFSet.{u}) ↔
        p ∈ (v 0 : ZFSet.{u}) ∧ ∃ a ∈ (v 1 : ZFSet.{u}), ∃ b, p = ZFSet.pair a b := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_restrictFormula, ZFSet.realize_restrictFormula]
  rfl

/-- Absoluteness of image of a set under a relation for transitive classes. -/
theorem IsTransitive.realize_imageFormula (hC : C.IsTransitive) (v : Fin 3 → C) :
    set.imageFormula.Realize v ↔
      ∀ b, b ∈ (v 2 : ZFSet.{u}) ↔
        ∃ a ∈ (v 1 : ZFSet.{u}), ZFSet.pair a b ∈ (v 0 : ZFSet.{u}) := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_imageFormula, ZFSet.realize_imageFormula]
  rfl

/-- Absoluteness of function application `f(x) = y` for transitive classes. -/
theorem IsTransitive.realize_applyFormula (hC : C.IsTransitive) (v : Fin 3 → C) :
    set.applyFormula.Realize v ↔
      ZFSet.IsFunction (v 0 : ZFSet.{u}) ∧
        ZFSet.pair (v 1 : ZFSet.{u}) (v 2) ∈ (v 0 : ZFSet.{u}) := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_applyFormula, ZFSet.realize_applyFormula]
  rfl

/-- Absoluteness of being an injection into a power set for transitive classes. -/
theorem IsTransitive.realize_isInjToPowersetFormula (hC : C.IsTransitive) (v : Fin 3 → C) :
    set.isInjToPowersetFormula.Realize v ↔
      ZFSet.IsInjFunc (v 0 : ZFSet.{u}) (ZFSet.powerset (v 1 : ZFSet.{u})) (v 2 : ZFSet.{u}) := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_isInjToPowersetFormula,
    ZFSet.realize_isInjToPowersetFormula]
  rfl

end ZFClass
