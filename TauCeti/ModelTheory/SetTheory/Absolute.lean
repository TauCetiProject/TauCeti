/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Function
public import TauCeti.ModelTheory.SetTheory.Ordinal

/-!
# `Δ₀` formulas for the standard notions of set theory

This file defines `Δ₀` formulas of the language of set theory `FirstOrder.Language.set` for the
standard set-theoretic operations and predicates on relations, products, and functions, proves that
each formula is `Δ₀`, and computes its truth value in the universe of sets and in every transitive
class `C` with the inherited membership:

* Boolean and basic set-forming operations: `z = x ∪ y`, `z = x ∩ y`, `y = ⋃₀ x`, and
  `z = x × y`.
* Relations and functions: membership in the domain or range of a set, being a function graph
  (`ZFSet.IsFunction`), domain, range, restriction of a relation to a set, image of a set under a
  relation, function application `f(x) = y`, and injecting a set into the power set of another set.

The formulas for emptiness, successor, ordinal classification, and `ω` live in
`TauCeti.ModelTheory.SetTheory.Ordinal`; the formulas for ordered pairs and sets of ordered pairs
live in `TauCeti.ModelTheory.SetTheory.Pair`. Because every quantifier in each formula is bounded
by membership, absoluteness of `Δ₀` formulas (`ZFClass.IsTransitive.formula_realize_val_comp`)
transfers every universe characterization directly to every transitive class.

## Main declarations

* `FirstOrder.Language.set.unionFormula`, `interFormula`, `sUnionFormula`, `prodFormula`:
  `Δ₀` formulas for basic set operations.
* `FirstOrder.Language.set.memDomFormula`, `memRanFormula`, `isFunctionFormula`, `domFormula`,
  `ranFormula`, `restrictFormula`, `imageFormula`, `applyFormula`, `isInjToPowersetFormula`: `Δ₀`
  formulas for relations and functions.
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

@[simp]
theorem isDeltaZero_unionFormula : unionFormula.IsDeltaZero := by
  simp [unionFormula]

@[simp]
theorem isDeltaZero_interFormula : interFormula.IsDeltaZero := by
  simp [interFormula]

@[simp]
theorem isDeltaZero_sUnionFormula : sUnionFormula.IsDeltaZero := by
  simp [sUnionFormula]

/-! ### `Δ₀` formulas for relations, products, and functions -/

/-- Helper `Δ₀` formula in `f = 0`, `a = 1`, `b = 2`: `∀ b', ⟨a, b'⟩ ∈ f → b' = b`. -/
private def uniqueValAtFormula : Language.set.Formula (Fin 3) :=
  (((BoundedFormula.relabel (k := 0) ![Sum.inl 1, Sum.inr 2, Sum.inr 0] pairFormula ⟹
    &2 =' var (Sum.inl 2)).allMem &1).allMem &0).allMem (var (Sum.inl 0))

/-- The `Δ₀` formula in `x = 0`, `a = 1` saying that `a` belongs to the domain of `x`:
`∃ b, ⟨a, b⟩ ∈ x`. -/
def memDomFormula : Language.set.Formula (Fin 2) :=
  (((BoundedFormula.relabel (k := 0) ![Sum.inl 1, Sum.inr 2, Sum.inr 0] pairFormula).exMem
    &1).exMem &0).exMem (var (Sum.inl 0))

/-- The `Δ₀` formula in `x = 0`, `b = 1` saying that `b` belongs to the range of `x`:
`∃ a, ⟨a, b⟩ ∈ x`. -/
def memRanFormula : Language.set.Formula (Fin 2) :=
  (((BoundedFormula.relabel (k := 0) ![Sum.inr 2, Sum.inl 1, Sum.inr 0] pairFormula).exMem
    &1).exMem &0).exMem (var (Sum.inl 0))

/-- Helper `Δ₀` formula in `x = 0`, `f = 1`, `a = 2`, `b = 3`:
`∀ a' ∈ x, ⟨a', b⟩ ∈ f → a' = a`. -/
private def uniqueArgAtFormula : Language.set.Formula (Fin 4) :=
  (BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inl 3, Sum.inl 1] pairMemFormula ⟹
    &0 =' var (Sum.inl 2)).allMem (var (Sum.inl 0))

private theorem isDeltaZero_uniqueValAtFormula : uniqueValAtFormula.IsDeltaZero :=
  ((((isDeltaZero_pairFormula.relabel _).imp (isDeltaZero_equal _ _)).allMem _).allMem _).allMem _

@[simp]
theorem isDeltaZero_memDomFormula : memDomFormula.IsDeltaZero :=
  (((isDeltaZero_pairFormula.relabel _).exMem _).exMem _).exMem _

@[simp]
theorem isDeltaZero_memRanFormula : memRanFormula.IsDeltaZero :=
  (((isDeltaZero_pairFormula.relabel _).exMem _).exMem _).exMem _

private theorem isDeltaZero_uniqueArgAtFormula : uniqueArgAtFormula.IsDeltaZero :=
  ((isDeltaZero_pairMemFormula.relabel _).imp (isDeltaZero_equal _ _)).allMem _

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
theorem isDeltaZero_isFunctionFormula : isFunctionFormula.IsDeltaZero := by
  simp [isFunctionFormula, IsDeltaZero.relabel, isDeltaZero_uniqueValAtFormula]

@[simp]
theorem isDeltaZero_domFormula : domFormula.IsDeltaZero := by
  simp [domFormula, IsDeltaZero.relabel]

@[simp]
theorem isDeltaZero_ranFormula : ranFormula.IsDeltaZero := by
  simp [ranFormula, IsDeltaZero.relabel]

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
  simp [isInjToPowersetFormula, Formula.relabel, IsDeltaZero.relabel,
    isDeltaZero_uniqueArgAtFormula]

end FirstOrder.Language.set

/-! ### Satisfaction in the universe of sets -/

namespace ZFSet

open FirstOrder Language BoundedFormula

/-! #### Basic set operations -/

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

/-! #### Relations, products, and functions -/

private theorem forall_pair_mem_iff {f : ZFSet.{u}} {P : ZFSet.{u} → ZFSet.{u} → Prop} :
    (∀ p ∈ f, ∀ s ∈ p, ∀ a ∈ s, ∀ t ∈ p, ∀ b ∈ t, p = pair a b → P a b) ↔
      ∀ a b, pair a b ∈ f → P a b :=
  ⟨fun h a b hab ↦ h _ hab _ (singleton_mem_pair a b) a (mem_singleton.2 rfl)
      _ (pair_mem_pair a b) b (mem_pair.2 (.inr rfl)) rfl,
    fun h _ hp _ _ a _ _ _ b _ heq ↦ h a b (heq ▸ hp)⟩

private theorem realize_uniqueValAtFormula (v : Fin 3 → ZFSet.{u}) :
    set.uniqueValAtFormula.Realize v ↔ ∀ b', pair (v 1) b' ∈ v 0 → b' = v 2 := by
  have hr : set.uniqueValAtFormula.Realize v ↔
      ∀ q ∈ v 0, ∀ t ∈ q, ∀ b' ∈ t, q = pair (v 1) b' → b' = v 2 := by
    rw [set.uniqueValAtFormula, Formula.Realize]
    simp [relMap_mem, Fin.snoc]
  rw [hr]
  refine ⟨fun h b' hb' ↦ h _ hb' _ (pair_mem_pair _ _) b' (mem_pair.2 (.inr rfl)) rfl,
    fun h _ hq _ _ b' _ heq ↦ h b' (heq ▸ hq)⟩

/-- In the universe of sets, `memDomFormula` holds of `(x, a)` exactly when `a` belongs to the
domain of `x`. -/
@[simp]
theorem realize_memDomFormula (v : Fin 2 → ZFSet.{u}) :
    set.memDomFormula.Realize v ↔ ∃ b, pair (v 1) b ∈ v 0 := by
  have hr : set.memDomFormula.Realize v ↔
      ∃ p ∈ v 0, ∃ t ∈ p, ∃ b ∈ t, p = pair (v 1) b := by
    rw [set.memDomFormula, Formula.Realize]
    simp [relMap_mem, Fin.snoc]
  rw [hr]
  exact ⟨fun ⟨_, hp, _, _, b, _, heq⟩ ↦ ⟨b, heq ▸ hp⟩,
    fun ⟨b, hb⟩ ↦ ⟨_, hb, _, pair_mem_pair _ _, b, mem_pair.2 (.inr rfl), rfl⟩⟩

/-- In the universe of sets, `memRanFormula` holds of `(x, b)` exactly when `b` belongs to the
range of `x`. -/
@[simp]
theorem realize_memRanFormula (v : Fin 2 → ZFSet.{u}) :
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
  rw [hr, forall_pair_mem_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h a b b' hab hab' ↦ (h a b hab b' hab').symm,
      fun h a b hab b' hab' ↦ (h a b b' hab hab').symm⟩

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
    simp [relMap_mem, Fin.snoc]
  have h2 : Formula.Realize
      ((((((BoundedFormula.relabel (k := 0) ![Sum.inr 2, Sum.inr 4, Sum.inr 0] set.pairFormula ⟹
        mem.boundedFormula₂ &2 (var (Sum.inl 1))).allMem &3).allMem &0).allMem &1).allMem &0).allMem
        (var (Sum.inl 0))) v ↔
      ∀ p ∈ v 0, ∀ s ∈ p, ∀ a ∈ s, ∀ t ∈ p, ∀ b ∈ t, p = pair a b → a ∈ v 1 := by
    rw [Formula.Realize]
    simp [relMap_mem, Fin.snoc]
  rw [h1, h2, forall_pair_mem_iff]
  exact ⟨fun ⟨hsub, hsup⟩ a ↦ ⟨hsub a, fun ⟨b, hb⟩ ↦ hsup a b hb⟩,
    fun h ↦ ⟨fun a ha ↦ (h a).1 ha, fun a b hb ↦ (h a).2 ⟨b, hb⟩⟩⟩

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
    simp [relMap_mem, Fin.snoc]
  have h2 : Formula.Realize
      ((((((BoundedFormula.relabel (k := 0) ![Sum.inr 2, Sum.inr 4, Sum.inr 0] set.pairFormula ⟹
        mem.boundedFormula₂ &4 (var (Sum.inl 1))).allMem &3).allMem &0).allMem &1).allMem &0).allMem
        (var (Sum.inl 0))) v ↔
      ∀ p ∈ v 0, ∀ s ∈ p, ∀ a ∈ s, ∀ t ∈ p, ∀ b ∈ t, p = pair a b → b ∈ v 1 := by
    rw [Formula.Realize]
    simp [relMap_mem, Fin.snoc]
  rw [h1, h2, forall_pair_mem_iff]
  exact ⟨fun ⟨hsub, hsup⟩ b ↦ ⟨hsub b, fun ⟨a, ha⟩ ↦ hsup a b ha⟩,
    fun h ↦ ⟨fun b hb ↦ (h b).1 hb, fun a b ha ↦ (h b).2 ⟨a, ha⟩⟩⟩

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
    isInjFunc_iff_forall_mem, h0, h1, h2, h3]
  constructor
  · rintro ⟨⟨⟨hfun, hsub⟩, hdom⟩, hinj⟩
    refine ⟨⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩, fun a ha a' ha' y _ hay ha'y ↦ ?_⟩
    · obtain ⟨a, ha, _, _, y, _, hpy, hyb⟩ := hsub p hp
      exact hpy ▸ pair_mem_prod.2 ⟨ha, mem_powerset.2 hyb⟩
    · obtain ⟨y, hy⟩ := hdom a ha
      exact ⟨y, hy, fun y' hy' ↦ hfun.eq_of_pair_mem hy' hy⟩
    · exact (hinj _ hay a ha _ (pair_mem_pair a y) y (mem_pair.2 (.inr rfl)) rfl a' ha' ha'y).symm
  · rintro ⟨hf, hinj⟩
    refine ⟨⟨⟨hf.isFunction, fun p hp ↦ ?_⟩, fun a ha ↦ ?_⟩,
      fun p hp a ha _ _ y _ heq a' ha' ha'y ↦
        hinj a' ha' a ha y (pair_mem_prod.1 (hf.1 (heq ▸ hp))).2 ha'y (heq ▸ hp)⟩
    · obtain ⟨a, ha, y, hy, rfl⟩ := mem_prod.1 (hf.1 hp)
      exact ⟨a, ha, _, pair_mem_pair a y, y, mem_pair.2 (.inr rfl), rfl, mem_powerset.1 hy⟩
    · obtain ⟨y, -, hy⟩ := hf.exists_mem ha
      exact ⟨y, hy⟩

end ZFSet

/-! ### Absoluteness of `Δ₀` formulas for transitive classes -/

namespace ZFClass

open FirstOrder Language

variable {C : ZFClass.{u}}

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

/-- Absoluteness of membership in the domain of a set for transitive classes. -/
theorem IsTransitive.realize_memDomFormula (hC : C.IsTransitive) (v : Fin 2 → C) :
    set.memDomFormula.Realize v ↔ ∃ b, ZFSet.pair (v 1 : ZFSet.{u}) b ∈ (v 0 : ZFSet.{u}) := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_memDomFormula, ZFSet.realize_memDomFormula]
  rfl

/-- Absoluteness of membership in the range of a set for transitive classes. -/
theorem IsTransitive.realize_memRanFormula (hC : C.IsTransitive) (v : Fin 2 → C) :
    set.memRanFormula.Realize v ↔ ∃ a, ZFSet.pair a (v 1 : ZFSet.{u}) ∈ (v 0 : ZFSet.{u}) := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_memRanFormula, ZFSet.realize_memRanFormula]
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
