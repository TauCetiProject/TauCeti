/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Absolute
public import TauCeti.ModelTheory.SetTheory.LevyHierarchy.Basic
public import TauCeti.SetTheory.ZFC.Class.Cardinal

/-!
# `Π₁` and `Σ₁` formulas for power set, cardinals, and countability

This file defines first-order formulas of the language of set theory `FirstOrder.Language.set`
for power set, cardinals, regular cardinals, the relative strong limit property (which allows `0`,
unlike Mathlib's `Cardinal.IsStrongLimit`), inaccessible cardinals, and countability, places them
in the Lévy hierarchy, and computes their truth values in transitive classes and in the universe of
sets:

* `y` is the power set of `x` (`Π₁`): `(y : Set ZFSet) = (ZFSet.powerset x : Set ZFSet) ∩ C`.
* `x` is a cardinal, regular, has the strong limit property (allowing `0`), or is inaccessible
  (`Π₁`): the relative predicates `ZFClass.IsCardinalIn`, `ZFClass.IsRegularIn`,
  `ZFClass.IsStrongLimitIn`, and `ZFClass.IsInaccessibleIn`.
* `x` is countable (`Σ₁`): `ω ∈ C` and `C` contains an injection of `x` into `ω`.

Each `Π₁` formula is written with a single outer universal quantifier so that it belongs to
`FirstOrder.Language.BoundedFormula.IsLevyPi 1` directly, and `isCountableFormula` has two outer
existential quantifiers so that it belongs to `IsLevySigma 1`.

## Main declarations

* `FirstOrder.Language.set.powersetFormula`, `isCardinalFormula`, `isRegularFormula`,
  `isStrongLimitFormula`, `isInaccessibleFormula`, `isCountableFormula`: the `Π₁` and `Σ₁`
  formulas.
* `FirstOrder.Language.set.isLevyPi_*`, `FirstOrder.Language.set.isLevySigma_isCountableFormula`:
  their complexity in the Lévy hierarchy.
* `ZFClass.IsTransitive.realize_*` (and `*_toZFSet` for the four cardinal predicates):
  characterizations in every transitive class.
* `ZFSet.realize_powersetFormula`, `ZFSet.realize_isCardinalFormula`,
  `ZFSet.realize_isRegularFormula`, `ZFSet.realize_isStrongLimitFormula`,
  `ZFSet.realize_isInaccessibleFormula`, `ZFSet.realize_isCountableFormula`: characterizations in
  the universe of sets.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapters 12 and 13
  (the Lévy hierarchy and relative cardinal notions).
* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter IV.
-/

public section

universe u

namespace FirstOrder.Language.set

open BoundedFormula

/-- The `Π₁` formula saying that `y` (variable `1`) is the power set of `x` (variable `0`). -/
def powersetFormula : Language.set.Formula (Fin 2) :=
  (mem.boundedFormula₂ &0 (var (Sum.inl 1)) ⇔
    BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inl 0] (subsetFormula 0 1)).all

/-- Body of `isCardinalFormula` under the outer universal quantifier over `f = &0`. -/
private def isCardinalBody : Language.set.BoundedFormula (Fin 1) 1 :=
  BoundedFormula.relabel (k := 0) ![Sum.inl 0] isOrdinalFormula ⊓
    ((BoundedFormula.relabel (k := 0) ![Sum.inl 0, Sum.inr 1, Sum.inr 0]
      isInjFuncFormula).not).allMem (var (Sum.inl 0))

/-- Range-boundedness body of `isRegularFormula` under the outer universal quantifier over
`f = &0`. -/
private def isRegularRangeBody : Language.set.BoundedFormula (Fin 1) 1 :=
  (BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inl 0, Sum.inr 0] isFuncFormula ⟹
    ((((BoundedFormula.relabel (k := 0) ![Sum.inr 3, Sum.inr 4, Sum.inr 0] pairMemFormula ⟹
      BoundedFormula.relabel (k := 0) ![Sum.inr 4, Sum.inr 2] (subsetFormula 0 1)).allMem
      (var (Sum.inl 0))).allMem &1).exMem (var (Sum.inl 0)))).allMem (var (Sum.inl 0))

/-- Body of `isStrongLimitFormula` under the outer universal quantifier over `f = &0`. -/
private def isStrongLimitBody : Language.set.BoundedFormula (Fin 1) 1 :=
  BoundedFormula.relabel (k := 0) ![Sum.inl 0] isOrdinalFormula ⊓
    ((BoundedFormula.relabel (k := 0) ![Sum.inl 0, Sum.inr 1, Sum.inr 0]
      isInjToPowersetFormula).not).allMem (var (Sum.inl 0))

private theorem isDeltaZero_isCardinalBody : isCardinalBody.IsDeltaZero :=
  (isDeltaZero_isOrdinalFormula.relabel _).inf
    ((isDeltaZero_isInjFuncFormula.relabel _).not.allMem _)

private theorem isDeltaZero_isRegularRangeBody : isRegularRangeBody.IsDeltaZero :=
  ((isDeltaZero_isFuncFormula.relabel _).imp
    (((((isDeltaZero_pairMemFormula.relabel _).imp
      ((isDeltaZero_subsetFormula _ _).relabel _)).allMem _).allMem _).exMem _)).allMem _

private theorem isDeltaZero_isStrongLimitBody : isStrongLimitBody.IsDeltaZero :=
  (isDeltaZero_isOrdinalFormula.relabel _).inf
    ((isDeltaZero_isInjToPowersetFormula.relabel _).not.allMem _)

/-- The `Π₁` formula saying that `x` (variable `0`) is a cardinal: an ordinal with no injection
into any smaller ordinal. -/
def isCardinalFormula : Language.set.Formula (Fin 1) :=
  isCardinalBody.all

/-- The `Π₁` formula saying that `x` (variable `0`) is a regular cardinal: an infinite cardinal
such that every function into it from a smaller ordinal has bounded range. -/
def isRegularFormula : Language.set.Formula (Fin 1) :=
  (isCardinalBody ⊓ (BoundedFormula.relabel (k := 0) ![Sum.inl 0] isNatFormula).not ⊓
    isRegularRangeBody).all

/-- The `Π₁` formula saying that `x` (variable `0`) has the relative strong limit property: an
ordinal with no injection into the power set of any smaller ordinal. This formula accepts `∅`
(the ordinal `0`), unlike Mathlib's `Cardinal.IsStrongLimit`. -/
def isStrongLimitFormula : Language.set.Formula (Fin 1) :=
  isStrongLimitBody.all

/-- The `Π₁` formula saying that `x` (variable `0`) is an inaccessible cardinal: an uncountable
regular strong limit cardinal. -/
def isInaccessibleFormula : Language.set.Formula (Fin 1) :=
  ((BoundedFormula.relabel (k := 0) ![Sum.inr 1] omegaFormula).exMem (var (Sum.inl 0)) ⊓
    isCardinalBody ⊓ isRegularRangeBody ⊓ isStrongLimitBody).all

/-- The `Σ₁` formula saying that `x` (variable `0`) is countable: `ω` exists and there is an
injection of `x` into `ω`. -/
def isCountableFormula : Language.set.Formula (Fin 1) :=
  (BoundedFormula.relabel (k := 0) ![Sum.inr 0] omegaFormula ⊓
    BoundedFormula.relabel (k := 0) ![Sum.inl 0, Sum.inr 0, Sum.inr 1] isInjFuncFormula).ex.ex

@[simp]
theorem isLevyPi_powersetFormula : powersetFormula.IsLevyPi 1 :=
  (IsLevyPi.of_sigma (.zero ((isDeltaZero_mem_boundedFormula₂ _ _).iff
    ((isDeltaZero_subsetFormula _ _).relabel _)))).all

@[simp]
theorem isLevyPi_isCardinalFormula : isCardinalFormula.IsLevyPi 1 :=
  (IsLevyPi.of_sigma (.zero isDeltaZero_isCardinalBody)).all

@[simp]
theorem isLevyPi_isRegularFormula : isRegularFormula.IsLevyPi 1 :=
  (IsLevyPi.of_sigma (.zero ((isDeltaZero_isCardinalBody.inf
    (isDeltaZero_isNatFormula.relabel _).not).inf isDeltaZero_isRegularRangeBody))).all

@[simp]
theorem isLevyPi_isStrongLimitFormula : isStrongLimitFormula.IsLevyPi 1 :=
  (IsLevyPi.of_sigma (.zero isDeltaZero_isStrongLimitBody)).all

@[simp]
theorem isLevyPi_isInaccessibleFormula : isInaccessibleFormula.IsLevyPi 1 :=
  (IsLevyPi.of_sigma (.zero (((((isDeltaZero_omegaFormula.relabel _).exMem _).inf
    isDeltaZero_isCardinalBody).inf isDeltaZero_isRegularRangeBody).inf
    isDeltaZero_isStrongLimitBody))).all

@[simp]
theorem isLevySigma_isCountableFormula : isCountableFormula.IsLevySigma 1 :=
  ((IsLevySigma.of_pi (.zero ((isDeltaZero_omegaFormula.relabel _).inf
    (isDeltaZero_isInjFuncFormula.relabel _)))).ex).ex

end FirstOrder.Language.set

/-! ### Realization in transitive classes -/

namespace ZFClass

open FirstOrder Language
open scoped Ordinal

variable {C : ZFClass.{u}}

/-- In a transitive class `C`, `powersetFormula` holds of `(x, y)` exactly when the members of
`y` are the subsets of `x` that lie in `C`. -/
theorem IsTransitive.realize_powersetFormula (hC : C.IsTransitive) (v : Fin 2 → C) :
    set.powersetFormula.Realize v ↔
      ((v 1 : ZFSet.{u}) : Set ZFSet.{u}) =
        (ZFSet.powerset (v 0 : ZFSet.{u}) : Set ZFSet.{u}) ∩ C := by
  rw [set.powersetFormula, Formula.Realize, Set.ext_iff]
  suffices h : (∀ z : C, (z : ZFSet.{u}) ∈ (v 1 : ZFSet.{u}) ↔ (z : ZFSet.{u}) ⊆ v 0) ↔
      ∀ z : ZFSet.{u}, z ∈ (v 1 : ZFSet.{u}) ↔ z ⊆ v 0 ∧ z ∈ C by
    simpa [hC.realize_subsetFormula, relMap_mem, Fin.snoc] using h
  exact ⟨fun h z ↦ ⟨fun hz ↦ ⟨(h ⟨z, hC.mem_trans hz (v 1).prop⟩).1 hz, hC.mem_trans hz (v 1).prop⟩,
      fun ⟨hz, hzC⟩ ↦ (h ⟨z, hzC⟩).2 hz⟩,
    fun h z ↦ ⟨fun hz ↦ ((h z).1 hz).1, fun hz ↦ (h z).2 ⟨hz, z.prop⟩⟩⟩

private theorem IsTransitive.realize_isCardinalBody (hC : C.IsTransitive) (v : Fin 1 → C)
    (f : C) :
    set.isCardinalBody.Realize v (fun _ ↦ f) ↔
      (v 0 : ZFSet.{u}).IsOrdinal ∧
        ∀ b < ZFSet.rank (v 0 : ZFSet.{u}), ¬ZFSet.IsInjFunc (v 0 : ZFSet.{u}) b.toZFSet f := by
  have hr : set.isCardinalBody.Realize v (fun _ ↦ f) ↔
      (v 0 : ZFSet.{u}).IsOrdinal ∧
        ∀ y ∈ (v 0 : ZFSet.{u}), ¬ZFSet.IsInjFunc (v 0 : ZFSet.{u}) y f := by
    rw [← hC.realize_val_comp set.isDeltaZero_isCardinalBody, set.isCardinalBody]
    simp [Fin.snoc]
  rw [hr]
  exact and_congr_right fun hord ↦ hord.forall_mem_iff

private theorem IsTransitive.forall_realize_isRegularRangeBody (hC : C.IsTransitive)
    (v : Fin 1 → C) (hord : (v 0 : ZFSet.{u}).IsOrdinal) :
    (∀ f : C, set.isRegularRangeBody.Realize v (Fin.snoc default f)) ↔
      ∀ b < ZFSet.rank (v 0 : ZFSet.{u}), ∀ f ∈ C,
        ZFSet.IsFunc b.toZFSet (ZFSet.rank (v 0 : ZFSet.{u})).toZFSet f →
          ∃ c < ZFSet.rank (v 0 : ZFSet.{u}),
            ∀ x ∈ b.toZFSet, ∀ y ∈ (ZFSet.rank (v 0 : ZFSet.{u})).toZFSet,
              ZFSet.pair x y ∈ f → y ⊆ c.toZFSet := by
  have hr (f : C) : set.isRegularRangeBody.Realize v (Fin.snoc default f) ↔
      ∀ b < ZFSet.rank (v 0 : ZFSet.{u}), ZFSet.IsFunc b.toZFSet (v 0 : ZFSet.{u}) f →
        ∃ c < ZFSet.rank (v 0 : ZFSet.{u}),
          ∀ x ∈ b.toZFSet, ∀ y ∈ (v 0 : ZFSet.{u}), ZFSet.pair x y ∈ (f : ZFSet.{u}) →
            y ⊆ c.toZFSet := by
    have hr' : set.isRegularRangeBody.Realize v (Fin.snoc default f) ↔
        ∀ z ∈ (v 0 : ZFSet.{u}), ZFSet.IsFunc z (v 0 : ZFSet.{u}) f →
          ∃ c ∈ (v 0 : ZFSet.{u}),
            ∀ x ∈ z, ∀ y ∈ (v 0 : ZFSet.{u}), ZFSet.pair x y ∈ (f : ZFSet.{u}) → y ⊆ c := by
      rw [← hC.realize_val_comp set.isDeltaZero_isRegularRangeBody, set.isRegularRangeBody]
      simp [Fin.snoc]
    rw [hr', hord.forall_mem_iff]
    exact forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ hord.exists_mem_iff
  simp only [hr, Subtype.forall, hord.toZFSet_rank_eq]
  exact forall₂_comm

private theorem IsTransitive.realize_isStrongLimitBody (hC : C.IsTransitive) (v : Fin 1 → C)
    (f : C) :
    set.isStrongLimitBody.Realize v (fun _ ↦ f) ↔
      (v 0 : ZFSet.{u}).IsOrdinal ∧
        ∀ b < ZFSet.rank (v 0 : ZFSet.{u}),
          ¬ZFSet.IsInjFunc (v 0 : ZFSet.{u}) (ZFSet.powerset b.toZFSet) f := by
  have hr : set.isStrongLimitBody.Realize v (fun _ ↦ f) ↔
      (v 0 : ZFSet.{u}).IsOrdinal ∧
        ∀ y ∈ (v 0 : ZFSet.{u}), ¬ZFSet.IsInjFunc (v 0 : ZFSet.{u}) (ZFSet.powerset y) f := by
    rw [← hC.realize_val_comp set.isDeltaZero_isStrongLimitBody, set.isStrongLimitBody]
    simp [Fin.snoc]
  rw [hr]
  exact and_congr_right fun hord ↦ hord.forall_mem_iff

/-- In a transitive class `C`, `isCardinalFormula` holds of `x` exactly when `x` is a von Neumann
ordinal that is a cardinal relative to `C`. -/
theorem IsTransitive.realize_isCardinalFormula (hC : C.IsTransitive) (v : Fin 1 → C) :
    set.isCardinalFormula.Realize v ↔
      (v 0 : ZFSet.{u}).IsOrdinal ∧ IsCardinalIn C (ZFSet.rank (v 0 : ZFSet.{u})) := by
  have : Nonempty C := ⟨v 0⟩
  rw [set.isCardinalFormula, Formula.Realize]
  simp only [BoundedFormula.realize_all, Fin.snoc_zero, hC.realize_isCardinalBody,
    forall_and_left, Subtype.forall, isCardinalIn_iff]
  exact and_congr_right fun hord ↦ by
    rw [forall₂_comm, hord.toZFSet_rank_eq]

/-- In a transitive class `C`, `isCardinalFormula` holds of a von Neumann ordinal `a.toZFSet`
exactly when `IsCardinalIn C a`. -/
theorem IsTransitive.realize_isCardinalFormula_toZFSet (hC : C.IsTransitive) {a : Ordinal.{u}}
    (ha : a.toZFSet ∈ C) :
    set.isCardinalFormula.Realize ![(⟨a.toZFSet, ha⟩ : C)] ↔ IsCardinalIn C a := by
  rw [hC.realize_isCardinalFormula]
  simp [ZFSet.isOrdinal_toZFSet]

/-- In a transitive class `C`, `isRegularFormula` holds of `x` exactly when `x` is a von Neumann
ordinal that is a regular cardinal relative to `C`. -/
theorem IsTransitive.realize_isRegularFormula (hC : C.IsTransitive) (v : Fin 1 → C) :
    set.isRegularFormula.Realize v ↔
      (v 0 : ZFSet.{u}).IsOrdinal ∧ IsRegularIn C (ZFSet.rank (v 0 : ZFSet.{u})) := by
  have : Nonempty C := ⟨v 0⟩
  have hcard : (∀ f : C, set.isCardinalBody.Realize v (Fin.snoc default f)) ↔
      (v 0 : ZFSet.{u}).IsOrdinal ∧ IsCardinalIn C (ZFSet.rank (v 0 : ZFSet.{u})) :=
    hC.realize_isCardinalFormula v
  have hr : set.isRegularFormula.Realize v ↔
      (((v 0 : ZFSet.{u}).IsOrdinal ∧ IsCardinalIn C (ZFSet.rank (v 0 : ZFSet.{u}))) ∧
        (v 0 : ZFSet.{u}) ∉ ZFSet.omega) ∧
        ∀ f : C, set.isRegularRangeBody.Realize v (Fin.snoc default f) := by
    rw [set.isRegularFormula, Formula.Realize]
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_inf, BoundedFormula.realize_not,
      Formula.boundedFormula_realize_relabel, forall_and, forall_const, hcard,
      hC.realize_isNatFormula, Function.comp_apply, Matrix.cons_val_zero, Sum.elim_inl]
  have hnotnat (hord : (v 0 : ZFSet.{u}).IsOrdinal) :
      (v 0 : ZFSet.{u}) ∉ ZFSet.omega ↔ (ω : Ordinal.{u}) ≤ ZFSet.rank (v 0 : ZFSet.{u}) := by
    rw [← Ordinal.toZFSet_omega0]
    conv_lhs => rw [← hord.toZFSet_rank_eq]
    rw [Ordinal.toZFSet_mem_toZFSet_iff, not_lt]
  rw [hr, isRegularIn_iff]
  exact ⟨fun ⟨⟨⟨hord, hcard'⟩, hω⟩, hrange⟩ ↦
      ⟨hord, (hnotnat hord).1 hω, hcard', (hC.forall_realize_isRegularRangeBody v hord).1 hrange⟩,
    fun ⟨hord, hω, hcard', hrange⟩ ↦
      ⟨⟨⟨hord, hcard'⟩, (hnotnat hord).2 hω⟩,
        (hC.forall_realize_isRegularRangeBody v hord).2 hrange⟩⟩

/-- In a transitive class `C`, `isRegularFormula` holds of a von Neumann ordinal `a.toZFSet`
exactly when `IsRegularIn C a`. -/
theorem IsTransitive.realize_isRegularFormula_toZFSet (hC : C.IsTransitive) {a : Ordinal.{u}}
    (ha : a.toZFSet ∈ C) :
    set.isRegularFormula.Realize ![(⟨a.toZFSet, ha⟩ : C)] ↔ IsRegularIn C a := by
  rw [hC.realize_isRegularFormula]
  simp [ZFSet.isOrdinal_toZFSet]

/-- In a transitive class `C`, `isStrongLimitFormula` holds of `x` exactly when `x` is a von
Neumann ordinal with the strong limit property relative to `C`. -/
theorem IsTransitive.realize_isStrongLimitFormula (hC : C.IsTransitive) (v : Fin 1 → C) :
    set.isStrongLimitFormula.Realize v ↔
      (v 0 : ZFSet.{u}).IsOrdinal ∧ IsStrongLimitIn C (ZFSet.rank (v 0 : ZFSet.{u})) := by
  have : Nonempty C := ⟨v 0⟩
  rw [set.isStrongLimitFormula, Formula.Realize]
  simp only [BoundedFormula.realize_all, Fin.snoc_zero, hC.realize_isStrongLimitBody,
    forall_and_left, Subtype.forall, isStrongLimitIn_iff]
  exact and_congr_right fun hord ↦ by
    rw [forall₂_comm, hord.toZFSet_rank_eq]

/-- In a transitive class `C`, `isStrongLimitFormula` holds of a von Neumann ordinal `a.toZFSet`
exactly when `IsStrongLimitIn C a`. -/
theorem IsTransitive.realize_isStrongLimitFormula_toZFSet (hC : C.IsTransitive) {a : Ordinal.{u}}
    (ha : a.toZFSet ∈ C) :
    set.isStrongLimitFormula.Realize ![(⟨a.toZFSet, ha⟩ : C)] ↔ IsStrongLimitIn C a := by
  rw [hC.realize_isStrongLimitFormula]
  simp [ZFSet.isOrdinal_toZFSet]

/-- In a transitive class `C`, `isInaccessibleFormula` holds of `x` exactly when `x` is a von
Neumann ordinal that is inaccessible relative to `C`. -/
theorem IsTransitive.realize_isInaccessibleFormula (hC : C.IsTransitive) (v : Fin 1 → C) :
    set.isInaccessibleFormula.Realize v ↔
      (v 0 : ZFSet.{u}).IsOrdinal ∧ IsInaccessibleIn C (ZFSet.rank (v 0 : ZFSet.{u})) := by
  have : Nonempty C := ⟨v 0⟩
  have hcard : (∀ f : C, set.isCardinalBody.Realize v (Fin.snoc default f)) ↔
      (v 0 : ZFSet.{u}).IsOrdinal ∧ IsCardinalIn C (ZFSet.rank (v 0 : ZFSet.{u})) :=
    hC.realize_isCardinalFormula v
  have hsl : (∀ f : C, set.isStrongLimitBody.Realize v (Fin.snoc default f)) ↔
      (v 0 : ZFSet.{u}).IsOrdinal ∧ IsStrongLimitIn C (ZFSet.rank (v 0 : ZFSet.{u})) :=
    hC.realize_isStrongLimitFormula v
  have hωmem : (∃ w : C, (w : ZFSet.{u}) ∈ (v 0 : ZFSet.{u}) ∧ (w : ZFSet.{u}) = ZFSet.omega) ↔
      ZFSet.omega ∈ (v 0 : ZFSet.{u}) :=
    ⟨fun ⟨_, hw, heq⟩ ↦ heq ▸ hw, fun h ↦ ⟨⟨ZFSet.omega, hC.mem_trans h (v 0).prop⟩, h, rfl⟩⟩
  have hr : set.isInaccessibleFormula.Realize v ↔
      (((ZFSet.omega ∈ (v 0 : ZFSet.{u}) ∧
        ((v 0 : ZFSet.{u}).IsOrdinal ∧ IsCardinalIn C (ZFSet.rank (v 0 : ZFSet.{u})))) ∧
        ∀ f : C, set.isRegularRangeBody.Realize v (Fin.snoc default f)) ∧
        ((v 0 : ZFSet.{u}).IsOrdinal ∧ IsStrongLimitIn C (ZFSet.rank (v 0 : ZFSet.{u})))) := by
    have hsnoc (p : Fin 1 → C) (w : C) : (Fin.snoc p w : Fin 2 → C) 1 = w :=
      Fin.snoc_last (α := fun _ ↦ C) w p
    rw [set.isInaccessibleFormula, Formula.Realize]
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_inf, BoundedFormula.realize_exMem,
      Formula.boundedFormula_realize_relabel, forall_and, hcard, hsl,
      hC.realize_omegaFormula, relMap_mem, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hsnoc, forall_const, hωmem]
  have hωiff (hord : (v 0 : ZFSet.{u}).IsOrdinal) :
      ZFSet.omega ∈ (v 0 : ZFSet.{u}) ↔ (ω : Ordinal.{u}) < ZFSet.rank (v 0 : ZFSet.{u}) := by
    rw [← Ordinal.toZFSet_omega0]
    conv_lhs => rw [← hord.toZFSet_rank_eq]
    rw [Ordinal.toZFSet_mem_toZFSet_iff]
  rw [hr, isInaccessibleIn_iff, isRegularIn_iff]
  exact ⟨fun ⟨⟨⟨hω, ⟨hord, hcard'⟩⟩, hrange⟩, ⟨_, hsl'⟩⟩ ↦
      have hωlt := (hωiff hord).1 hω
      ⟨hord, hωlt, ⟨hωlt.le, hcard', (hC.forall_realize_isRegularRangeBody v hord).1 hrange⟩, hsl'⟩,
    fun ⟨hord, hωlt, ⟨_, hcard', hrange⟩, hsl'⟩ ↦
      ⟨⟨⟨(hωiff hord).2 hωlt, ⟨hord, hcard'⟩⟩,
        (hC.forall_realize_isRegularRangeBody v hord).2 hrange⟩, ⟨hord, hsl'⟩⟩⟩

/-- In a transitive class `C`, `isInaccessibleFormula` holds of a von Neumann ordinal `a.toZFSet`
exactly when `IsInaccessibleIn C a`. -/
theorem IsTransitive.realize_isInaccessibleFormula_toZFSet (hC : C.IsTransitive) {a : Ordinal.{u}}
    (ha : a.toZFSet ∈ C) :
    set.isInaccessibleFormula.Realize ![(⟨a.toZFSet, ha⟩ : C)] ↔ IsInaccessibleIn C a := by
  rw [hC.realize_isInaccessibleFormula]
  simp [ZFSet.isOrdinal_toZFSet]

/-- In a transitive class `C`, `isCountableFormula` holds of `x` exactly when `ω ∈ C` and `C`
contains an injection of `x` into `ω`. -/
theorem IsTransitive.realize_isCountableFormula (hC : C.IsTransitive) (v : Fin 1 → C) :
    set.isCountableFormula.Realize v ↔
      ZFSet.omega ∈ C ∧ ∃ f ∈ C, ZFSet.IsInjFunc (v 0 : ZFSet.{u}) ZFSet.omega f := by
  have hr : set.isCountableFormula.Realize v ↔
      ∃ w f : C, (w : ZFSet.{u}) = ZFSet.omega ∧ ZFSet.IsInjFunc (v 0 : ZFSet.{u}) w f := by
    rw [set.isCountableFormula, Formula.Realize]
    simp [hC.realize_omegaFormula, hC.realize_isInjFuncFormula, Fin.snoc]
  rw [hr]
  exact ⟨fun ⟨w, f, hw, hf⟩ ↦ ⟨hw ▸ w.prop, f, f.prop, hw ▸ hf⟩,
    fun ⟨hω, f, hfC, hf⟩ ↦ ⟨⟨ZFSet.omega, hω⟩, ⟨f, hfC⟩, rfl, hf⟩⟩

end ZFClass

/-! ### Universe realizations of the `Π₁` and `Σ₁` formulas -/

namespace ZFSet

open FirstOrder Language

/-- In the universe of sets, `powersetFormula` holds of `(x, y)` exactly when
`y = ZFSet.powerset x`. -/
@[simp]
theorem realize_powersetFormula (v : Fin 2 → ZFSet.{u}) :
    set.powersetFormula.Realize v ↔ v 1 = powerset (v 0) := by
  rw [realize_univ_iff, ZFClass.isTransitive_univ.realize_powersetFormula, Set.inter_univ,
    SetLike.coe_set_eq]

/-- In the universe of sets, `isCardinalFormula` holds of `x` exactly when `x` is a von Neumann
ordinal equal to the initial ordinal of its cardinality. -/
@[simp]
theorem realize_isCardinalFormula (v : Fin 1 → ZFSet.{u}) :
    set.isCardinalFormula.Realize v ↔
      (v 0).IsOrdinal ∧ (v 0).rank = (v 0).rank.card.ord := by
  rw [realize_univ_iff, ZFClass.isTransitive_univ.realize_isCardinalFormula,
    ZFClass.isCardinalIn_univ_iff]

/-- In the universe of sets, `isRegularFormula` holds of `x` exactly when `x` is the von Neumann
ordinal of an initial ordinal of a regular cardinal. -/
@[simp]
theorem realize_isRegularFormula (v : Fin 1 → ZFSet.{u}) :
    set.isRegularFormula.Realize v ↔
      (v 0).IsOrdinal ∧ (v 0).rank.card.IsRegular ∧ (v 0).rank = (v 0).rank.card.ord := by
  rw [realize_univ_iff, ZFClass.isTransitive_univ.realize_isRegularFormula,
    ZFClass.isRegularIn_univ_iff]

/-- In the universe of sets, `isStrongLimitFormula` holds of `x` exactly when `x` is a von Neumann
ordinal satisfying `2 ^ b.card < x.rank.card` for all `b < x.rank` (this includes `x = ∅`). -/
@[simp]
theorem realize_isStrongLimitFormula (v : Fin 1 → ZFSet.{u}) :
    set.isStrongLimitFormula.Realize v ↔
      (v 0).IsOrdinal ∧ ∀ b < (v 0).rank, 2 ^ b.card < (v 0).rank.card := by
  rw [realize_univ_iff, ZFClass.isTransitive_univ.realize_isStrongLimitFormula,
    ZFClass.isStrongLimitIn_univ_iff]

/-- In the universe of sets, `isInaccessibleFormula` holds of `x` exactly when `x` is the von
Neumann ordinal of an initial ordinal of an inaccessible cardinal. -/
@[simp]
theorem realize_isInaccessibleFormula (v : Fin 1 → ZFSet.{u}) :
    set.isInaccessibleFormula.Realize v ↔
      (v 0).IsOrdinal ∧ (v 0).rank.card.IsInaccessible ∧ (v 0).rank = (v 0).rank.card.ord := by
  rw [realize_univ_iff, ZFClass.isTransitive_univ.realize_isInaccessibleFormula,
    ZFClass.isInaccessibleIn_univ_iff]

/-- In the universe of sets, `isCountableFormula` holds of `x` exactly when `x` is countable. -/
@[simp]
theorem realize_isCountableFormula (v : Fin 1 → ZFSet.{u}) :
    set.isCountableFormula.Realize v ↔ ((v 0 : ZFSet.{u}) : Set ZFSet.{u}).Countable := by
  rw [realize_univ_iff, ZFClass.isTransitive_univ.realize_isCountableFormula]
  simp only [Set.mem_univ, true_and]
  rw [exists_isInjFunc_iff_card_le, countable_coe_iff_card_le_aleph0,
    ← Ordinal.toZFSet_omega0, Ordinal.card_toZFSet, Ordinal.card_omega0]

end ZFSet
