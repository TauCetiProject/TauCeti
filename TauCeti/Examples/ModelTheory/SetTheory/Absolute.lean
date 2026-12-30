/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Cardinal

/-!
# Examples: non-absoluteness of power set and countability

The `Π₁` formula `FirstOrder.Language.set.powersetFormula` and the `Σ₁` formula
`FirstOrder.Language.set.isCountableFormula` are not absolute for transitive classes:

* In any countable transitive class `C` containing `ω` and the set `y` of subsets of `ω` lying in
  `C`, the formula `powersetFormula` holds of `(ω, y)` while `y ≠ ZFSet.powerset ω`. The proof of
  `powersetFormula_example` witnesses this with `C = (ω + 2).toZFSet` and `y = (ω + 1).toZFSet`.
* `isCountableFormula` holds of `ℵ₁.ord` in no transitive class. For any ordinal `a`, it fails at
  `a.toZFSet` in the transitive class `(a + 1).toZFSet`, while holding in the universe of sets
  whenever `a` is countable.
-/

public section

universe u

namespace TauCeti.AbsoluteExample

open Cardinal FirstOrder Language Ordinal
open scoped Ordinal

/-- In a countable transitive class `C` containing `ω` and the set `y` of subsets of `ω` lying in
`C`, the formula `powersetFormula` holds of `(ω, y)`, while `y ≠ ZFSet.powerset ω`. -/
theorem realize_powersetFormula_and_ne {C : ZFClass.{u}} (hC : C.IsTransitive)
    (hCc : C.Countable) (hω : ZFSet.omega ∈ C) {y : ZFSet.{u}} (hy : y ∈ C)
    (hy_eq : (y : Set ZFSet.{u}) = (ZFSet.powerset ZFSet.omega : Set ZFSet.{u}) ∩ C) :
    set.powersetFormula.Realize ![(⟨ZFSet.omega, hω⟩ : C), ⟨y, hy⟩] ∧
      y ≠ ZFSet.powerset ZFSet.omega := by
  refine ⟨(hC.realize_powersetFormula _).2 hy_eq, fun heq ↦ ?_⟩
  have hle : ZFSet.card y ≤ ℵ₀ :=
    ZFSet.countable_coe_iff_card_le_aleph0.1 (hCc.mono (hC.coe_subset hy))
  have hcard : ZFSet.card (ZFSet.powerset ZFSet.omega.{u}) = 2 ^ ℵ₀ := by
    rw [ZFSet.card_powerset, ← Ordinal.toZFSet_omega0, Ordinal.card_toZFSet, Ordinal.card_omega0]
  rw [heq, hcard] at hle
  exact (Cardinal.cantor ℵ₀).not_ge hle

/-- There exists a countable transitive class `C` containing `ω` and a set `y ∈ C` satisfying
`powersetFormula` at `ω` with `y ≠ ZFSet.powerset ω` (witnessed by `C = (ω + 2).toZFSet` and
`y = (ω + 1).toZFSet`). -/
theorem powersetFormula_example :
    ∃ (C : ZFClass.{u}) (_ : C.IsTransitive) (hω : ZFSet.omega ∈ C) (y : ZFSet.{u}) (hy : y ∈ C),
      C.Countable ∧ set.powersetFormula.Realize ![(⟨ZFSet.omega, hω⟩ : C), ⟨y, hy⟩] ∧
        y ≠ ZFSet.powerset ZFSet.omega := by
  set C : ZFClass.{u} := ((ω + 2 : Ordinal.{u}).toZFSet : Set ZFSet.{u})
  have hC : C.IsTransitive := ZFClass.isTransitive_coe.2 (ZFSet.isOrdinal_toZFSet _).isTransitive
  have hω : ZFSet.omega.{u} ∈ C := by
    rw [SetLike.mem_coe, ← Ordinal.toZFSet_omega0, Ordinal.toZFSet_mem_toZFSet_iff]
    exact lt_add_of_pos_right ω (by simp : (0 : Ordinal.{u}) < 2)
  have hy : (ω + 1 : Ordinal.{u}).toZFSet ∈ C := by
    rw [SetLike.mem_coe, Ordinal.toZFSet_mem_toZFSet_iff]
    exact (add_lt_add_iff_left ω).2 (by simp)
  have hCc : C.Countable := by
    dsimp only [C]
    rw [ZFSet.countable_coe_iff_card_le_aleph0, Ordinal.card_toZFSet, Ordinal.card_add,
      Ordinal.card_omega0, Ordinal.card_ofNat, Cardinal.add_eq_left le_rfl (by simp)]
  have hy_eq : ((ω + 1 : Ordinal.{u}).toZFSet : Set ZFSet.{u}) =
      (ZFSet.powerset ZFSet.omega.{u} : Set ZFSet.{u}) ∩ C := by
    ext z
    simp only [SetLike.mem_coe, Set.mem_inter_iff, ZFSet.mem_powerset, C]
    constructor
    · intro hz
      refine ⟨?_, Ordinal.toZFSet_subset_toZFSet_iff.2
        ((add_le_add_iff_left ω).2 (by simp)) hz⟩
      obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hz
      rw [← Ordinal.toZFSet_omega0, Ordinal.toZFSet_subset_toZFSet_iff]
      exact Order.le_of_lt_succ (by rwa [Order.succ_eq_add_one])
    · rintro ⟨hsub, hz⟩
      obtain ⟨a, _, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hz
      rw [← Ordinal.toZFSet_omega0, Ordinal.toZFSet_subset_toZFSet_iff] at hsub
      exact Ordinal.toZFSet_mem_toZFSet_iff.2 (lt_of_le_of_lt hsub (lt_add_one ω))
  obtain ⟨hreal, hne⟩ := realize_powersetFormula_and_ne hC hCc hω hy hy_eq
  exact ⟨C, hC, hω, (ω + 1 : Ordinal.{u}).toZFSet, hy, hCc, hreal, hne⟩

/-- The formula `isCountableFormula` holds of `ℵ₁.ord` in no transitive class. -/
theorem not_realize_isCountableFormula_aleph_one {C : ZFClass.{u}} (hC : C.IsTransitive)
    (h : (Cardinal.aleph 1).ord.toZFSet ∈ C) :
    ¬set.isCountableFormula.Realize ![(⟨(Cardinal.aleph 1).ord.toZFSet, h⟩ : C)] := by
  intro hr
  obtain ⟨-, f, -, hf⟩ := (hC.realize_isCountableFormula _).1 hr
  have hle := hf.card_le
  simp only [Matrix.cons_val_zero, Ordinal.card_toZFSet, Cardinal.card_ord,
    ← Ordinal.toZFSet_omega0, Ordinal.card_omega0] at hle
  exact Cardinal.aleph0_lt_aleph_one.not_ge hle

/-- In the universe of sets, `isCountableFormula` holds of every countable ordinal. -/
theorem realize_isCountableFormula_univ_of_countable {a : Ordinal.{u}} (ha : a.card ≤ ℵ₀) :
    set.isCountableFormula.Realize ![a.toZFSet] := by
  rw [ZFSet.realize_isCountableFormula, Matrix.cons_val_zero,
    ZFSet.countable_coe_iff_card_le_aleph0, Ordinal.card_toZFSet]
  exact ha

/-- For any ordinal `a`, the formula `isCountableFormula` fails at `a.toZFSet` in the transitive
class `(a + 1).toZFSet`. -/
theorem not_realize_isCountableFormula_toZFSet_add_one (a : Ordinal.{u}) :
    let C : ZFClass.{u} := ((a + 1).toZFSet : Set ZFSet.{u})
    have hmem : a.toZFSet ∈ C := by
      rw [SetLike.mem_coe, Ordinal.toZFSet_mem_toZFSet_iff]
      exact Order.lt_succ a
    ¬set.isCountableFormula.Realize ![(⟨a.toZFSet, hmem⟩ : C)] := by
  intro C hmem hr
  have hC : C.IsTransitive := ZFClass.isTransitive_coe.2 (ZFSet.isOrdinal_toZFSet _).isTransitive
  obtain ⟨hω, f, hfC, hf⟩ := (hC.realize_isCountableFormula _).1 hr
  have ha : ω ≤ a := by
    rw [SetLike.mem_coe, ← Ordinal.toZFSet_omega0, Ordinal.toZFSet_mem_toZFSet_iff] at hω
    exact Order.le_of_lt_succ (by rwa [Order.succ_eq_add_one])
  have h0a : (∅ : ZFSet.{u}) ∈ a.toZFSet := by
    rw [← Ordinal.toZFSet_zero, Ordinal.toZFSet_mem_toZFSet_iff]
    exact lt_of_lt_of_le (pos_iff_ne_zero.2 Ordinal.omega0_ne_zero) ha
  obtain ⟨y, -, h0y⟩ := hf.isFunc.exists_mem h0a
  have hfp : (ZFSet.pair ∅ y).IsOrdinal :=
    ((ZFSet.isOrdinal_toZFSet (a + 1)).mem hfC).mem h0y
  exact ZFSet.not_isOrdinal_pair ∅ y hfp

end TauCeti.AbsoluteExample
