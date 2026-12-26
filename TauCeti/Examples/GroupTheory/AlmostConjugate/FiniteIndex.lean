/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.AlmostConjugate.FiniteIndex
import Mathlib.Data.ZMod.QuotientGroup

/-!
# Testing almost conjugacy on integer lattices

We write each copy of the integers multiplicatively. In the plane the two coordinate parity
conditions have the same index, but translation by `(1, 0)` distinguishes them.
-/

public section

namespace TauCeti.Examples

open Subgroup Multiplicative MulAction QuotientGroup

/-- The even integers agree with themselves both before and after reduction modulo four. -/
theorem almostConjugate_evenIntegers_mod_four :
    let H := AddSubgroup.toSubgroup (AddSubgroup.zmultiples (2 : ℤ))
    let N := AddSubgroup.toSubgroup (AddSubgroup.zmultiples (4 : ℤ))
    H.AlmostConjugateOfFiniteIndex H ∧ (H.map (mk' N)).AlmostConjugate (H.map (mk' N)) := by
  intro H N
  have hi : N.index = 4 := (AddSubgroup.index_toSubgroup _).trans (Int.index_zmultiples 4)
  have : N.FiniteIndex := ⟨by rw [hi]; decide⟩
  have h : N ≤ H := by
    intro x hx
    rw [mem_toSubgroup, Int.mem_zmultiples_iff] at hx ⊢
    exact dvd_trans (by decide : (2 : ℤ) ∣ 4) hx
  have : H.FiniteIndex := finiteIndex_of_le h
  have e := AlmostConjugateOfFiniteIndex.refl H
  exact ⟨e, (almostConjugateOfFiniteIndex_iff_almostConjugate_map (le_inf h h)).mp e⟩

/-- Translation by `(1, 0)` fixes zero cosets of `2ℤ × ℤ` and both cosets of `ℤ × 2ℤ`.
The two lattices fail the test both in the plane and modulo `2ℤ × 2ℤ`. -/
theorem not_almostConjugate_coordinate_parities :
    let E := AddSubgroup.toSubgroup (AddSubgroup.zmultiples (2 : ℤ))
    let H := E.prod (⊤ : Subgroup (Multiplicative ℤ))
    let K := (⊤ : Subgroup (Multiplicative ℤ)).prod E
    let N := E.prod E
    let g := (ofAdd (1 : ℤ), ofAdd (0 : ℤ))
    Nat.card (fixedBy ((Multiplicative ℤ × Multiplicative ℤ) ⧸ H) g) = 0 ∧
      Nat.card (fixedBy ((Multiplicative ℤ × Multiplicative ℤ) ⧸ K) g) = 2 ∧
      ¬ H.AlmostConjugateOfFiniteIndex K ∧
      ¬ (H.map (mk' N)).AlmostConjugate (K.map (mk' N)) := by
  intro E H K N g
  have hi : E.index = 2 := (AddSubgroup.index_toSubgroup _).trans (Int.index_zmultiples 2)
  have : E.FiniteIndex := ⟨by rw [hi]; decide⟩
  have hH : g ∉ H := by
    intro hg
    have hg₁ : ofAdd (1 : ℤ) ∈ E := (mem_prod.mp hg).1
    rw [mem_toSubgroup, Int.mem_zmultiples_iff, toAdd_ofAdd] at hg₁
    exact (by decide : ¬ (2 : ℤ) ∣ 1) hg₁
  have hK : g ∈ K := by
    refine mem_prod.mpr ⟨mem_top _, ?_⟩
    change ofAdd (0 : ℤ) ∈ E
    rw [ofAdd_zero]
    exact E.one_mem
  have zero : Nat.card (fixedBy ((Multiplicative ℤ × Multiplicative ℤ) ⧸ H) g) = 0 := by
    have he : fixedBy ((Multiplicative ℤ × Multiplicative ℤ) ⧸ H) g = ∅ := by
      ext x
      simp only [mem_fixedBy, smul_eq_mk_mul, mul_eq_right, eq_one_iff, hH, Set.notMem_empty]
    simp [he]
  have two : Nat.card (fixedBy ((Multiplicative ℤ × Multiplicative ℤ) ⧸ K) g) = 2 := by
    have hu : fixedBy ((Multiplicative ℤ × Multiplicative ℤ) ⧸ K) g = Set.univ :=
      Set.eq_univ_of_forall (smul_quotient_eq_self_of_mem hK)
    rw [hu, Nat.card_univ, ← index_eq_card, index_prod, index_top, one_mul, hi]
  have ne : ¬ H.AlmostConjugateOfFiniteIndex K := fun h ↦
    absurd (zero.symm.trans ((h.natCard_fixedBy_eq g).trans two)) (by decide)
  have hN : N ≤ H ⊓ K := le_inf (prod_mono le_rfl le_top) (prod_mono le_top le_rfl)
  exact ⟨zero, two, ne, mt (almostConjugateOfFiniteIndex_iff_almostConjugate_map hN).mpr ne⟩

/-- For a finite group, testing modulo the trivial subgroup gives precisely the original
Gassmann relation. -/
theorem almostConjugate_map_bot_iff {G : Type*} [Group G] [Finite G] (H K : Subgroup G) :
    let q := mk' (⊥ : Subgroup G)
    (H.AlmostConjugateOfFiniteIndex K ↔ (H.map q).AlmostConjugate (K.map q)) ∧
      ((H.map q).AlmostConjugate (K.map q) ↔ H.AlmostConjugate K) := by
  have e := almostConjugateOfFiniteIndex_iff_almostConjugate_map
    (bot_le : (⊥ : Subgroup G) ≤ H ⊓ K)
  exact ⟨e, e.symm.trans almostConjugateOfFiniteIndex_iff_almostConjugate⟩

end TauCeti.Examples
