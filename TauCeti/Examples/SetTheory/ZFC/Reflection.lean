/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.ZFC.Reflection
import TauCeti.ModelTheory.SetTheory.VonNeumann

/-!
# Examples: reflection for cumulative hierarchies

* For the continuous hierarchy `W α = α.toZFSet` whose union is the class of all ordinals, `0` is
  not an elementary substructure (it is empty while the union is nonempty) and no successor ordinal
  `α + 1` is elementary (it has a largest element while the union does not).
* Continuity cannot be dropped: for `W α = V_ (α + 1)`, every level satisfies "some set includes
  every set" (witnessed by `V_ α`), which fails in the universe `ZFSet`, so no level is elementary.
* Every level `V_ β` admitting an elementary embedding into `ZFSet` has `β` a limit ordinal above
  `ω` and satisfies ZFC.
-/

public section

universe u

open FirstOrder Language Structure Ordinal ZFSet

namespace TauCeti.Examples.Reflection

/-- Sentence asserting the existence of a `∈`-maximal element. -/
private def hasMaxMemSentence : Language.set.Sentence :=
  ∃' ∀' ∼(Language.mem.boundedFormula₂ &0 &1)

private theorem realize_hasMaxMemSentence {M : Type*} [Language.set.Structure M] :
    M ⊨ hasMaxMemSentence ↔ ∃ x : M, ∀ y : M, ¬RelMap Language.mem ![x, y] := by
  simp [hasMaxMemSentence, Sentence.Realize, Formula.Realize,
    Matrix.empty_eq (default : Fin 0 → M)]

/-- Sentence asserting the existence of an element containing every element of every element. -/
private def hasTopSubsetSentence : Language.set.Sentence :=
  ∃' ∀' ((Language.mem.boundedFormula₂ &2 &0).allMem &1)

private theorem realize_hasTopSubsetSentence {M : Type*} [Language.set.Structure M] :
    M ⊨ hasTopSubsetSentence ↔
      ∃ x : M, ∀ y z : M, RelMap Language.mem ![z, y] → RelMap Language.mem ![z, x] := by
  simp [hasTopSubsetSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_allMem, Matrix.empty_eq (default : Fin 0 → M)]

/-- `0.toZFSet` is not an elementary substructure of the class of all ordinals: it is empty while
the class contains `0.toZFSet`. -/
theorem zero_not_elementary_ordUnion :
    ¬∃ f : ((0 : Ordinal.{u}).toZFSet) ↪ₑ[Language.set]
      (⋃ α : Ordinal.{u}, (α.toZFSet : Set ZFSet.{u}) : ZFClass.{u}),
      ∀ x, (f x : ZFSet.{u}) = x := by
  rintro ⟨f, -⟩
  have hne : Nonempty (⋃ α : Ordinal.{u}, (α.toZFSet : Set ZFSet.{u}) : ZFClass.{u}) :=
    ⟨⟨(0 : Ordinal.{u}).toZFSet,
      Set.mem_iUnion.2 ⟨1, Ordinal.toZFSet_mem_toZFSet_iff.2 zero_lt_one⟩⟩⟩
  have : Nonempty ((0 : Ordinal.{u}).toZFSet) := f.elementarilyEquivalent.nonempty_iff.2 hne
  obtain ⟨x, hx⟩ := ‹Nonempty ((0 : Ordinal.{u}).toZFSet)›
  exact notMem_empty x (Ordinal.toZFSet_zero ▸ hx)

/-- No successor ordinal `(α + 1).toZFSet` is an elementary substructure of the class of all
ordinals: the sentence asserting a `∈`-maximal element holds in `(α + 1).toZFSet` at `α.toZFSet`
and fails in the union. -/
theorem add_one_not_elementary_ordUnion (α : Ordinal.{u}) :
    ¬∃ f : ((α + 1).toZFSet) ↪ₑ[Language.set]
      (⋃ γ : Ordinal.{u}, (γ.toZFSet : Set ZFSet.{u}) : ZFClass.{u}),
      ∀ x, (f x : ZFSet.{u}) = x := by
  rintro ⟨f, -⟩
  have hsat : ((α + 1).toZFSet) ⊨ hasMaxMemSentence := by
    rw [realize_hasMaxMemSentence]
    refine ⟨⟨α.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.2 (lt_add_one α)⟩, fun y hy ↦ ?_⟩
    simp only [ZFSet.relMap_mem_coe, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hy
    obtain ⟨β, hβ, hβeq⟩ := Ordinal.mem_toZFSet_iff.1 y.prop
    exact (Order.lt_succ_iff.1 hβ).not_gt
      (Ordinal.toZFSet_mem_toZFSet_iff.1 (by rwa [hβeq]))
  have hnot :
      ¬((⋃ γ : Ordinal.{u}, (γ.toZFSet : Set ZFSet.{u}) : ZFClass.{u}) ⊨ hasMaxMemSentence) := by
    rw [realize_hasMaxMemSentence]
    rintro ⟨x, hx⟩
    obtain ⟨γ, hγ⟩ := Set.mem_iUnion.1 x.prop
    refine hx ⟨γ.toZFSet,
      Set.mem_iUnion.2 ⟨γ + 1, Ordinal.toZFSet_mem_toZFSet_iff.2 (lt_add_one γ)⟩⟩ ?_
    simpa only [ZFClass.relMap_mem, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, SetLike.mem_coe] using hγ
  exact hnot ((f.map_sentence hasMaxMemSentence).1 hsat)

/-- For the discontinuous family `W α = V_ (α + 1)`, no level is elementary in its union (which is
the entire universe `ZFSet`): each `V_ (β + 1)` satisfies "some set includes every set", witnessed
by `V_ β`, which fails in `ZFSet`. -/
theorem setOf_elementary_vonNeumann_add_one_eq_empty :
    {β : Ordinal.{u} |
      ∃ f : (V_ (β + 1)) ↪ₑ[Language.set] (⋃ a, (V_ (a + 1) : Set ZFSet.{u}) : ZFClass.{u}),
        ∀ x, (f x : ZFSet.{u}) = x} = ∅ := by
  ext β
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨f, -⟩
  have hsat : (V_ (β + 1)) ⊨ hasTopSubsetSentence := by
    rw [realize_hasTopSubsetSentence]
    refine ⟨⟨V_ β, vonNeumann_mem_vonNeumann_iff.2 (lt_add_one β)⟩, fun y z hz ↦ ?_⟩
    simp only [ZFSet.relMap_mem_coe, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hz ⊢
    exact mem_powerset.1 (by rw [← vonNeumann_add_one]; exact y.prop) hz
  have hnot :
      ¬((⋃ a, (V_ (a + 1) : Set ZFSet.{u}) : ZFClass.{u}) ⊨ hasTopSubsetSentence) := by
    rw [realize_hasTopSubsetSentence]
    rintro ⟨x, hx⟩
    have hmem : ∀ z : ZFSet.{u}, z ∈ (⋃ a, (V_ (a + 1) : Set ZFSet.{u})) :=
      fun z ↦ Set.mem_iUnion.2 ⟨z.rank, mem_vonNeumann_succ z⟩
    have h := hx ⟨{x.val}, hmem _⟩ ⟨x.val, hmem _⟩
    simp only [ZFClass.relMap_mem, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h
    exact mem_irrefl x.val (h (mem_singleton.2 rfl))
  exact hnot ((f.map_sentence hasTopSubsetSentence).1 hsat)

/-- Every level `V_ β` admitting an elementary embedding into `ZFSet` has `β` a limit ordinal
above `ω` and satisfies ZFC. -/
example {β : Ordinal.{u}} (f : (V_ β) ↪ₑ[Language.set] ZFSet.{u}) :
    Order.IsSuccLimit β ∧ ω < β ∧ (V_ β) ⊨ Theory.zfc := by
  have h : (V_ β) ⊨ Theory.zfc := f.elementarilyEquivalent.symm.theory_model
  have hω : ω < β := omega0_lt_of_vonNeumann_realize_infinity
    (Theory.realize_sentence_of_mem Theory.zf (by simp))
  exact ⟨isSuccLimit_of_vonNeumann_realize_pairing (Ordinal.omega0_pos.trans hω).ne'
    (Theory.realize_sentence_of_mem Theory.zf (by simp)), hω, h⟩

end TauCeti.Examples.Reflection
