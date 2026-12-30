/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.ZFC.Reflection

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

open FirstOrder Language Ordinal ZFSet

namespace TauCeti.Examples.Reflection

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
  let φ : Language.set.Sentence :=
    ∃' ∀' ∼(Language.mem.boundedFormula₂ &0 &1)
  have hsat : ((α + 1).toZFSet) ⊨ φ := by
    simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
      BoundedFormula.realize_all, BoundedFormula.realize_not, BoundedFormula.realize_rel₂,
      ZFSet.relMap_mem_coe, Matrix.cons_val_zero, Matrix.cons_val_one, Term.realize_var,
      Function.comp_apply, Sum.elim_inr]
    refine ⟨⟨α.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.2 (lt_add_one α)⟩, fun y hy ↦ ?_⟩
    obtain ⟨β, hβ, hβeq⟩ := Ordinal.mem_toZFSet_iff.1 y.prop
    have hy' : α.toZFSet ∈ y.val := by
      simpa only [show (0 : Fin 2) = Fin.castSucc 0 from rfl,
        show (1 : Fin 2) = Fin.last 1 from rfl, show (0 : Fin 1) = Fin.last 0 from rfl,
        Fin.snoc_castSucc, Fin.snoc_last] using hy
    exact (Order.lt_succ_iff.1 hβ).not_gt
      (Ordinal.toZFSet_mem_toZFSet_iff.1 (by rwa [hβeq]))
  have hnot : ¬((⋃ γ : Ordinal.{u}, (γ.toZFSet : Set ZFSet.{u}) : ZFClass.{u}) ⊨ φ) := by
    simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
      BoundedFormula.realize_all, BoundedFormula.realize_not, BoundedFormula.realize_rel₂,
      ZFClass.relMap_mem, Matrix.cons_val_zero, Matrix.cons_val_one, Term.realize_var,
      Function.comp_apply, Sum.elim_inr, not_exists, not_forall, not_not]
    intro x
    obtain ⟨γ, hγ⟩ := Set.mem_iUnion.1 x.prop
    obtain ⟨β, -, hβeq⟩ := Ordinal.mem_toZFSet_iff.1 hγ
    refine ⟨⟨(β + 1).toZFSet,
      Set.mem_iUnion.2 ⟨(β + 1) + 1, Ordinal.toZFSet_mem_toZFSet_iff.2 (lt_add_one _)⟩⟩, ?_⟩
    simpa only [show (0 : Fin 2) = Fin.castSucc 0 from rfl,
      show (1 : Fin 2) = Fin.last 1 from rfl, show (0 : Fin 1) = Fin.last 0 from rfl,
      Fin.snoc_castSucc, Fin.snoc_last, ← hβeq] using
      Ordinal.toZFSet_mem_toZFSet_iff.2 (lt_add_one β)
  exact hnot ((f.map_sentence φ).1 hsat)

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
  let φ : Language.set.Sentence :=
    ∃' ∀' ∀' (Language.mem.boundedFormula₂ &2 &1 ⟹ Language.mem.boundedFormula₂ &2 &0)
  have hsat : (V_ (β + 1)) ⊨ φ := by
    simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_rel₂,
      ZFSet.relMap_mem_coe, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨⟨V_ β, vonNeumann_mem_vonNeumann_iff.2 (lt_add_one β)⟩, fun y z hz ↦ ?_⟩
    have hz' : z.val ∈ y.val := hz
    have hy : y.val ⊆ V_ β := mem_powerset.1 (by rw [← vonNeumann_add_one]; exact y.prop)
    exact hy hz'
  have hnot : ¬((⋃ a, (V_ (a + 1) : Set ZFSet.{u}) : ZFClass.{u}) ⊨ φ) := by
    simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_rel₂,
      ZFClass.relMap_mem, Matrix.cons_val_zero, Matrix.cons_val_one, not_exists, not_forall]
    intro x
    have hmem : ∀ z : ZFSet.{u}, z ∈ (⋃ a, (V_ (a + 1) : Set ZFSet.{u})) :=
      fun z ↦ Set.mem_iUnion.2 ⟨z.rank, mem_vonNeumann.2 (lt_add_one _)⟩
    exact ⟨⟨{x.val}, hmem _⟩, ⟨x.val, hmem _⟩, mem_singleton.2 rfl, mem_irrefl x.val⟩
  exact hnot ((f.map_sentence φ).1 hsat)

/-- Every level `V_ β` admitting an elementary embedding into `ZFSet` has `β` a limit ordinal
above `ω` and satisfies ZFC. -/
example {β : Ordinal.{u}} (f : (V_ β) ↪ₑ[Language.set] ZFSet.{u}) :
    Order.IsSuccLimit β ∧ ω < β ∧ (V_ β) ⊨ Theory.zfc :=
  ⟨isSuccLimit_of_vonNeumann_elementarilyEquivalent f.elementarilyEquivalent,
    omega0_lt_of_vonNeumann_elementarilyEquivalent f.elementarilyEquivalent,
    f.elementarilyEquivalent.symm.theory_model⟩

end TauCeti.Examples.Reflection
