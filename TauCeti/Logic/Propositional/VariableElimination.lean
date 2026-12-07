/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.NAry
public import TauCeti.Logic.Propositional.Resolution

/-!
# Davis–Putnam variable elimination

Eliminating `v` from a clausal formula retains its clauses independent of `v` and adds the
resolvents of pairs of clauses containing opposite polarities of `v`. Each premise of such a
pair contains only one polarity of `v`; a clause containing both polarities is already true.

The models of the resulting formula are exactly the assignments that can be made into models
of the original formula by setting `v` to a suitable truth value. Every resulting clause is
derivable by resolution, and the variable set shrinks whenever `v` occurs in the original
formula. These properties give the induction step for resolution completeness on finite
clause sets.

## References

* M. Davis and H. Putnam, *A computing procedure for quantification theory*, J. ACM **7**
  (1960), 201–215.
-/

public section

namespace TauCeti.Propositional

variable {V : Type*} [DecidableEq V] {F : CNF V} {C : Clause V} {v : V} {τ : V → Bool}

namespace CNF

/-- Eliminate `v` by keeping the clauses that omit it and adding the resolvents of clauses
that contain exactly one of its two polarities, paired at opposite polarities. -/
def eliminate (F : CNF V) (v : V) : CNF V :=
  F.filter (fun C ↦ v ∉ C.vars) ∪
    Finset.image₂ (fun C D ↦ resolve C D (v, true))
      (F.filter fun C ↦ (v, true) ∈ C ∧ (v, false) ∉ C)
      (F.filter fun D ↦ (v, false) ∈ D ∧ (v, true) ∉ D)

/-- A clause in the elimination is an original clause omitting `v` or a resolvent on `v`
whose two premises each contain exactly one polarity of `v`. -/
@[simp]
theorem mem_eliminate : C ∈ F.eliminate v ↔
    (C ∈ F ∧ v ∉ C.vars) ∨
      ∃ A ∈ F, (v, true) ∈ A ∧ (v, false) ∉ A ∧
        ∃ B ∈ F, (v, false) ∈ B ∧ (v, true) ∉ B ∧ resolve A B (v, true) = C := by
  simp [eliminate, Finset.mem_image₂, and_assoc]

/-- The eliminated variable does not occur in the output. -/
theorem notMem_vars_eliminate (F : CNF V) (v : V) : v ∉ (F.eliminate v).vars := by
  intro hv
  obtain ⟨C, hC, hvC⟩ := mem_vars.mp hv
  rcases mem_eliminate.mp hC with ⟨_, hn⟩ | ⟨A, _, _, hA, B, _, _, hB, rfl⟩
  · exact hn hvC
  · obtain ⟨b, hb⟩ := Clause.mem_vars.mp hvC
    cases b <;> simp [mem_resolve, hA, hB] at hb

/-- All surviving variables occur in the original formula and differ from `v`. -/
theorem vars_eliminate_subset_erase (F : CNF V) (v : V) :
    (F.eliminate v).vars ⊆ F.vars.erase v := by
  refine Finset.subset_erase.mpr ⟨?_, F.notMem_vars_eliminate v⟩
  intro w hw
  obtain ⟨C, hC, hwC⟩ := mem_vars.mp hw
  rcases mem_eliminate.mp hC with ⟨hCF, _⟩ | ⟨A, hA, _, _, B, hB, _, _, rfl⟩
  · exact subset_vars_of_mem hCF hwC
  · exact Finset.union_subset (subset_vars_of_mem hA) (subset_vars_of_mem hB)
      (vars_resolve_subset hwC)

/-- Eliminating a variable that occurs in the formula strictly decreases the number of
variables. -/
theorem card_vars_eliminate_lt (hv : v ∈ F.vars) : (F.eliminate v).vars.card < F.vars.card :=
  (Finset.card_le_card (F.vars_eliminate_subset_erase v)).trans_lt (Finset.card_erase_lt_of_mem hv)

/-- Each clause of the eliminated formula is derivable by resolution from the original formula. -/
theorem derivable_of_mem_eliminate (hC : C ∈ F.eliminate v) : Derivable (F : Set (Clause V)) C := by
  rcases mem_eliminate.mp hC with ⟨hCF, _⟩ | ⟨A, hA, hp, _, B, hB, hn, _, rfl⟩
  · exact .of_mem (Finset.mem_coe.mpr hCF)
  · exact .resolve (.of_mem (Finset.mem_coe.mpr hA)) (.of_mem (Finset.mem_coe.mpr hB)) hp
      (by simpa using hn)

end CNF

private theorem opposite_mem_of_not_satisfies_update {b : Bool} (hτ : Models τ (F.eliminate v))
    (hC : C ∈ F) (h : ¬Satisfies (Function.update τ v b) C) :
    (v, !b) ∈ C ∧ (v, b) ∉ C := by
  have hsame : (v, b) ∉ C := fun hb ↦ h (satisfies_of_mem hb (Function.update_self v b τ))
  have hv : v ∈ C.vars := by
    by_contra hn
    have hCe : C ∈ F.eliminate v := CNF.mem_eliminate.mpr (Or.inl ⟨hC, hn⟩)
    apply h
    exact (satisfies_congr fun w hw ↦ Function.update_of_ne (ne_of_mem_of_not_mem hw hn) b τ).mpr
      (hτ.satisfies hCe)
  obtain ⟨c, hc⟩ := Clause.mem_vars.mp hv
  have hne : c ≠ b := fun e ↦ hsame (e ▸ hc)
  exact ⟨Bool.eq_not_of_ne hne ▸ hc, hsame⟩

/-- A model of the elimination extends to a model of the original formula by choosing the
truth value of the eliminated variable. Conversely any such extension models the elimination. -/
theorem models_eliminate_iff :
    Models τ (F.eliminate v) ↔ ∃ b, Models (Function.update τ v b) F := by
  classical
  constructor
  · intro hτ
    by_contra h
    -- If both settings fail, the falsified clauses furnish opposite resolution premises.
    have hfalse : ¬Models (Function.update τ v false) F := fun hf ↦ h ⟨false, hf⟩
    have htrue : ¬Models (Function.update τ v true) F := fun ht ↦ h ⟨true, ht⟩
    simp only [models_iff, not_forall, Finset.mem_coe] at hfalse htrue
    obtain ⟨A, hAF, hA⟩ := hfalse
    obtain ⟨B, hBF, hB⟩ := htrue
    have hR : resolve A B (v, true) ∈ F.eliminate v := by
      obtain ⟨hp, hn⟩ := opposite_mem_of_not_satisfies_update hτ hAF hA
      obtain ⟨hn', hp'⟩ := opposite_mem_of_not_satisfies_update hτ hBF hB
      exact CNF.mem_eliminate.mpr (Or.inr ⟨A, hAF, hp, hn, B, hBF, hn', hp', rfl⟩)
    obtain ⟨l, hl, hval⟩ := satisfies_iff.mp (hτ.satisfies hR)
    have hne : l.1 ≠ v := by
      intro he
      exact F.notMem_vars_eliminate v
        (he ▸ CNF.subset_vars_of_mem hR (Clause.mem_vars_of_mem hl))
    rcases mem_resolve.mp hl with ⟨_, hlA⟩ | ⟨_, hlB⟩
    · exact hA (satisfies_of_mem hlA ((Function.update_of_ne hne false τ).trans hval))
    · exact hB (satisfies_of_mem hlB ((Function.update_of_ne hne true τ).trans hval))
  · rintro ⟨b, hb⟩
    have hmodels : Models (Function.update τ v b) (F.eliminate v) :=
      hb.of_forall_entails fun _ hC ↦ (CNF.derivable_of_mem_eliminate hC).entails
    refine (models_congr ?_).mp hmodels
    exact fun w hw ↦ Function.update_of_ne (ne_of_mem_of_not_mem hw (F.notMem_vars_eliminate v)) b τ

/-- Eliminating a variable preserves satisfiability. -/
@[simp]
theorem satisfiable_eliminate_iff :
    Satisfiable (F.eliminate v : Set (Clause V)) ↔ Satisfiable (F : Set (Clause V)) := by
  constructor
  · intro h
    obtain ⟨_, hτ⟩ := satisfiable_iff.mp h
    obtain ⟨_, hb⟩ := models_eliminate_iff.mp hτ
    exact hb.satisfiable
  · intro h
    obtain ⟨τ, hτ⟩ := satisfiable_iff.mp h
    exact ((models_eliminate_iff (τ := τ)).mpr
      ⟨τ v, by simpa only [Function.update_eq_self] using hτ⟩).satisfiable

end TauCeti.Propositional
