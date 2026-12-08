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

Eliminating the variable `v` from a formula `F` in conjunctive normal form replaces the clauses of
`F` in which `v` occurs by all their resolvents on `v`. Precisely, `F.eliminate v` consists of

* the clauses of `F` in which `v` does not occur, and
* the resolvents `resolve C D (v, true)` of a clause `C ∈ F` containing `(v, true)` but not
  `(v, false)` with a clause `D ∈ F` containing `(v, false)` but not `(v, true)`.

Tautological clauses, which contain both literals of `v`, are dropped, and no resolvent mentions
`v`. The models of `F.eliminate v` are exactly the assignments that become models of `F` after
their value at `v` is changed suitably, so the elimination is equisatisfiable with `F` and has
one variable fewer. Each of its clauses is derivable from `F` by resolution. Iterating the
elimination over the variables of a finite formula is the classical route to the refutational
completeness of resolution: an unsatisfiable formula is reduced to one without variables that
contains the empty clause.

## Main definitions

* `TauCeti.Propositional.CNF.eliminate F v`: the elimination of the variable `v` from `F`.

## Main results

* `TauCeti.Propositional.models_eliminate_iff`: `τ` is a model of `F.eliminate v` if and only if
  `Function.update τ v b` is a model of `F` for some `b : Bool`.
* `TauCeti.Propositional.satisfiable_eliminate_iff`: `F` and `F.eliminate v` are
  equisatisfiable.
* `TauCeti.Propositional.CNF.vars_eliminate_subset`: the variables of `F.eliminate v` are
  variables of `F` other than `v`.
* `TauCeti.Propositional.CNF.derivable_of_mem_eliminate`: every clause of `F.eliminate v` is
  derivable from `F` by resolution.

## References

* M. Davis and H. Putnam, *A computing procedure for quantification theory*, J. ACM **7** (1960),
  201–215.
-/

public section

open Std.Sat (Literal)

namespace TauCeti.Propositional

variable {V : Type*} [DecidableEq V] {F : CNF V} {v : V} {τ : V → Bool} {C D E : Clause V}

namespace CNF

/-- The **Davis–Putnam elimination** of the variable `v` from `F`: the clauses of `F` in which
`v` does not occur, together with the resolvents on `(v, true)` of every clause of `F` containing
`(v, true)` but not `(v, false)` with every clause of `F` containing `(v, false)` but not
`(v, true)`. -/
def eliminate (F : CNF V) (v : V) : CNF V :=
  F.filter (v ∉ ·.vars) ∪
    Finset.image₂ (resolve · · (v, true)) (F.filter fun C ↦ (v, true) ∈ C ∧ (v, false) ∉ C)
      (F.filter fun D ↦ (v, false) ∈ D ∧ (v, true) ∉ D)

@[simp]
theorem mem_eliminate :
    D ∈ F.eliminate v ↔ D ∈ F ∧ v ∉ D.vars ∨
      ∃ C ∈ F, (v, true) ∈ C ∧ (v, false) ∉ C ∧
        ∃ E ∈ F, (v, false) ∈ E ∧ (v, true) ∉ E ∧ resolve C E (v, true) = D := by
  simp only [eliminate, Finset.mem_union, Finset.mem_filter, Finset.mem_image₂, and_assoc]

/-- The clauses of `F` in which `v` does not occur are clauses of `F.eliminate v`. -/
theorem mem_eliminate_of_notMem_vars (hD : D ∈ F) (hv : v ∉ D.vars) : D ∈ F.eliminate v :=
  mem_eliminate.2 (.inl ⟨hD, hv⟩)

/-- The resolvent on `(v, true)` of a clause of `F` containing `(v, true)` but not `(v, false)`
and a clause of `F` containing `(v, false)` but not `(v, true)` is a clause of
`F.eliminate v`. -/
theorem resolve_mem_eliminate (hC : C ∈ F) (hCt : (v, true) ∈ C) (hCf : (v, false) ∉ C)
    (hE : E ∈ F) (hEf : (v, false) ∈ E) (hEt : (v, true) ∉ E) :
    resolve C E (v, true) ∈ F.eliminate v :=
  mem_eliminate.2 (.inr ⟨C, hC, hCt, hCf, E, hE, hEf, hEt, rfl⟩)

end CNF

/-- The variable `v` occurs in no resolvent on `(v, true)` of a clause without `(v, false)` and a
clause without `(v, true)`. -/
private theorem notMem_vars_resolve (hCf : (v, false) ∉ C) (hEt : (v, true) ∉ E) :
    v ∉ (resolve C E (v, true)).vars := by
  rw [resolve_def, Clause.vars_union, Finset.mem_union, not_or]
  exact ⟨fun h ↦ hCf (Clause.fst_mem_vars_erase_iff.1 h),
    fun h ↦ hEt (by simpa using Clause.fst_mem_vars_erase_iff.1 h)⟩

namespace CNF

/-- Every clause of `F.eliminate v` is derivable from `F` by resolution. -/
theorem derivable_of_mem_eliminate (hD : D ∈ F.eliminate v) :
    Derivable (F : Set (Clause V)) D := by
  obtain ⟨hD, -⟩ | ⟨C, hC, hCt, -, E, hE, hEf, -, rfl⟩ := mem_eliminate.1 hD
  · exact .of_mem hD
  · exact (Derivable.of_mem hC).resolve (.of_mem hE) hCt (by simpa using hEf)

/-- The variable `v` occurs in no clause of `F.eliminate v`. -/
theorem notMem_vars_of_mem_eliminate (hD : D ∈ F.eliminate v) : v ∉ D.vars := by
  obtain ⟨-, hv⟩ | ⟨C, -, -, hCf, E, -, -, hEt, rfl⟩ := mem_eliminate.1 hD
  · exact hv
  · exact notMem_vars_resolve hCf hEt

/-- The variables of `F.eliminate v` are variables of `F` other than `v`. -/
theorem vars_eliminate_subset : (F.eliminate v).vars ⊆ F.vars.erase v := by
  intro w hw
  obtain ⟨D, hD, hwD⟩ := mem_vars.1 hw
  exact Finset.mem_erase.2 ⟨fun h ↦ notMem_vars_of_mem_eliminate hD (h ▸ hwD),
    (derivable_of_mem_eliminate hD).vars_subset hwD⟩

/-- The variable `v` does not occur in `F.eliminate v`. -/
theorem notMem_vars_eliminate : v ∉ (F.eliminate v).vars :=
  fun h ↦ Finset.notMem_erase v F.vars (vars_eliminate_subset h)

/-- Eliminating a variable of `F` decreases the number of variables. -/
theorem card_vars_eliminate_lt (hv : v ∈ F.vars) : (F.eliminate v).vars.card < F.vars.card :=
  (Finset.card_le_card vars_eliminate_subset).trans_lt (Finset.card_erase_lt_of_mem hv)

end CNF

/-- The models of `F.eliminate v` are the assignments that become models of `F` once their value
at `v` is suitably changed. -/
theorem models_eliminate_iff :
    Models τ (F.eliminate v) ↔ ∃ b, Models (Function.update τ v b) F := by
  refine ⟨fun h ↦ ?_, fun ⟨b, h⟩ ↦ models_iff.2 fun D hD ↦ ?_⟩
  · -- Clauses of `F` without `v` are clauses of the elimination, so they hold under any update.
    have hfree : ∀ b, ∀ C ∈ F, v ∉ C.vars → Satisfies (Function.update τ v b) C := fun b C hC hv ↦
      (satisfies_update_iff_of_notMem_vars hv).2 (h.satisfies (CNF.mem_eliminate_of_notMem_vars
        hC hv))
    by_cases hpos : ∀ C ∈ F, (v, true) ∈ C → (v, false) ∉ C → Satisfies τ (C.erase (v, true))
    · -- Every clause with the positive literal alone is satisfied without it: set `v` false.
      refine ⟨false, models_iff.2 fun C hC ↦ ?_⟩
      by_cases hf : (v, false) ∈ C
      · exact satisfies_of_mem hf (by simp)
      by_cases ht : (v, true) ∈ C
      · exact ((satisfies_update_iff_of_notMem_vars
          (mt Clause.fst_mem_vars_erase_iff.1 hf)).2 (hpos C hC ht hf)).mono
          (Finset.erase_subset _ _)
      · exact hfree false C hC (by simp [Clause.mem_vars, hf, ht])
    · -- Some clause `C₀` needs `(v, true)`; its resolvents force the negative clauses without
      -- `(v, false)`, so set `v` true.
      push Not at hpos
      obtain ⟨C₀, hC₀, ht₀, hf₀, hτ₀⟩ := hpos
      refine ⟨true, models_iff.2 fun C hC ↦ ?_⟩
      by_cases ht : (v, true) ∈ C
      · exact satisfies_of_mem ht (by simp)
      by_cases hf : (v, false) ∈ C
      · have hR := h.satisfies (CNF.resolve_mem_eliminate hC₀ ht₀ hf₀ hC hf ht)
        rw [resolve_def, satisfies_union, Literal.negate_mk, Bool.not_true] at hR
        exact ((satisfies_update_iff_of_notMem_vars
          (mt Clause.fst_mem_vars_erase_iff.1 (by simpa using ht))).2
          (hR.resolve_left hτ₀)).mono (Finset.erase_subset _ _)
      · exact hfree true C hC (by simp [Clause.mem_vars, hf, ht])
  · -- Every clause of the elimination is entailed by `F` and does not mention `v`.
    exact (satisfies_update_iff_of_notMem_vars (b := b)
      (CNF.notMem_vars_of_mem_eliminate hD)).1
      ((CNF.derivable_of_mem_eliminate hD).entails.satisfies h)

/-- Davis–Putnam elimination preserves satisfiability. -/
theorem satisfiable_eliminate_iff :
    Satisfiable (F.eliminate v : Set (Clause V)) ↔ Satisfiable (F : Set (Clause V)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨τ, hτ⟩ := satisfiable_iff.1 h
    obtain ⟨b, hb⟩ := models_eliminate_iff.1 hτ
    exact hb.satisfiable
  · obtain ⟨τ, hτ⟩ := satisfiable_iff.1 h
    exact (models_eliminate_iff (τ := τ).2 ⟨τ v, by rwa [Function.update_eq_self]⟩).satisfiable

end TauCeti.Propositional
