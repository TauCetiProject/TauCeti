/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.Logic.Propositional.Formula
public import TauCeti.Logic.Propositional.Clause
public import Mathlib.Data.Finset.Sups

/-!
# Distributive translation of propositional formulas to clauses

The translation retains the original variable type and handles both polarities, including
the empty conjunction and the empty clause. This is the translation specified in
PropositionalSatisfiability, Layer 2.2; its output need not have polynomial size.
-/

public section

open scoped FinsetFamily SetFamily

namespace TauCeti.Propositional

variable {V : Type*} [DecidableEq V]

/-- Models of distributed disjunction are exactly models of either input. -/
theorem models_sups_iff (τ : V → Bool) (F G : Set (Clause V)) :
    Models τ (F ⊻ G) ↔ Models τ F ∨ Models τ G := by
  classical
  have hmem : Models τ (F ⊻ G) ↔
      ∀ C ∈ F, ∀ D ∈ G, Satisfies τ C ∨ Satisfies τ D := by
    suffices (∀ C D, C ∈ F → D ∈ G → Satisfies τ C ∨ Satisfies τ D) ↔
        (∀ C ∈ F, ∀ D ∈ G, Satisfies τ C ∨ Satisfies τ D) by
      simpa [models_iff, satisfies_union] using this
    constructor
    · intro h C hC D hD
      exact h C D hC hD
    · intro h C D hC hD
      exact h C hC D hD
  rw [hmem]
  constructor
  · intro h
    by_cases hF : Models τ F
    · exact Or.inl hF
    · right
      simp only [models_iff, not_forall] at hF
      obtain ⟨C, hC, hnot⟩ := hF
      refine models_iff.mpr ?_
      intro D hD
      exact (h C hC D hD).resolve_left hnot
  · rintro (hF | hG) C hC D hD
    · exact Or.inl (hF.satisfies hC)
    · exact Or.inr (hG.satisfies hD)

namespace PropForm

/-- Translate a formula at polarity `b` to clauses over its original variables. -/
def toCNF : Bool → PropForm V → CNF V
  | b, var v => {{(v, b)}}
  | true, tru => ∅
  | false, tru => {∅}
  | true, fls => {∅}
  | false, fls => ∅
  | b, neg φ => φ.toCNF (!b)
  | true, and φ ψ => φ.toCNF true ∪ ψ.toCNF true
  | false, and φ ψ => φ.toCNF false ⊻ ψ.toCNF false
  | true, or φ ψ => φ.toCNF true ⊻ ψ.toCNF true
  | false, or φ ψ => φ.toCNF false ∪ ψ.toCNF false

/-- A variable translates to the unit clause of the requested polarity. -/
@[simp]
theorem toCNF_var (v : V) (b : Bool) : (var v).toCNF b = {{(v, b)}} := by
  simp only [toCNF]

/-- Truth at positive polarity contributes no clauses. -/
@[simp]
theorem toCNF_tru_true : (tru : PropForm V).toCNF true = ∅ := by
  simp only [toCNF]

/-- Truth at negative polarity contributes the empty clause. -/
@[simp]
theorem toCNF_tru_false : (tru : PropForm V).toCNF false = {∅} := by
  simp only [toCNF]

/-- Falsehood at positive polarity contributes the empty clause. -/
@[simp]
theorem toCNF_fls_true : (fls : PropForm V).toCNF true = {∅} := by
  simp only [toCNF]

/-- Falsehood at negative polarity contributes no clauses. -/
@[simp]
theorem toCNF_fls_false : (fls : PropForm V).toCNF false = ∅ := by
  simp only [toCNF]

/-- Negation reverses the requested polarity. -/
@[simp]
theorem toCNF_neg (φ : PropForm V) (b : Bool) : (neg φ).toCNF b = φ.toCNF (!b) := by
  cases b <;> rfl

/-- Conjunction at positive polarity unites the two clause sets. -/
@[simp]
theorem toCNF_and_true (φ ψ : PropForm V) :
    (and φ ψ).toCNF true = φ.toCNF true ∪ ψ.toCNF true := by
  simp only [toCNF]

/-- Conjunction at negative polarity distributes the disjunction of the translations. -/
@[simp]
theorem toCNF_and_false (φ ψ : PropForm V) :
    (and φ ψ).toCNF false = φ.toCNF false ⊻ ψ.toCNF false := by
  simp only [toCNF]

/-- Disjunction at positive polarity distributes the disjunction of the translations. -/
@[simp]
theorem toCNF_or_true (φ ψ : PropForm V) :
    (or φ ψ).toCNF true = φ.toCNF true ⊻ ψ.toCNF true := by
  simp only [toCNF]

/-- Disjunction at negative polarity unites the two clause sets. -/
@[simp]
theorem toCNF_or_false (φ ψ : PropForm V) :
    (or φ ψ).toCNF false = φ.toCNF false ∪ ψ.toCNF false := by
  simp only [toCNF]

/-- The clauses at polarity `b` describe exactly assignments where the formula has value `b`. -/
theorem models_toCNF (τ : V → Bool) (b : Bool) (φ : PropForm V) :
    Models τ (φ.toCNF b) ↔ φ.eval τ = b := by
  induction φ generalizing b with
  | var v => simp
  | tru => cases b <;> simp
  | fls => cases b <;> simp
  | neg φ ih =>
    cases b <;> simp [ih]
  | and φ ψ ihφ ihψ =>
    cases b with
    | false =>
      cases hφ : φ.eval τ <;> cases hψ : ψ.eval τ <;>
        simp [models_sups_iff, ihφ, ihψ, hφ, hψ]
    | true => simp [models_union, ihφ, ihψ]
  | or φ ψ ihφ ihψ =>
    cases b with
    | false => simp [models_union, ihφ, ihψ]
    | true => simp [models_sups_iff, ihφ, ihψ]

/-- The distributive clausal translation preserves satisfiability. -/
theorem satisfiable_toCNF_iff (φ : PropForm V) :
    TauCeti.Propositional.Satisfiable (φ.toCNF true : Set (Clause V)) ↔ φ.Satisfiable := by
  simp only [TauCeti.Propositional.satisfiable_iff, PropForm.satisfiable_iff, models_toCNF]

end PropForm

end TauCeti.Propositional
