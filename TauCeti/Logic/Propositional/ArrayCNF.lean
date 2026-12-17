/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import TauCeti.Logic.Propositional.Clause

/-!
# Array formulas and their finite-set semantics

`TauCeti.Propositional.ArrayCNF V` stores a formula in conjunctive normal form as an array of
clauses, each an array of literals, so that the order and multiplicity of both clauses and literals
are data. It follows the array representation of the SAT library of Lean core, which Tau Ceti does
not depend on, and supports only the operations used here: building a clause from a list of
literals, membership, evaluation under an assignment, satisfaction and unsatisfiability.

The conversion to the finite-set representation `TauCeti.Propositional.CNF V` forgets order and
multiplicity. It preserves exactly the satisfying assignments. Every finite-set formula is the
image of some array formula, including formulas containing the empty clause.

## Main definitions

* `TauCeti.Propositional.ArrayCNF.Clause V`, `TauCeti.Propositional.ArrayCNF V`: clauses stored as
  arrays of literals and formulas stored as arrays of clauses.
* `TauCeti.Propositional.ArrayCNF.Clause.Sat`, `TauCeti.Propositional.ArrayCNF.Sat`,
  `TauCeti.Propositional.ArrayCNF.Unsat`: satisfaction by an assignment, defined by evaluation.
* `TauCeti.Propositional.Clause.ofArray`, `TauCeti.Propositional.CNF.ofArray`: the conversions to
  finite sets.

## Main results

* `TauCeti.Propositional.sat_iff_models_ofArray`: an assignment satisfies an array formula exactly
  when it is a model of the converted formula.
* `TauCeti.Propositional.unsat_iff_not_satisfiable_ofArray`: unsatisfiability is preserved and
  reflected.
* `TauCeti.Propositional.CNF.ofArray_surjective`: every finite-set formula is represented.
-/

public section

namespace TauCeti.Propositional

/-- A clause stored as an array of literals; the order and repetitions of its literals are part
of the data. -/
structure ArrayCNF.Clause (V : Type*) where
  /-- The literals of the clause, in order and with repetitions. -/
  toArray : Array (Literal V)

/-- A formula in conjunctive normal form stored as an array of clauses; the order and repetitions
of its clauses are part of the data. -/
structure ArrayCNF (V : Type*) where
  /-- The clauses of the formula, in order and with repetitions. -/
  clauses : Array (ArrayCNF.Clause V)

namespace ArrayCNF

variable {V : Type*}

namespace Clause

/-- The literals of a clause, as a list. -/
def literals (c : ArrayCNF.Clause V) : List (Literal V) := c.toArray.toList

/-- The clause whose literals are the given list. -/
def ofLiterals (L : List (Literal V)) : ArrayCNF.Clause V := ⟨L.toArray⟩

@[simp]
theorem literals_ofLiterals {L : List (Literal V)} : (ofLiterals L).literals = L := by
  simp [literals, ofLiterals]

instance : Membership (Literal V) (ArrayCNF.Clause V) where
  mem c l := l ∈ c.literals

theorem mem_literals_iff {c : ArrayCNF.Clause V} {l : Literal V} : l ∈ c.literals ↔ l ∈ c :=
  Iff.rfl

/-- Evaluation of a clause under the assignment `τ`: whether some literal is true under `τ`. -/
def eval (τ : V → Bool) (c : ArrayCNF.Clause V) : Bool := c.literals.any fun l ↦ τ l.1 == l.2

/-- The assignment `τ` satisfies the clause `c` when `c` evaluates to `true` under `τ`. -/
def Sat (τ : V → Bool) (c : ArrayCNF.Clause V) : Prop := eval τ c = true

theorem sat_iff_exists_mem_eq {τ : V → Bool} {c : ArrayCNF.Clause V} :
    Sat τ c ↔ ∃ l ∈ c, τ l.1 = l.2 := by
  simp [Sat, eval, ← mem_literals_iff]

end Clause

instance : Membership (ArrayCNF.Clause V) (ArrayCNF V) where
  mem f c := c ∈ f.clauses

theorem mem_clauses_iff {f : ArrayCNF V} {c : ArrayCNF.Clause V} : c ∈ f.clauses ↔ c ∈ f :=
  Iff.rfl

/-- Evaluation of a formula under the assignment `τ`: whether every clause evaluates to
`true`. -/
def eval (τ : V → Bool) (f : ArrayCNF V) : Bool := f.clauses.all fun c ↦ c.eval τ

/-- The assignment `τ` satisfies the formula `f` when `f` evaluates to `true` under `τ`. -/
def Sat (τ : V → Bool) (f : ArrayCNF V) : Prop := eval τ f = true

/-- A formula is unsatisfiable when it evaluates to `false` under every assignment. -/
def Unsat (f : ArrayCNF V) : Prop := ∀ τ, eval τ f = false

theorem sat_iff_all_mem_sat {τ : V → Bool} {f : ArrayCNF V} :
    Sat τ f ↔ ∀ c ∈ f, Clause.Sat τ c := by
  simp only [Sat, eval, Array.all_eq_true_iff_forall_mem]
  rfl

theorem unsat_iff_not_sat {f : ArrayCNF V} : Unsat f ↔ ∀ τ, ¬Sat τ f := by
  simp [Unsat, Sat]

end ArrayCNF

variable {V : Type*} [DecidableEq V]

/-- Forget order and repetitions in the literals of an array clause. -/
def Clause.ofArray (c : ArrayCNF.Clause V) : Clause V := c.literals.toFinset

/-- Conversion preserves literal membership. -/
@[simp]
theorem Clause.mem_ofArray {l : Literal V} {c : ArrayCNF.Clause V} :
    l ∈ Clause.ofArray c ↔ l ∈ c := by
  rw [Clause.ofArray, List.mem_toFinset, ArrayCNF.Clause.mem_literals_iff]

/-- A clause has the same satisfying assignments after conversion. -/
theorem sat_iff_satisfies_ofArray {τ : V → Bool} {c : ArrayCNF.Clause V} :
    ArrayCNF.Clause.Sat τ c ↔ Satisfies τ (Clause.ofArray c) := by
  simp only [ArrayCNF.Clause.sat_iff_exists_mem_eq, satisfies_iff, Clause.mem_ofArray]

/-- Convert an array formula to a finite set of finite sets of literals. -/
def CNF.ofArray (f : ArrayCNF V) : CNF V :=
  cnfOfLists (f.clauses.toList.map ArrayCNF.Clause.literals)

/-- The converted formula contains exactly the images of its input clauses. -/
@[simp]
theorem CNF.mem_ofArray {C : Clause V} {f : ArrayCNF V} :
    C ∈ CNF.ofArray f ↔ ∃ c ∈ f, Clause.ofArray c = C := by
  simp [CNF.ofArray, mem_cnfOfLists_iff, Clause.ofArray, ← ArrayCNF.mem_clauses_iff]

/-- Satisfaction of an array formula agrees with the finite-set model predicate. -/
theorem sat_iff_models_ofArray {τ : V → Bool} {f : ArrayCNF V} :
    ArrayCNF.Sat τ f ↔ Models τ (CNF.ofArray f) := by
  simp [ArrayCNF.sat_iff_all_mem_sat, models_iff, sat_iff_satisfies_ofArray]

/-- Unsatisfiability of an array formula agrees with absence of a finite-set model. -/
theorem unsat_iff_not_satisfiable_ofArray {f : ArrayCNF V} :
    ArrayCNF.Unsat f ↔ ¬Satisfiable (CNF.ofArray f : Set (Clause V)) := by
  simp only [ArrayCNF.unsat_iff_not_sat, sat_iff_models_ofArray, satisfiable_iff, not_exists]

/-- Every finite set of literals is represented by an array clause. -/
theorem Clause.ofArray_surjective : Function.Surjective (Clause.ofArray (V := V)) := by
  intro C
  exact ⟨.ofLiterals C.toList, by simp [Clause.ofArray, ArrayCNF.Clause.literals_ofLiterals]⟩

/-- Every finite-set formula is represented by an array formula. -/
theorem CNF.ofArray_surjective : Function.Surjective (CNF.ofArray (V := V)) := by
  intro F
  obtain ⟨L, rfl⟩ := cnfOfLists_surjective F
  refine ⟨⟨(L.map ArrayCNF.Clause.ofLiterals).toArray⟩, ?_⟩
  simp [CNF.ofArray, List.map_map, Function.comp_def]

end TauCeti.Propositional
