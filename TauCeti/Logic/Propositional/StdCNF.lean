/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import TauCeti.Logic.Propositional.Clause
public import Std.Internal.Sat.CNF.Sat

/-!
# Finite-set semantics for Lean's SAT formulas

The conversion forgets the order and multiplicity of both clauses and literals.
It preserves exactly the satisfying assignments. Every finite-set formula is the image
of some array of clauses, including formulas containing the empty clause.
-/

public section

namespace TauCeti.Propositional

variable {V : Type*} [DecidableEq V]

/-- Forget order and repetitions in the literals of a Lean SAT clause. -/
def Clause.ofStd (c : Std.Internal.Sat.CNF.Clause V) : Clause V := c.literals.toFinset

/-- Conversion preserves literal membership. -/
@[simp]
theorem Clause.mem_ofStd {l : Std.Internal.Sat.Literal V} {c : Std.Internal.Sat.CNF.Clause V} :
    l ∈ Clause.ofStd c ↔ l ∈ c := by
  rw [Clause.ofStd, List.mem_toFinset, Std.Internal.Sat.CNF.Clause.mem_literals_iff]

/-- A clause has the same satisfying assignments after conversion. -/
theorem sat_iff_satisfies_ofStd {τ : V → Bool} {c : Std.Internal.Sat.CNF.Clause V} :
    Std.Internal.Sat.CNF.Clause.Sat τ c ↔ Satisfies τ (Clause.ofStd c) := by
  simp only [Std.Internal.Sat.CNF.Clause.sat_iff_exists_mem_eq, satisfies_iff, Clause.mem_ofStd]

/-- Convert a Lean SAT formula to a finite set of finite sets of literals. -/
def CNF.ofStd (f : Std.Internal.Sat.CNF V) : CNF V :=
  cnfOfLists (f.clauses.toList.map Std.Internal.Sat.CNF.Clause.literals)

/-- The converted formula contains exactly the images of its input clauses. -/
@[simp]
theorem CNF.mem_ofStd {C : Clause V} {f : Std.Internal.Sat.CNF V} :
    C ∈ CNF.ofStd f ↔ ∃ c ∈ f, Clause.ofStd c = C := by
  -- Std.Internal.Sat.CNF.Mem is opaque here. The exported bridge to array membership
  -- in the pinned Lean release lives in the Internal namespace.
  simp [CNF.ofStd, mem_cnfOfLists_iff, Clause.ofStd, Std.Internal.Sat.CNF.Internal.mem_iff]

/-- Lean's satisfaction predicate agrees with the finite-set model predicate. -/
theorem sat_iff_models_ofStd {τ : V → Bool} {f : Std.Internal.Sat.CNF V} :
    Std.Internal.Sat.CNF.Sat τ f ↔ Models τ (CNF.ofStd f) := by
  simp [Std.Internal.Sat.CNF.sat_iff_all_mem_sat, models_iff, sat_iff_satisfies_ofStd]

/-- Lean's unsatisfiability predicate agrees with absence of a finite-set model. -/
theorem unsat_iff_not_satisfiable_ofStd {f : Std.Internal.Sat.CNF V} :
    Std.Internal.Sat.CNF.Unsat f ↔ ¬Satisfiable (CNF.ofStd f : Set (Clause V)) := by
  simp only [Std.Internal.Sat.CNF.unsat_iff_not_sat, sat_iff_models_ofStd, satisfiable_iff,
    not_exists]

/-- Every finite set of literals is represented by a Lean SAT clause. -/
theorem Clause.ofStd_surjective : Function.Surjective (Clause.ofStd (V := V)) := by
  intro C
  exact ⟨.ofLiterals C.toList,
    by simp [Clause.ofStd, Std.Internal.Sat.CNF.Clause.literals_ofLiterals]⟩

/-- Every finite-set formula is represented by a Lean SAT formula. -/
theorem CNF.ofStd_surjective : Function.Surjective (CNF.ofStd (V := V)) := by
  intro F
  obtain ⟨L, rfl⟩ := cnfOfLists_surjective F
  refine ⟨⟨(L.map Std.Internal.Sat.CNF.Clause.ofLiterals).toArray⟩, ?_⟩
  simp [CNF.ofStd, List.map_map, Function.comp_def]

end TauCeti.Propositional
