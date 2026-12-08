/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.Language
public import TauCeti.Logic.Propositional.Encoding

/-!
# The language of satisfiable CNF formulas

A word belongs to SAT when it encodes a list of clauses with a common satisfying assignment.
-/

public section

namespace TauCeti.Propositional

/-- The codes of satisfiable CNF formulas. -/
def satLang : Language Bool :=
  {bits | ∃ F, encodeCNF F = bits ∧ Satisfiable (cnfOfLists F : Set (Clause ℕ))}

/-- A string belongs to SAT exactly when it is the code of a satisfiable CNF. -/
theorem mem_satLang_iff {bits : List Bool} :
    bits ∈ satLang ↔ ∃ F, encodeCNF F = bits ∧ Satisfiable (cnfOfLists F : Set (Clause ℕ)) := by
  rfl

/-- The code of a given CNF presentation belongs to SAT exactly when that CNF is satisfiable. -/
@[simp]
theorem encodeCNF_mem_satLang_iff (F : List (List (Std.Sat.Literal ℕ))) :
    encodeCNF F ∈ satLang ↔ Satisfiable (cnfOfLists F : Set (Clause ℕ)) := by
  simp [mem_satLang_iff, encodeCNF_injective.eq_iff]

end TauCeti.Propositional
