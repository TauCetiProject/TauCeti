/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.TuringMachine.Computable
import TauCeti.Logic.Function.Update

/-!
# Stack configurations of a TM2 machine

A statement acts on the control state and stack contents. The initial and final configurations
of a finite machine place their word at a single address in an otherwise empty store.
-/

public section

namespace Turing

open Function

/-- The initial store has only the input stack populated. -/
theorem initList_stk (tm : FinTM2) (w : List (tm.Γ tm.k₀)) :
    (initList tm w).stk = update (fun _ => []) tm.k₀ w := by
  funext k
  -- Equal addresses identify the alphabet types: the value at k is transported as h.symm ▸ w.
  exact (update_apply_cast (β := fun k => List (tm.Γ k)) (fun _ => []) tm.k₀ w k).symm

/-- The final store has only the output stack populated. -/
theorem haltList_stk (tm : FinTM2) (w : List (tm.Γ tm.k₁)) :
    (haltList tm w).stk = update (fun _ => []) tm.k₁ w := by
  funext k
  exact (update_apply_cast (β := fun k => List (tm.Γ k)) (fun _ => []) tm.k₁ w k).symm

namespace TM2.Stmt

variable {K Λ σ : Type*} {Γ : K → Type*} [DecidableEq K]

/-- The control state and stacks after executing a statement, discarding its terminal label. -/
def execute (q : Stmt Γ Λ σ) (s : σ × (∀ k, List (Γ k))) : σ × (∀ k, List (Γ k)) :=
  let c := stepAux q s.1 s.2
  (c.var, c.stk)

/-- Execution retains the control state and stacks returned by `stepAux`. -/
theorem execute_def (q : Stmt Γ Λ σ) (s : σ × (∀ k, List (Γ k))) :
    q.execute s = ((stepAux q s.1 s.2).var, (stepAux q s.1 s.2).stk) := (rfl)

end TM2.Stmt

end Turing
