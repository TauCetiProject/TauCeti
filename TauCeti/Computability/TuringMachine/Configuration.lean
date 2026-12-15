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
The transition `FinTM2.stepOrStay` fixes halted configurations, so a run can be extended to
any time bound beyond its last step.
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

namespace FinTM2

open StateTransition

/-- Extend the transition function by leaving halting configurations fixed. -/
def stepOrStay (tm : FinTM2) (c : tm.Cfg) : tm.Cfg := (tm.step c).getD c

/-- Advance when a successor exists and otherwise keep the current configuration. -/
theorem stepOrStay_def (tm : FinTM2) (c : tm.Cfg) :
    tm.stepOrStay c = (tm.step c).getD c := (rfl)

@[simp]
theorem stepOrStay_haltList (tm : FinTM2) (y : List (tm.Γ tm.k₁)) :
    tm.stepOrStay (haltList tm y) = haltList tm y := (rfl)

/-- A terminated run remains at its output after any larger number of extended steps. -/
theorem iterate_stepOrStay_eq_of_outputs {tm : FinTM2} {x : List (tm.Γ tm.k₀)}
    {y : List (tm.Γ tm.k₁)} {n : ℕ} (h : TM2OutputsInTime tm x (some y) n) :
    tm.stepOrStay^[n] (initList tm x) = haltList tm y := by
  let run : EvalsTo tm.step (initList tm x) (some (haltList tm y)) := h.toEvalsTo
  have hrun (m : ℕ) (c : tm.Cfg)
      (hc : (flip bind tm.step)^[m] (some (initList tm x)) = some c) :
      tm.stepOrStay^[m] (initList tm x) = c := by
    induction m generalizing c with
    | zero => exact Option.some.inj hc
    | succ m ih =>
      rw [Function.iterate_succ_apply'] at hc ⊢
      obtain ⟨d, hd, hdc⟩ := Option.bind_eq_some_iff.mp hc
      rw [ih d hd, stepOrStay, hdc]
      rfl
  have heq := hrun run.steps _ run.evals_in_steps
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h.steps_le_m
  rw [hk, Nat.add_comm, Function.iterate_add_apply, heq]
  exact Function.iterate_fixed (tm.stepOrStay_haltList y) k

end FinTM2

namespace TM2

variable {K Λ σ : Type*} {Γ : K → Type*} [DecidableEq K]

/-- A pushed word is stored in reverse order at the top of the stack. -/
theorem stepAux_foldr_push (k : K) (as : List (Γ k))
    (q : Stmt Γ Λ σ) (s : σ) (S : ∀ k, List (Γ k)) :
    stepAux (as.foldr (fun a p => .push k (fun _ => a) p) q) s S =
      stepAux q s (update S k (as.reverse ++ S k)) := by
  induction as generalizing S with
  | nil => simp [update_eq_self]
  | cons a as ih =>
    simp [ih, List.reverse_cons, List.append_assoc]

namespace Stmt

/-- The control state and stacks after executing a statement, discarding its terminal label. -/
def execute (q : Stmt Γ Λ σ) (s : σ × (∀ k, List (Γ k))) : σ × (∀ k, List (Γ k)) :=
  let c := stepAux q s.1 s.2
  (c.var, c.stk)

/-- Execution retains the control state and stacks returned by `stepAux`. -/
theorem execute_def (q : Stmt Γ Λ σ) (s : σ × (∀ k, List (Γ k))) :
    q.execute s = ((stepAux q s.1 s.2).var, (stepAux q s.1 s.2).stk) := (rfl)

end Stmt

end TM2

end Turing
