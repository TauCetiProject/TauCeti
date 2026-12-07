/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Local dependence of stack-machine transitions

A TM2 statement reads only a bounded prefix of each stack. Running it on the prefixes
and appending the original suffixes produces the same configuration as running it on the
full stacks. The bound depends on the statement, independently of the stack heights.
-/

public section

namespace Turing.TM2

open Function

variable {K : Type*} {Γ : K → Type*} {Λ σ : Type*} [DecidableEq K]

/-- A bound on how many initial letters of each stack a statement may inspect. -/
def Stmt.readDepth : Stmt Γ Λ σ → ℕ
  | .push _ _ q | .load _ q => q.readDepth
  | .peek _ _ q | .pop _ _ q => q.readDepth + 1
  | .branch _ p q => max p.readDepth q.readDepth
  | .goto _ | .halt => 0

private theorem update_append (pre suf : ∀ k, List (Γ k)) (k : K) (l : List (Γ k)) :
    update (fun i => pre i ++ suf i) k (l ++ suf k) =
      fun i => update pre k l i ++ suf i := by
  funext j
  rcases eq_or_ne j k with rfl | h <;> simp [update_of_ne, *]

private theorem head?_append_eq (pre suf : List α) (h : suf ≠ [] → 0 < pre.length) :
    (pre ++ suf).head? = pre.head? := by
  by_cases hs : suf = []
  · simp [hs]
  · exact List.head?_append_of_ne_nil pre (List.ne_nil_of_length_pos (h hs))

private theorem tail_append_eq (pre suf : List α) (h : suf ≠ [] → 0 < pre.length) :
    (pre ++ suf).tail = pre.tail ++ suf := by
  by_cases hs : suf = []
  · simp [hs]
  · exact List.tail_append_of_ne_nil (List.ne_nil_of_length_pos (h hs))

/-- If each nonempty suffix starts beyond the read depth, the statement leaves those suffixes
untouched. -/
theorem stepAux_append_stacks (q : Stmt Γ Λ σ) (v : σ)
    (pre suf : ∀ k, List (Γ k)) (h : ∀ k, suf k ≠ [] → q.readDepth ≤ (pre k).length) :
    stepAux q v (fun k => pre k ++ suf k) =
      let c := stepAux q v pre
      { c with stk := fun k => c.stk k ++ suf k } := by
  induction q generalizing v pre with
  | push k f q ih =>
    simp only [stepAux, ← List.cons_append, update_append]
    apply ih
    intro j hj
    obtain rfl | hjk := eq_or_ne j k
    · have hk := h j hj
      simp only [update_self, List.length_cons]
      exact hk.trans (Nat.le_succ _)
    · simpa only [update_of_ne hjk, Stmt.readDepth] using h j hj
  | peek k f q ih =>
    have hk : suf k ≠ [] → 0 < (pre k).length := fun hn =>
      (Nat.succ_pos _).trans_le (h k hn)
    simp only [stepAux, head?_append_eq _ _ hk]
    exact ih _ _ (fun j hj => (Nat.le_succ _).trans (h j hj))
  | pop k f q ih =>
    have hk : suf k ≠ [] → 0 < (pre k).length := fun hn =>
      (Nat.succ_pos _).trans_le (h k hn)
    simp only [stepAux, head?_append_eq _ _ hk, tail_append_eq _ _ hk, update_append]
    apply ih
    intro j hj
    obtain rfl | hjk := eq_or_ne j k
    · have hj' := h j hj
      simp only [Stmt.readDepth, update_self, List.length_tail] at hj' ⊢
      omega
    · simpa only [update_of_ne hjk] using (Nat.le_succ _).trans (h j hj)
  | load f q ih => exact ih _ _ h
  | branch f p q ihp ihq =>
    cases hb : f v
    · simp only [stepAux, hb, Bool.cond_false]
      exact ihq _ _ fun k hk => (le_max_right _ _).trans (h k hk)
    · simp only [stepAux, hb, Bool.cond_true]
      exact ihp _ _ fun k hk => (le_max_left _ _).trans (h k hk)
  | goto | halt => rfl

/-- Take a fixed-size window of each stack, execute one statement, and append the untouched
suffixes. This computes the same control state and stack contents as the full statement. -/
theorem stepAux_eq_window (q : Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k))
    (d : ℕ) (hd : q.readDepth ≤ d) :
    stepAux q v S =
      let c := stepAux q v (fun k => (S k).take d)
      { c with stk := fun k => c.stk k ++ (S k).drop d } := by
  have h (k) (hk : (S k).drop d ≠ []) : q.readDepth ≤ ((S k).take d).length := by
    rw [List.length_take]
    have hlen : d < (S k).length := by
      by_contra hn
      exact hk (List.drop_eq_nil_of_le (Nat.le_of_not_gt hn))
    exact hd.trans (le_min le_rfl hlen.le)
  simpa only [List.take_append_drop] using
    stepAux_append_stacks q v (fun k => (S k).take d) (fun k => (S k).drop d) h

end Turing.TM2

namespace Turing.FinTM2

open Function StateTransition

attribute [local instance] FinTM2.ΛFin

/-- A single prefix length sufficient for every statement of the machine. -/
def readDepth (tm : FinTM2) : ℕ := Finset.univ.sup fun l => (tm.m l).readDepth

theorem readDepth_stmt_le (tm : FinTM2) (l : tm.Λ) : (tm.m l).readDepth ≤ tm.readDepth :=
  Finset.le_sup (f := fun l => (tm.m l).readDepth) (Finset.mem_univ l)

/-- Extend the transition function by leaving halting configurations fixed. -/
@[expose]
def stepOrStay (tm : FinTM2) (c : tm.Cfg) : tm.Cfg := (tm.step c).getD c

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
  have hstay : tm.stepOrStay (haltList tm y) = haltList tm y := rfl
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h.steps_le_m
  rw [hk, Nat.add_comm, Function.iterate_add_apply, heq]
  exact Function.iterate_fixed hstay k

end Turing.FinTM2
