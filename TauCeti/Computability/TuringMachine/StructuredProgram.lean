/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.TuringMachine.Computable

/-!
# Structured stack Turing machine programs

A program combines Mathlib's `Turing.TM2.Stmt` instructions with sequencing, branches, and
loops. Single instructions use `Turing.TM2.stepAux`. The evaluation relation counts instructions
and control transfers. Compilation assigns finitely many labels and preserves that step count,
yielding a `Turing.TM2ComputableInPolyTime` witness for a polynomially bounded execution.
-/

public section

namespace Turing.TM2

open Function StateTransition

variable {K : Type} {Γ : K → Type} {σ : Type}

/-- A TM2 fragment whose control flow is independent of the surrounding machine labels. -/
inductive Program (Γ : K → Type) (σ : Type)
  | instruction (q : Stmt Γ Unit σ)
  | seq (p q : Program Γ σ)
  | branch (test : σ → Bool) (yes no : Program Γ σ)
  | while (test : σ → Bool) (body : Program Γ σ)

namespace Program

/-- The control state and stack contents, without the program label. -/
abbrev Store (Γ : K → Type) (σ : Type) := σ × (∀ k, List (Γ k))

variable [DecidableEq K]

/-- The state and stacks after executing one instruction. Its terminal label is ignored. -/
def execute (q : Stmt Γ Unit σ) (s : Store Γ σ) : Store Γ σ :=
  let c := stepAux q s.1 s.2
  (c.var, c.stk)

/-- Executing an instruction retains the control state and stacks returned by `stepAux`. -/
theorem execute_def (q : Stmt Γ Unit σ) (s : Store Γ σ) :
    execute q s = ((stepAux q s.1 s.2).var, (stepAux q s.1 s.2).stk) := (rfl)

/-- Evaluation of a structured program in an exact number of TM2 steps. -/
inductive Eval : Program Γ σ → Store Γ σ → ℕ → Store Γ σ → Prop
  | instruction (q : Stmt Γ Unit σ) (s : Store Γ σ) :
      Eval (.instruction q) s 1 (execute q s)
  | seq {p q s t u n m} : Eval p s n t → Eval q t m u → Eval (.seq p q) s (m + n) u
  | branch_true {test p q s t n} :
      test s.1 = true → Eval p s n t → Eval (.branch test p q) s (n + 1) t
  | branch_false {test p q s t n} :
      test s.1 = false → Eval q s n t → Eval (.branch test p q) s (n + 1) t
  | while_false {test p s} : test s.1 = false → Eval (.while test p) s 1 s
  | while_true {test p s t u n m} : test s.1 = true → Eval p s n t →
      Eval (.while test p) t m u → Eval (.while test p) s (m + (n + 1)) u

private abbrev Label : Program Γ σ → Type
  | .instruction _ => Unit
  | .seq p q => Label p ⊕ Label q
  | .branch _ p q => Unit ⊕ Label p ⊕ Label q
  | .while _ p => Unit ⊕ Label p

private abbrev labelFintype : (p : Program Γ σ) → Fintype p.Label
  | .instruction _ => inferInstanceAs (Fintype Unit)
  | .seq p q =>
    let _ := p.labelFintype
    let _ := q.labelFintype
    inferInstanceAs (Fintype (_ ⊕ _))
  | .branch _ p q =>
    let _ := p.labelFintype
    let _ := q.labelFintype
    inferInstanceAs (Fintype (Unit ⊕ _ ⊕ _))
  | .while _ p =>
    let _ := p.labelFintype
    inferInstanceAs (Fintype (Unit ⊕ _))

private def entry : (p : Program Γ σ) → p.Label
  | .instruction _ => ()
  | .seq p _ => .inl p.entry
  | .branch _ _ _ => .inl ()
  | .while _ _ => .inl ()

private def jump {Λ : Type} (next : Option Λ) : Stmt Γ Λ σ :=
  next.elim .halt fun l => .goto fun _ => l

private def retarget {Λ : Type} (next : Option Λ) : Stmt Γ Unit σ → Stmt Γ Λ σ
  | .push k f q => .push k f (retarget next q)
  | .peek k f q => .peek k f (retarget next q)
  | .pop k f q => .pop k f (retarget next q)
  | .load f q => .load f (retarget next q)
  | .branch f p q => .branch f (retarget next p) (retarget next q)
  | .goto _ => jump next
  | .halt => jump next

private def config {Λ : Type} (l : Option Λ) (s : Store Γ σ) : Cfg Γ Λ σ :=
  ⟨l, s.1, s.2⟩

private theorem stepAux_jump {Λ : Type} (next : Option Λ) (s : Store Γ σ) :
    stepAux (jump next : Stmt Γ Λ σ) s.1 s.2 = config next s := by
  cases next <;> rfl

private theorem stepAux_retarget {Λ : Type} (next : Option Λ)
    (q : Stmt Γ Unit σ) (s : Store Γ σ) :
    stepAux (retarget next q) s.1 s.2 = config next (execute q s) := by
  induction q generalizing s with
  | push k f p ih =>
    simpa only [retarget, stepAux, execute_def] using ih (s.1, update s.2 k (f s.1 :: s.2 k))
  | peek k f p ih =>
    simpa only [retarget, stepAux, execute_def] using ih (f s.1 (s.2 k).head?, s.2)
  | pop k f p ih =>
    simpa only [retarget, stepAux, execute_def] using
      ih (f s.1 (s.2 k).head?, update s.2 k (s.2 k).tail)
  | load f p ih =>
    simpa only [retarget, stepAux, execute_def] using ih (f s.1, s.2)
  | branch test p q hp hq =>
    cases h : test s.1
    · simp only [retarget, execute_def, stepAux, h, Bool.cond_false]
      exact hq s
    · simp only [retarget, execute_def, stepAux, h, Bool.cond_true]
      exact hp s
  | goto | halt =>
    exact stepAux_jump next s

private def compile {Λ : Type} : (p : Program Γ σ) →
    (p.Label → Λ) → Option Λ → p.Label → Stmt Γ Λ σ
  | .instruction q, _, next, _ => retarget next q
  | .seq p q, embed, _, .inl i =>
    compile p (embed ∘ Sum.inl) (some (embed (.inr q.entry))) i
  | .seq _ q, embed, next, .inr j => compile q (embed ∘ Sum.inr) next j
  | .branch test p q, embed, _, .inl _ =>
    .goto fun s => embed (.inr (if test s then .inl p.entry else .inr q.entry))
  | .branch _ p _, embed, next, .inr (.inl i) =>
    compile p (fun l => embed (.inr (.inl l))) next i
  | .branch _ _ q, embed, next, .inr (.inr j) =>
    compile q (fun l => embed (.inr (.inr l))) next j
  | .while test p, embed, next, .inl _ =>
    .branch test (.goto fun _ => embed (.inr p.entry)) (jump next)
  | .while _ p, embed, _, .inr i => compile p (embed ∘ Sum.inr) (some (embed (.inl ()))) i

private theorem Eval.compile {p : Program Γ σ} {s t : Store Γ σ} {n : ℕ}
    (h : Eval p s n t) {Λ : Type} (M : Λ → Stmt Γ Λ σ) (embed : p.Label → Λ)
    (next : Option Λ) (hM : ∀ l, M (embed l) = compile p embed next l) :
    (flip bind (step M))^[n] (some (config (some (embed p.entry)) s)) =
      some (config next t) := by
  induction h generalizing next with
  | instruction q s =>
    have hq : M (embed ()) = retarget next q := hM ()
    simp [entry, flip, config, hq, stepAux_retarget]
  | @seq p q s t u n m _ _ hp hq =>
    have h₁ := hp (embed ∘ Sum.inl) (some (embed (.inr q.entry))) (fun i => hM (.inl i))
    have h₂ := hq (embed ∘ Sum.inr) next (fun j => hM (.inr j))
    simp only [entry, Function.iterate_add_apply, Function.comp_apply] at h₁ h₂ ⊢
    rw [h₁, h₂]
  | @branch_true test p q s t n ht _ hp =>
    have hq : M (embed (.inl ())) =
        .goto (fun v => embed (.inr (if test v then .inl p.entry else .inr q.entry))) :=
      hM (.inl ())
    have hstep : (flip bind (step M)) (some (config (some (embed (.inl ()))) s)) =
        some (config (some (embed (.inr (.inl p.entry)))) s) := by
      simp [flip, config, hq, ht]
    rw [entry, Function.iterate_add_apply, Function.iterate_one, hstep]
    exact hp (fun l => embed (.inr (.inl l))) next (fun i => hM (.inr (.inl i)))
  | @branch_false test p q s t n ht _ hq =>
    have hp : M (embed (.inl ())) =
        .goto (fun v => embed (.inr (if test v then .inl p.entry else .inr q.entry))) :=
      hM (.inl ())
    have hstep : (flip bind (step M)) (some (config (some (embed (.inl ()))) s)) =
        some (config (some (embed (.inr (.inr q.entry)))) s) := by
      simp [flip, config, hp, ht]
    rw [entry, Function.iterate_add_apply, Function.iterate_one, hstep]
    exact hq (fun l => embed (.inr (.inr l))) next (fun j => hM (.inr (.inr j)))
  | @while_false test p s ht =>
    have hq : M (embed (.inl ())) =
        .branch test (.goto fun _ => embed (.inr p.entry)) (jump next) := hM (.inl ())
    simp [entry, flip, config, hq, ht, stepAux_jump]
  | @while_true test p s t u n m ht _ _ hp hw =>
    have hq : M (embed (.inl ())) =
        .branch test (.goto fun _ => embed (.inr p.entry)) (jump next) := hM (.inl ())
    have hstep : (flip bind (step M)) (some (config (some (embed (.inl ()))) s)) =
        some (config (some (embed (.inr p.entry))) s) := by
      simp [flip, config, hq, ht]
    have hbody := hp (embed ∘ Sum.inr) (some (embed (.inl ()))) (fun i => hM (.inr i))
    have hrest := hw embed next hM
    simp only [entry, Function.iterate_add_apply, Function.iterate_one, Function.comp_apply]
      at hbody hrest ⊢
    rw [hstep, hbody, hrest]

private theorem singleStack_eq_update (k₀ : K) (w : List (Γ k₀)) :
    (fun k => if h : k = k₀ then (show List (Γ k) by rw [h]; exact w) else []) =
      update (fun _ => []) k₀ w := by
  funext k
  by_cases h : k = k₀
  · subst k
    simp
  · simp [h, update]

/-- A structured program with polynomially bounded executions computes its output function in
polynomial time, provided that it returns the initial control state and empties its work stacks. -/
theorem computableInPolyTime {α β : Type} [Finite K] [Finite σ] (p : Program Γ σ)
    (input output : K) [Finite (Γ input)] (init : σ) (e₀ : α → List (Γ input))
    (e₁ : β → List (Γ output)) (f : α → β) (q : Polynomial ℕ)
    (hrun : ∀ a, ∃ n ≤ q.eval (e₀ a).length,
      Eval p (init, update (fun _ => []) input (e₀ a)) n
        (init, update (fun _ => []) output (e₁ (f a)))) :
    Nonempty (TM2ComputableInPolyTime e₀ e₁ f) := by
  classical
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite σ
  let _ := Fintype.ofFinite (Γ input)
  let _ := p.labelFintype
  let M : FinTM2 :=
    { K := K, k₀ := input, k₁ := output, Γ := Γ, Λ := p.Label, main := p.entry,
      σ := σ, initialState := init, m := p.compile id none }
  choose n hn hstep using hrun
  refine ⟨{
    tm := M
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := q
    outputsFun := fun a => ?_ }⟩
  refine ⟨⟨n a, ?_⟩, ?_⟩
  · have hi : initList M (e₀ a) = config (some p.entry)
        (init, update (fun _ => []) input (e₀ a)) :=
      congrArg (Cfg.mk (some p.entry) init) (singleStack_eq_update input (e₀ a))
    have hf : haltList M (e₁ (f a)) = config none
        (init, update (fun _ => []) output (e₁ (f a))) :=
      congrArg (Cfg.mk none init) (singleStack_eq_update output (e₁ (f a)))
    simp only [FinTM2.step, Equiv.refl, List.map_id, Option.map_some, hi, hf]
    exact (hstep a).compile (M := M.m) id none (fun _ => rfl)
  · simpa [M] using hn a

end Program

end Turing.TM2
