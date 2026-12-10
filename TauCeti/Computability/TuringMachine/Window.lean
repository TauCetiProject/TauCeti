/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.List

/-!
# Finite local windows of a stack machine

Each statement reads a bounded prefix of each stack and carries the suffix across unchanged.
When the output alphabet is finite, the input and output letters and those writable by any
instruction lie in a finite active alphabet on each stack. The resulting windows determine
a transition and bound stack growth, including for infinite ambient work-stack alphabets.
-/

public section

/-! ### Locality of one transition -/

namespace Turing.TM2

open Function

variable {K : Type*} {Γ : K → Type*} {Λ σ : Type*}

/-- A bound on how many initial letters of each stack a statement may inspect. -/
def Stmt.readDepth : Stmt Γ Λ σ → ℕ
  | .push _ _ q | .load _ q => q.readDepth
  | .peek _ _ q | .pop _ _ q => q.readDepth + 1
  | .branch _ p q => max p.readDepth q.readDepth
  | .goto _ | .halt => 0

@[simp] theorem Stmt.readDepth_push (k : K) (f : σ → Γ k) (q : Stmt Γ Λ σ) :
    (Stmt.push k f q).readDepth = q.readDepth := (rfl)

@[simp] theorem Stmt.readDepth_peek (k : K) (f : σ → Option (Γ k) → σ) (q : Stmt Γ Λ σ) :
    (Stmt.peek k f q).readDepth = q.readDepth + 1 := (rfl)

@[simp] theorem Stmt.readDepth_pop (k : K) (f : σ → Option (Γ k) → σ) (q : Stmt Γ Λ σ) :
    (Stmt.pop k f q).readDepth = q.readDepth + 1 := (rfl)

@[simp] theorem Stmt.readDepth_load (f : σ → σ) (q : Stmt Γ Λ σ) :
    (Stmt.load f q).readDepth = q.readDepth := (rfl)

@[simp] theorem Stmt.readDepth_branch (test : σ → Bool) (p q : Stmt Γ Λ σ) :
    (Stmt.branch test p q).readDepth = max p.readDepth q.readDepth := (rfl)

@[simp] theorem Stmt.readDepth_goto (f : σ → Λ) : (.goto f : Stmt Γ Λ σ).readDepth = 0 := (rfl)

@[simp] theorem Stmt.readDepth_halt : (.halt : Stmt Γ Λ σ).readDepth = 0 := (rfl)

private theorem head?_append_eq (pre suf : List α) (h : suf ≠ [] → 0 < pre.length) :
    (pre ++ suf).head? = pre.head? := by
  cases pre <;> simp_all

private theorem tail_append_eq (pre suf : List α) (h : suf ≠ [] → 0 < pre.length) :
    (pre ++ suf).tail = pre.tail ++ suf := by
  cases pre <;> simp_all

variable [DecidableEq K]

/-- If each nonempty suffix starts beyond the read depth, the statement leaves those suffixes
untouched. -/
theorem stepAux_append_stacks (q : Stmt Γ Λ σ) (v : σ)
    (pre suf : ∀ k, List (Γ k)) (h : ∀ k, suf k ≠ [] → q.readDepth ≤ (pre k).length) :
    stepAux q v (fun k => pre k ++ suf k) =
      let c := stepAux q v pre
      { c with stk := fun k => c.stk k ++ suf k } := by
  induction q generalizing v pre with
  | push k f q ih =>
    simp only [stepAux, ← List.cons_append]
    have hu : update (fun i => pre i ++ suf i) k ((f v :: pre k) ++ suf k) =
        fun i => update pre k (f v :: pre k) i ++ suf i :=
      (Pi.map_update (f := fun i xs => xs ++ suf i) pre k (f v :: pre k)).symm
    rw [hu]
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
    simp only [stepAux, head?_append_eq _ _ hk, tail_append_eq _ _ hk]
    have hu : update (fun i => pre i ++ suf i) k ((pre k).tail ++ suf k) =
        fun i => update pre k (pre k).tail i ++ suf i :=
      (Pi.map_update (f := fun i xs => xs ++ suf i) pre k (pre k).tail).symm
    rw [hu]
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

/-- A statement reads at most the common prefix length of its machine. -/
theorem readDepth_stmt_le (tm : FinTM2) (l : tm.Λ) : (tm.m l).readDepth ≤ tm.readDepth :=
  Finset.le_sup (f := fun l => (tm.m l).readDepth) (Finset.mem_univ l)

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

end Turing.FinTM2

/-! ### Active alphabets -/

namespace Turing.TM2

open Function

variable {K : Type*} {Γ : K → Type*} {Λ σ : Type*}

/-- The letters a statement can push onto a specified stack, over all control states
and branches of the statement. -/
def Stmt.writes (k : K) : Stmt Γ Λ σ → Set (Γ k)
  | .push j f q =>
    q.writes k ∪ {a | ∃ h : j = k, ∃ s, h ▸ f s = a}
  | .pop _ _ q | .peek _ _ q | .load _ q => q.writes k
  | .branch _ p q => p.writes k ∪ q.writes k
  | .goto _ | .halt => ∅

@[simp] theorem Stmt.writes_push (k j : K) (f : σ → Γ j) (q : Stmt Γ Λ σ) :
    (Stmt.push j f q).writes k = q.writes k ∪ {a | ∃ h : j = k, ∃ s, h ▸ f s = a} := (rfl)

@[simp] theorem Stmt.writes_peek (k j : K) (f : σ → Option (Γ j) → σ) (q : Stmt Γ Λ σ) :
    (Stmt.peek j f q).writes k = q.writes k := (rfl)

@[simp] theorem Stmt.writes_pop (k j : K) (f : σ → Option (Γ j) → σ) (q : Stmt Γ Λ σ) :
    (Stmt.pop j f q).writes k = q.writes k := (rfl)

@[simp] theorem Stmt.writes_load (k : K) (f : σ → σ) (q : Stmt Γ Λ σ) :
    (Stmt.load f q).writes k = q.writes k := (rfl)

@[simp] theorem Stmt.writes_branch (k : K) (test : σ → Bool) (p q : Stmt Γ Λ σ) :
    (Stmt.branch test p q).writes k = p.writes k ∪ q.writes k := (rfl)

@[simp] theorem Stmt.writes_goto (k : K) (f : σ → Λ) : (.goto f : Stmt Γ Λ σ).writes k = ∅ := (rfl)

@[simp] theorem Stmt.writes_halt (k : K) : (.halt : Stmt Γ Λ σ).writes k = ∅ := (rfl)

/-- A statement over a finite type of control states writes finitely many distinct letters. -/
theorem Stmt.finite_writes [Finite σ] (q : Stmt Γ Λ σ) (k : K) : (q.writes k).Finite := by
  induction q with
  | push j f q ih =>
    have h (e : j = k) : ({a | ∃ s, e ▸ f s = a} : Set (Γ k)).Finite := by
      subst j
      exact Set.finite_range f
    rw [writes]
    refine ih.union ((Set.finite_iUnion h).subset ?_)
    intro a
    rintro ⟨e, s, hs⟩
    exact Set.mem_iUnion.mpr ⟨e, s, hs⟩
  | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih
  | branch _ _ _ ihp ihq => exact ihp.union ihq
  | goto | halt => exact Set.finite_empty

variable [DecidableEq K]

/-- If a stack alphabet contains the initial letters and every letter the statement can push,
executing the statement keeps all stack contents in that alphabet. -/
theorem stepAux_mem_of_writes_subset
    (q : Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (A : ∀ k, Set (Γ k))
    (hw : ∀ k, q.writes k ⊆ A k) (hS : ∀ k a, a ∈ S k → a ∈ A k) :
    ∀ k a, a ∈ (stepAux q v S).stk k → a ∈ A k := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [stepAux]
    apply ih _ _ (fun i a ha => hw i (Or.inl ha))
    intro i a ha
    obtain rfl | h := eq_or_ne i k
    · simp only [update_self, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact hw _ (Or.inr ⟨rfl, v, rfl⟩)
      · exact hS _ _ ha
    · exact hS i a (by simpa only [update_of_ne h] using ha)
  | pop k f q ih =>
    simp only [stepAux]
    apply ih _ _ hw
    intro i a ha
    obtain rfl | h := eq_or_ne i k
    · exact hS _ _ (List.mem_of_mem_tail (by simpa only [update_self] using ha))
    · exact hS i a (by simpa only [update_of_ne h] using ha)
  | peek k f q ih => exact ih _ _ hw hS
  | load f q ih => exact ih _ _ hw hS
  | branch f p q ihp ihq =>
    cases h : f v
    · simpa only [stepAux, h, Bool.cond_false] using
        ihq v S (fun k a ha => hw k (Or.inr ha)) hS
    · simpa only [stepAux, h, Bool.cond_true] using
        ihp v S (fun k a ha => hw k (Or.inl ha)) hS
  | goto | halt => exact hS

end Turing.TM2

namespace Turing.FinTM2

open Function

attribute [local instance] FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

/-- The full input and output alphabets, together with every letter written by an instruction. -/
def activeLetters (tm : FinTM2) (k : tm.K) : Set (tm.Γ k) :=
  {a | k = tm.k₀ ∨ k = tm.k₁ ∨ ∃ l, a ∈ (tm.m l).writes k}

/-- A stack admits every input or output symbol at the corresponding address,
and otherwise admits the symbols its instructions can write. -/
theorem mem_activeLetters_iff (tm : FinTM2) {k : tm.K} {a : tm.Γ k} :
    a ∈ tm.activeLetters k ↔ k = tm.k₀ ∨ k = tm.k₁ ∨ ∃ l, a ∈ (tm.m l).writes k := (Iff.rfl)

@[simp]
theorem mem_activeLetters_input (tm : FinTM2) (a : tm.Γ tm.k₀) :
    a ∈ tm.activeLetters tm.k₀ := tm.mem_activeLetters_iff.mpr (Or.inl rfl)

@[simp]
theorem mem_activeLetters_output (tm : FinTM2) (a : tm.Γ tm.k₁) :
    a ∈ tm.activeLetters tm.k₁ := tm.mem_activeLetters_iff.mpr (Or.inr (Or.inl rfl))

/-- A symbol in the active alphabet of the given stack. -/
abbrev Letter (tm : FinTM2) (k : tm.K) := ↥(tm.activeLetters k)

/-- The active alphabet of a machine with finite output alphabet is finite at every stack. -/
instance (tm : FinTM2) [Finite (tm.Γ tm.k₁)] (k : tm.K) : Finite (tm.Letter k) := by
  apply Set.Finite.to_subtype
  by_cases h₀ : k = tm.k₀
  · subst k
    exact Set.toFinite _
  by_cases h₁ : k = tm.k₁
  · subst k
    exact Set.toFinite _
  have h : tm.activeLetters k = ⋃ l, (tm.m l).writes k := by
    ext a
    simp [activeLetters, h₀, h₁]
  rw [h]
  exact Set.finite_iUnion fun l => (tm.m l).finite_writes k

/-- The input stack’s active alphabet is finite for every finite machine. -/
instance (tm : FinTM2) : Finite (tm.Letter tm.k₀) :=
  Finite.of_injective Subtype.val Subtype.val_injective

/-- Every letter of the configuration belongs to the machine's active alphabet. -/
def UsesActiveLetters (tm : FinTM2) (c : tm.Cfg) : Prop :=
  ∀ k a, a ∈ c.stk k → a ∈ tm.activeLetters k

/-- A configuration uses active letters precisely when every stack entry is active. -/
theorem usesActiveLetters_iff (tm : FinTM2) (c : tm.Cfg) :
    tm.UsesActiveLetters c ↔ ∀ k a, a ∈ c.stk k → a ∈ tm.activeLetters k := (Iff.rfl)

/-- Loading an input word places only active letters on the stacks. -/
theorem usesActiveLetters_initList (tm : FinTM2) (x : List (tm.Γ tm.k₀)) :
    tm.UsesActiveLetters (initList tm x) := by
  intro k a ha
  obtain rfl | hk := eq_or_ne k tm.k₀
  · exact tm.mem_activeLetters_input a
  · simp [initList, hk] at ha

/-- The prescribed final configuration also uses only active letters. -/
theorem usesActiveLetters_haltList (tm : FinTM2) (y : List (tm.Γ tm.k₁)) :
    tm.UsesActiveLetters (haltList tm y) := by
  intro k a ha
  obtain rfl | hk := eq_or_ne k tm.k₁
  · exact tm.mem_activeLetters_output a
  · simp [haltList, hk] at ha

/-- A machine transition preserves the active-alphabet invariant. -/
theorem usesActiveLetters_stepOrStay (tm : FinTM2) (c : tm.Cfg) (h : tm.UsesActiveLetters c) :
    tm.UsesActiveLetters (tm.stepOrStay c) := by
  rcases c with ⟨_ | label, v, S⟩
  · exact h
  exact TM2.stepAux_mem_of_writes_subset (tm.m label) v S tm.activeLetters
    (fun k a ha => Or.inr (Or.inr ⟨label, ha⟩)) h

/-- Every step of the padded computation uses only letters of the active alphabet. -/
theorem usesActiveLetters_iterate (tm : FinTM2) (x : List (tm.Γ tm.k₀)) (n : ℕ) :
    tm.UsesActiveLetters (tm.stepOrStay^[n] (initList tm x)) := by
  induction n with
  | zero => exact tm.usesActiveLetters_initList x
  | succ n ih => rw [Function.iterate_succ_apply']; exact tm.usesActiveLetters_stepOrStay _ ih

end Turing.FinTM2

/-! ### Windows and bounded runs -/

namespace Turing.FinTM2

open Function

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The control and the window of visible letters at each stack. -/
@[ext]
structure Window (tm : FinTM2) where
  /-- The label and finite control state. -/
  control : Option tm.Λ × tm.σ
  /-- The part of each stack that the next instruction can inspect. -/
  prefixes : ∀ k, {xs : List (tm.Letter k) // xs.length ≤ tm.readDepth}

/-- The machine's local windows range over a fixed finite type, independently of the run length
and total stack heights. -/
instance (tm : FinTM2) [Finite (tm.Γ tm.k₁)] : Finite tm.Window := by
  let _ (k : tm.K) : Finite {xs : List (tm.Letter k) // xs.length ≤ tm.readDepth} :=
    (List.finite_length_le (tm.Letter k) tm.readDepth).to_subtype
  exact Finite.of_injective (fun w : tm.Window => (w.control, w.prefixes)) (by
    rintro ⟨c, p⟩ ⟨c', p'⟩ h
    cases h
    rfl)

/-- The word on a stack, with its letters in the active alphabet. -/
def activeStack (tm : FinTM2) (c : tm.Cfg) (hc : tm.UsesActiveLetters c) (k : tm.K) :
    List (tm.Letter k) :=
  (c.stk k).attachWith (· ∈ tm.activeLetters k) (hc k)

/-- Forgetting the active-alphabet refinement recovers the original stack. -/
@[simp]
theorem unattach_activeStack (tm : FinTM2) (c : tm.Cfg) (hc : tm.UsesActiveLetters c) (k : tm.K) :
    (tm.activeStack c hc k).unattach = c.stk k := List.unattach_attachWith

@[simp]
theorem length_activeStack (tm : FinTM2) (c : tm.Cfg) (hc : tm.UsesActiveLetters c) (k : tm.K) :
    (tm.activeStack c hc k).length = (c.stk k).length := List.length_attachWith

namespace Window

variable {tm : FinTM2}

/-- View a window as a configuration consisting of just its visible prefixes. -/
def toCfg (w : tm.Window) : tm.Cfg :=
  ⟨w.control.1, w.control.2, fun k => (w.prefixes k).val.map Subtype.val⟩

@[simp] theorem l_toCfg (w : tm.Window) : w.toCfg.l = w.control.1 := (rfl)

@[simp] theorem var_toCfg (w : tm.Window) : w.toCfg.var = w.control.2 := (rfl)

@[simp] theorem stk_toCfg (w : tm.Window) (k : tm.K) :
    w.toCfg.stk k = (w.prefixes k).val.unattach := (rfl)

/-- Take the visible window of a configuration. -/
def ofCfg (c : tm.Cfg) (hc : tm.UsesActiveLetters c) : tm.Window :=
  ⟨(c.l, c.var), fun k => ⟨(tm.activeStack c hc k).take tm.readDepth,
    (List.length_take_le _ _)⟩⟩

@[simp]
theorem control_ofCfg (c : tm.Cfg) (hc : tm.UsesActiveLetters c) :
    (ofCfg c hc).control = (c.l, c.var) := (rfl)

@[simp]
theorem val_prefixes_ofCfg (c : tm.Cfg) (hc : tm.UsesActiveLetters c) (k : tm.K) :
    ((ofCfg c hc).prefixes k).val = (tm.activeStack c hc k).take tm.readDepth := (rfl)

/-- The configuration obtained from a window contains only active letters on each stack. -/
theorem usesActiveLetters_toCfg (w : tm.Window) : tm.UsesActiveLetters w.toCfg := by
  intro k a ha
  have ha' : a ∈ (w.prefixes k).val.map Subtype.val := ha
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha'
  exact b.property

/-- The finite output of the transition on the window alone, expressed in the active alphabet. -/
def nextPrefix (w : tm.Window) (k : tm.K) : List (tm.Letter k) :=
  tm.activeStack (tm.stepOrStay w.toCfg)
    (tm.usesActiveLetters_stepOrStay _ w.usesActiveLetters_toCfg) k

/-- The next control is computed from the window. The rest of each stack is the output
prefix on that stack followed by its original suffix. -/
theorem stepOrStay_eq_append_nextPrefix (c : tm.Cfg) (hc : tm.UsesActiveLetters c) :
    tm.stepOrStay c =
      let w := ofCfg c hc
      let q := tm.stepOrStay w.toCfg
      { q with
        stk := fun k => (w.nextPrefix k).map Subtype.val ++ (c.stk k).drop tm.readDepth } := by
  have h : (ofCfg c hc).toCfg = ⟨c.l, c.var, fun k => (c.stk k).take tm.readDepth⟩ := by
    apply congrArg (fun stk => (⟨c.l, c.var, stk⟩ : tm.Cfg))
    funext k
    simp only [val_prefixes_ofCfg, List.map_take, activeStack, List.attachWith_map_subtype_val]
  simp only [nextPrefix, activeStack, List.attachWith_map_subtype_val, h]
  rcases c with ⟨_ | l, v, S⟩
  · -- A halted configuration stays fixed, leaving just the take/drop decomposition.
    apply congrArg (fun stk => (⟨none, v, stk⟩ : tm.Cfg))
    funext k
    exact (List.take_append_drop tm.readDepth (S k)).symm
  · exact TM2.stepAux_eq_window _ _ _ _ (tm.readDepth_stmt_le l)

/-- The new active-alphabet word is the output prefix followed by the original suffix. -/
theorem activeStack_stepOrStay (c : tm.Cfg) (hc : tm.UsesActiveLetters c) (k : tm.K) :
    tm.activeStack (tm.stepOrStay c) (tm.usesActiveLetters_stepOrStay c hc) k =
      (ofCfg c hc).nextPrefix k ++ (tm.activeStack c hc k).drop tm.readDepth := by
  apply List.map_injective_iff.mpr Subtype.val_injective
  have h := congrArg (fun q : tm.Cfg => q.stk k) (stepOrStay_eq_append_nextPrefix c hc)
  simpa only [activeStack, List.attachWith_map_subtype_val, List.map_append, List.map_drop] using h

end Window

/-- The largest output prefix length over all local windows and stacks. -/
noncomputable def maxNextPrefixLength (tm : FinTM2) [Finite (tm.Γ tm.k₁)] : ℕ :=
  let _ := Fintype.ofFinite tm.Window
  Finset.univ.sup fun w : tm.Window => Finset.univ.sup fun k => (w.nextPrefix k).length

/-- Each output prefix is bounded by the maximum over the finite set of local windows. -/
theorem length_nextPrefix_le {tm : FinTM2} [Finite (tm.Γ tm.k₁)]
    (w : tm.Window) (k : tm.K) : (w.nextPrefix k).length ≤ tm.maxNextPrefixLength := by
  let _ := Fintype.ofFinite tm.Window
  exact (Finset.le_sup (f := fun j => (w.nextPrefix j).length) (Finset.mem_univ k)).trans
    (Finset.le_sup (f := fun w' : tm.Window => Finset.univ.sup fun j =>
      (w'.nextPrefix j).length) (Finset.mem_univ w))

/-- Stack length grows by at most one maximal output prefix per extended transition. -/
theorem length_stk_iterate_stepOrStay_le (tm : FinTM2) [Finite (tm.Γ tm.k₁)]
    (x : List (tm.Γ tm.k₀)) (n : ℕ) (k : tm.K) :
    ((tm.stepOrStay^[n] (initList tm x)).stk k).length ≤ x.length + tm.maxNextPrefixLength * n := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply]
    obtain rfl | hk := eq_or_ne k tm.k₀
    · simp [initList]
    · simp [initList, hk]
  | succ n ih =>
    let c := tm.stepOrStay^[n] (initList tm x)
    have hc : tm.UsesActiveLetters c := tm.usesActiveLetters_iterate x n
    have hp := length_nextPrefix_le (Window.ofCfg c hc) k
    rw [Function.iterate_succ_apply', Window.stepOrStay_eq_append_nextPrefix c hc]
    simp only [List.length_append, List.length_map, List.length_drop, Nat.mul_succ]
    have hlen : (c.stk k).length ≤ x.length + tm.maxNextPrefixLength * n := ih
    omega

end Turing.FinTM2
