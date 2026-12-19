/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import Mathlib.Logic.Relation
public import TauCeti.Logic.Propositional.Clause
import Mathlib.Data.List.Nodup

/-!
# Abstract DPLL transitions and structural invariants

The Davis–Putnam–Logemann–Loveland procedure and its variants share a labelled transition
system. A running state stores a trail of marked literals and the current clause database.
The head of the trail is the most recent assignment. Backtracking and backjumping therefore
discard a prefix. Learning and forgetting can change the database, even when the trail stays
fixed.

All nine rules preserve two invariants. No two trail entries assign the same variable, and
variables of the trail and database come from the initial formula. The results apply to every
choice of allowed rules, including systems with restarts.

* `Trail.fst_mem_vars_iff` relates the freshness test to the two literal polarities.
* `Reachable.nodup_vars` shows that the variables on a reachable trail are distinct.
* `Reachable.mem_vars` and `Reachable.vars_subset` bound the variables of a reachable state.

## References

* R. Nieuwenhuis, A. Oliveras and C. Tinelli, *Solving SAT and SAT Modulo Theories:
  From an Abstract Davis–Putnam–Logemann–Loveland Procedure to DPLL(T)* (2006),
  Definitions 2.1, 2.4, 2.5, 2.14 and Lemma 2.7.
-/

public section

open Std.Sat (Literal)

namespace TauCeti.Propositional.DPLL

variable {V : Type*}

/-- Most recent literal first, with a true mark exactly for a decision. -/
abbrev Trail (V : Type*) := List (Literal V × Bool)

/-- Variables in trail order, retaining repetitions. -/
def Trail.vars (M : Trail V) : List V := M.map fun a => a.1.1

@[simp] theorem Trail.vars_nil : Trail.vars ([] : Trail V) = [] := (rfl)

@[simp] theorem Trail.vars_cons (a : Literal V × Bool) (M : Trail V) :
    Trail.vars (a :: M) = a.1.1 :: M.vars := (rfl)

@[simp] theorem Trail.vars_append (M N : Trail V) :
    Trail.vars (M ++ N) = M.vars ++ N.vars := List.map_append

@[simp] theorem Trail.length_vars (M : Trail V) : M.vars.length = M.length := by
  simp [Trail.vars]

theorem Trail.mem_vars {M : Trail V} {v : V} :
    v ∈ M.vars ↔ ∃ b d, ((v, b), d) ∈ M := by
  simp [Trail.vars]

/-- The failure state, or a trail and the current database of clauses. -/
inductive State (V : Type*)
  /-- A conflict with no remaining decision. -/
  | fail
  /-- A state carrying the current partial assignment and clauses. -/
  | run (M : Trail V) (F : CNF V)

/-- Labels of the nine abstract DPLL rules. -/
inductive Rule
  /-- Propagate from a clause with only one literal left to satisfy it. -/
  | unitPropagate
  /-- Set a pure literal to true. -/
  | pureLiteral
  /-- Choose a decision literal. -/
  | decide
  /-- Report failure. -/
  | fail
  /-- Reverse the last decision. -/
  | backtrack
  /-- Return to an earlier trail and propagate a consequence. -/
  | backjump
  /-- Add an entailed clause. -/
  | learn
  /-- Remove a redundant clause. -/
  | forget
  /-- Clear the trail. -/
  | restart
  deriving DecidableEq

/-- Classical DPLL with pure literals and chronological backtracking. -/
def classicalDPLL : Set Rule := {.unitPropagate, .pureLiteral, .decide, .fail, .backtrack}

/-- Basic DPLL with backjumping. -/
def basicDPLL : Set Rule := {.unitPropagate, .decide, .fail, .backjump}

/-- Conflict-driven clause learning with forgetting and restarts. -/
def cdcl : Set Rule := basicDPLL ∪ {.learn, .forget, .restart}

@[simp] theorem mem_classicalDPLL {r : Rule} :
    r ∈ classicalDPLL ↔ r = .unitPropagate ∨ r = .pureLiteral ∨ r = .decide ∨
      r = .fail ∨ r = .backtrack := Iff.rfl

@[simp] theorem mem_basicDPLL {r : Rule} :
    r ∈ basicDPLL ↔ r = .unitPropagate ∨ r = .decide ∨ r = .fail ∨ r = .backjump := Iff.rfl

@[simp] theorem mem_cdcl {r : Rule} :
    r ∈ cdcl ↔ r ∈ basicDPLL ∨ r = .learn ∨ r = .forget ∨ r = .restart := Iff.rfl

variable [DecidableEq V]

/-- The literals assigned true on the trail, forgetting order and decision marks. -/
def Trail.lits (M : Trail V) : Finset (Literal V) := (M.map Prod.fst).toFinset

@[simp] theorem Trail.lits_nil : Trail.lits ([] : Trail V) = ∅ := by simp [Trail.lits]

@[simp] theorem Trail.lits_cons (a : Literal V × Bool) (M : Trail V) :
    Trail.lits (a :: M) = insert a.1 M.lits := by simp [Trail.lits]

@[simp] theorem Trail.lits_append (M N : Trail V) :
    Trail.lits (M ++ N) = M.lits ∪ N.lits := by simp [Trail.lits]

theorem Trail.mem_lits {M : Trail V} {l : Literal V} :
    l ∈ M.lits ↔ ∃ b, (l, b) ∈ M := by
  simp [Trail.lits]

/-- A variable is assigned precisely when one of the two polarities occurs. -/
theorem Trail.fst_mem_vars_iff {M : Trail V} {l : Literal V} :
    l.1 ∈ M.vars ↔ l ∈ M.lits ∨ l.negate ∈ M.lits := by
  obtain ⟨v, b⟩ := l
  cases b <;> simp [Trail.mem_vars, Trail.mem_lits, Bool.exists_bool, or_comm]

/-- One labelled transition of abstract DPLL. A literal is undefined when its variable
does not occur on the trail. A clause is false when every literal has its opposite there. -/
inductive Step : Rule → State V → State V → Prop
  /-- Propagate the sole undefined literal of a clause whose other literals are false. -/
  | unitPropagate {M : Trail V} {F : CNF V} {C : Clause V} {l : Literal V} :
      C ∈ F → l ∈ C → (∀ k ∈ C, k ≠ l → k.negate ∈ M.lits) → l.1 ∉ M.vars →
      Step .unitPropagate (.run M F) (.run ((l, false) :: M) F)
  /-- Assign an occurring literal whose opposite occurs nowhere in the database. -/
  | pureLiteral {M : Trail V} {F : CNF V} {C : Clause V} {l : Literal V} :
      C ∈ F → l ∈ C → (∀ D ∈ F, l.negate ∉ D) → l.1 ∉ M.vars →
      Step .pureLiteral (.run M F) (.run ((l, false) :: M) F)
  /-- Decide a fresh variable of the database with either polarity. -/
  | decide {M : Trail V} {F : CNF V} {l : Literal V} :
      l.1 ∈ F.vars → l.1 ∉ M.vars → Step .decide (.run M F) (.run ((l, true) :: M) F)
  /-- Fail on a false clause when no decisions remain. -/
  | fail {M : Trail V} {F : CNF V} {C : Clause V} : C ∈ F → (∀ k ∈ C, k.negate ∈ M.lits) →
      (∀ a ∈ M, a.2 = false) → Step .fail (.run M F) .fail
  /-- Undo all assignments since the most recent decision and flip that decision. -/
  | backtrack {M N : Trail V} {F : CNF V} {C : Clause V} {l : Literal V} : C ∈ F →
      (∀ k ∈ C, k.negate ∈ Trail.lits (N ++ (l, true) :: M)) → (∀ a ∈ N, a.2 = false) →
      Step .backtrack (.run (N ++ (l, true) :: M) F) (.run ((l.negate, false) :: M) F)
  /-- Drop a decision and all newer assignments, then propagate from an entailed clause. -/
  | backjump {M N : Trail V} {F : CNF V} {C C' : Clause V} {l l' : Literal V} : C ∈ F →
      (∀ k ∈ C, k.negate ∈ Trail.lits (N ++ (l, true) :: M)) →
      Entails (F : Set (Clause V)) (insert l' C') → (∀ k ∈ C', k.negate ∈ M.lits) →
      l'.1 ∉ M.vars → (l'.1 ∈ F.vars ∨ l'.1 ∈ Trail.vars (N ++ (l, true) :: M)) →
      Step .backjump (.run (N ++ (l, true) :: M) F) (.run ((l', false) :: M) F)
  /-- Learn an entailed clause using only variables of the current state. -/
  | learn {M : Trail V} {F : CNF V} {C : Clause V} :
      (∀ v ∈ C.vars, v ∈ F.vars ∨ v ∈ M.vars) → Entails (F : Set (Clause V)) C →
      Step .learn (.run M F) (.run M (insert C F))
  /-- Forget a clause entailed by the remaining database. -/
  | forget {M : Trail V} {F : CNF V} {C : Clause V} : Entails (F : Set (Clause V)) C →
      Step .forget (.run M (insert C F)) (.run M F)
  /-- Restart with an empty trail and the same database. -/
  | restart {M : Trail V} {F : CNF V} : Step .restart (.run M F) (.run [] F)

/-- A transition allowed by the chosen set of rules. -/
def StepIn (R : Set Rule) (S T : State V) : Prop := ∃ r ∈ R, Step r S T

/-- Reachability starting with an empty trail and database `F`. -/
def Reachable (R : Set Rule) (F : CNF V) (S : State V) : Prop :=
  Relation.ReflTransGen (StepIn R) (.run [] F) S

/-- A state is final when no allowed rule applies. -/
def IsFinal (R : Set Rule) (S : State V) : Prop := ∀ T, ¬ StepIn R S T

variable {R : Set Rule} {S T : State V} {M N : Trail V} {F G : CNF V} {r : Rule}

theorem stepIn_iff : StepIn R S T ↔ ∃ r ∈ R, Step r S T := Iff.rfl

theorem reachable_iff :
    Reachable R F S ↔ Relation.ReflTransGen (StepIn R) (.run [] F) S := Iff.rfl

theorem isFinal_iff : IsFinal R S ↔ ∀ T, ¬ StepIn R S T := Iff.rfl

@[simp] theorem isFinal_fail : IsFinal R (.fail : State V) := by
  rw [isFinal_iff]
  intro T h
  obtain ⟨_, _, hs⟩ := stepIn_iff.mp h
  cases hs

@[simp] theorem reachable_initial : Reachable R F (.run [] F) := .refl

/-- A reachable state stays reachable after one permitted transition. -/
theorem Reachable.step (h : Reachable R F S) (hr : r ∈ R) (hst : Step r S T) :
    Reachable R F T := reachable_iff.mpr ((reachable_iff.mp h).tail (stepIn_iff.mpr ⟨r, hr, hst⟩))

private def Invariant (F : CNF V) : State V → Prop
  | .fail => True
  | .run M G => M.vars.Nodup ∧ (∀ v ∈ M.vars, v ∈ F.vars) ∧ G.vars ⊆ F.vars

private theorem invariant_cons {l : Literal V} {b : Bool} (h : Invariant F (.run M G))
    (hfresh : l.1 ∉ M.vars) (hl : l.1 ∈ F.vars) :
    Invariant F (.run ((l, b) :: M) G) := by
  obtain ⟨hd, hm, hg⟩ := h
  exact ⟨List.nodup_cons.mpr ⟨hfresh, hd⟩, List.forall_mem_cons.mpr ⟨hl, hm⟩, hg⟩

private theorem invariant_of_append (h : Invariant F (.run (N ++ M) G)) :
    Invariant F (.run M G) := by
  simp only [Invariant, Trail.vars_append] at h
  exact ⟨h.1.of_append_right, fun _ hv => h.2.1 _ (List.mem_append_right _ hv), h.2.2⟩

private theorem Step.invariant (hst : Step r S T) (h : Invariant F S) : Invariant F T := by
  cases hst with
  | unitPropagate hc hl _ hfresh | pureLiteral hc hl _ hfresh =>
    exact invariant_cons h hfresh (h.2.2 (CNF.subset_vars_of_mem hc (Clause.mem_vars_of_mem hl)))
  | decide hl hfresh => exact invariant_cons h hfresh (h.2.2 hl)
  | fail => trivial
  | backtrack =>
    -- Flipping the decision changes its polarity and mark but preserves its variable.
    simpa only [Invariant, Trail.vars_cons, Literal.negate_fst] using invariant_of_append h
  | backjump _ _ _ _ hfresh hl =>
    have hm := invariant_of_append h
    refine invariant_cons ?_ hfresh (hl.elim (fun hv => h.2.2 hv) (h.2.1 _))
    exact ⟨(List.nodup_cons.mp hm.1).2, (List.forall_mem_cons.mp hm.2.1).2, hm.2.2⟩
  | learn hc _ =>
    refine ⟨h.1, h.2.1, ?_⟩
    rw [CNF.vars_insert]
    exact Finset.union_subset (fun v hv => (hc v hv).elim (fun ht => h.2.2 ht) (h.2.1 v)) h.2.2
  | forget =>
    exact ⟨h.1, h.2.1, (CNF.vars_mono (Finset.subset_insert _ _)).trans h.2.2⟩
  | restart => exact ⟨List.nodup_nil, by simp, h.2.2⟩

private theorem Reachable.invariant (h : Reachable R F S) : Invariant F S := by
  rw [reachable_iff] at h
  induction h with
  | refl => simp [Invariant]
  | tail _ hst ih =>
    obtain ⟨_, _, hs⟩ := stepIn_iff.mp hst
    exact hs.invariant ih

/-- No reachable trail assigns a variable twice, even with opposite polarities. -/
theorem Reachable.nodup_vars (h : Reachable R F (.run M G)) : M.vars.Nodup :=
  h.invariant.1

/-- Every assignment is to a variable of the original formula. -/
theorem Reachable.mem_vars (h : Reachable R F (.run M G)) {v : V} (hv : v ∈ M.vars) :
    v ∈ F.vars := h.invariant.2.1 v hv

/-- Learning and forgetting cannot introduce variables outside the initial formula. -/
theorem Reachable.vars_subset (h : Reachable R F (.run M G)) : G.vars ⊆ F.vars :=
  h.invariant.2.2

end TauCeti.Propositional.DPLL
