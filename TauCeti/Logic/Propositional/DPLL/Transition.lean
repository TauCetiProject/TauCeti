/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Relation
public import TauCeti.Logic.Propositional.Clause

/-!
# Abstract DPLL and CDCL transition systems

This file defines the abstract transition systems for backtracking propositional search with and
without clause learning, following Nieuwenhuis, Oliveras and Tinelli (2006).

A **trail** `Trail V` is a list of marked literals stored most recent first, where the mark `true`
identifies a decision literal and `false` a non-decision literal. A **state** `State V` is either
the failure state `fail` or a running state `run M F` (written `M ‖ F` in prose) pairing a trail
`M` with a formula `F` in conjunctive normal form.

The transition relation `Step : Rule → State V → State V → Prop` has nine rules:
`unitPropagate`, `pureLiteral`, `decide`, `fail`, `backtrack`, `backjump`, `learn`, `forget` and
`restart`. Combining subsets of these rules yields the systems `classicalDPLL`, `basicDPLL` and
`cdcl`, together with one-step transitions `StepIn`, reachability `Reachable` from the empty trail,
and finality `IsFinal`.

We establish the structural and semantic-formula invariants preserved by all nine rules: variables
never grow along transitions, formulas retain the same models across every step (and are unchanged
when `learn` and `forget` are absent), and trails starting with distinct variables—in particular
every trail reachable from the empty trail—contain no literal twice and no literal together with
its negation, hence have length at most the number of variables of the initial formula.

## Main definitions

* `TauCeti.Propositional.Rule`: the nine transition rule names.
* `TauCeti.Propositional.Trail V`: trails of marked literals, most recent first, with
  `TauCeti.Propositional.Trail.lits` and `TauCeti.Propositional.Trail.vars`.
* `TauCeti.Propositional.State V`: states `fail` and `run M F`, with
  `TauCeti.Propositional.State.vars`.
* `TauCeti.Propositional.Step`: the single-step transition relation indexed by `Rule`.
* `TauCeti.Propositional.classicalDPLL`, `TauCeti.Propositional.basicDPLL`,
  `TauCeti.Propositional.cdcl`: the standard rule sets.
* `TauCeti.Propositional.StepIn`, `TauCeti.Propositional.Reachable`,
  `TauCeti.Propositional.IsFinal`: single-step transitions in a rule set, reachability from the
  initial state `run [] F`, and finality.

## Main results

* `TauCeti.Propositional.Trail.nodup_map_vars_iff_lits`: a trail has pairwise distinct variables
  exactly when it contains no literal twice and no literal together with its negation.
* `TauCeti.Propositional.Step.vars_subset`, `TauCeti.Propositional.Reachable.vars_trail_subset`,
  `TauCeti.Propositional.Reachable.vars_formula_subset`: every variable of the trail and of the
  formula in a reachable state occurs in the initial formula.
* `TauCeti.Propositional.Step.nodup_map_vars`, `TauCeti.Propositional.Reachable.nodup_lits`,
  `TauCeti.Propositional.Reachable.negate_notMem_lits`: every reachable trail contains no literal
  twice and no literal together with its negation.
* `TauCeti.Propositional.Reachable.length_le_card_vars`: the length of a reachable trail is at
  most the number of variables of the initial formula.
* `TauCeti.Propositional.reflTransGen_run_induction`,
  `TauCeti.Propositional.Reachable.run_induction`: induction principles on multi-step derivations
  and reachable running states.
* `TauCeti.Propositional.Step.models_iff`, `TauCeti.Propositional.Reachable.models_iff`: every
  transition preserves the models of the formula.
* `TauCeti.Propositional.Reachable.formula_eq`: derivations without `learn` or `forget` leave the
  formula unchanged.

## References

* R. Nieuwenhuis, A. Oliveras and C. Tinelli, *Solving SAT and SAT modulo theories: from an
  abstract Davis–Putnam–Logemann–Loveland procedure to DPLL(T)*, J. ACM **53** (2006),
  937–977, Definitions 2.1, 2.4, 2.5 and 2.14, Lemma 2.7.
-/

public section

namespace TauCeti.Propositional

/-- The names of the nine transition rules of abstract DPLL and CDCL. -/
inductive Rule : Type
  /-- Assert the remaining literal of a clause whose other literals are false in the trail. -/
  | unitPropagate
  /-- Assert a literal occurring in the formula whose negation occurs in no clause. -/
  | pureLiteral
  /-- Guess an unassigned variable of the formula as a decision literal. -/
  | decide
  /-- Enter `fail` when a clause is falsified and the trail has no decision literal. -/
  | fail
  /-- Undo back to the most recent decision literal and assert its negation. -/
  | backtrack
  /-- Undo back to some decision literal and assert an entailed literal over a falsified prefix. -/
  | backjump
  /-- Add an entailed clause whose variables already occur in the formula or trail. -/
  | learn
  /-- Remove a clause entailed by the remaining clauses of the formula. -/
  | forget
  /-- Clear the trail while preserving the current formula. -/
  | restart
  deriving DecidableEq

/-- A **trail** is a list of marked literals, most recent first; the mark `true` indicates a
decision literal and `false` a non-decision literal. -/
abbrev Trail (V : Type*) : Type _ := List (Literal V × Bool)

/-- A **state** of the abstract transition system is either `fail` or a running state `run M F`
(written `M ‖ F` in prose) combining a trail `M` and a formula `F`. -/
inductive State (V : Type*) : Type _
  /-- The failure state. -/
  | fail
  /-- A running state with trail `M` and formula `F`. -/
  | run (M : Trail V) (F : CNF V)

variable {V : Type*}

/-! ### Trails -/

namespace Trail

/-- The finite set of literals occurring on a trail. -/
def lits [DecidableEq V] (M : Trail V) : Finset (Literal V) :=
  (M.map Prod.fst).toFinset

/-- The finite set of variables occurring on a trail. -/
def vars [DecidableEq V] (M : Trail V) : Finset V :=
  M.lits.image Prod.fst

section Basic

variable [DecidableEq V] {M N : Trail V} {l : Literal V} {v : V}

theorem mem_lits_iff_mem_map : l ∈ M.lits ↔ l ∈ M.map Prod.fst :=
  List.mem_toFinset

@[simp]
theorem mem_lits : l ∈ M.lits ↔ ∃ b, (l, b) ∈ M := by
  simp [lits]

theorem mem_lits_of_mem {b : Bool} (h : (l, b) ∈ M) : l ∈ M.lits :=
  mem_lits.mpr ⟨b, h⟩

@[simp]
theorem lits_nil : Trail.lits ([] : Trail V) = ∅ := by
  simp [lits]

@[simp]
theorem lits_cons (a : Literal V × Bool) (M : Trail V) :
    Trail.lits (a :: M) = insert a.fst M.lits := by
  simp [lits]

@[simp]
theorem lits_append (M N : Trail V) : Trail.lits (M ++ N) = M.lits ∪ N.lits := by
  simp [lits]

theorem vars_eq_image_lits (M : Trail V) : M.vars = M.lits.image Prod.fst := by rfl

theorem vars_eq_toFinset_map (M : Trail V) : M.vars = (M.map fun a ↦ a.fst.fst).toFinset := by
  ext x
  simp [vars, lits]

theorem mem_vars_iff_mem_map : v ∈ M.vars ↔ v ∈ M.map fun a ↦ a.fst.fst := by
  rw [vars_eq_toFinset_map, List.mem_toFinset]

@[simp]
theorem mem_vars : v ∈ M.vars ↔ ∃ b, (v, b) ∈ M.lits := by
  simp [vars]

theorem mem_vars_of_mem_lits (hl : l ∈ M.lits) : l.fst ∈ M.vars :=
  mem_vars.mpr ⟨l.snd, hl⟩

/-- A literal's variable occurs on a trail exactly when the literal or its negation does. -/
theorem fst_mem_vars_iff : l.fst ∈ M.vars ↔ l ∈ M.lits ∨ l.negate ∈ M.lits := by
  obtain ⟨x, b⟩ := l
  simp only [mem_vars, Literal.negate_mk]
  constructor
  · rintro ⟨c, hc⟩
    cases b <;> cases c <;> simp_all
  · rintro (h | h)
    · exact ⟨b, h⟩
    · exact ⟨!b, h⟩

/-- A literal is undefined in a trail exactly when its variable does not occur on the trail. -/
theorem fst_notMem_vars_iff : l.fst ∉ M.vars ↔ l ∉ M.lits ∧ l.negate ∉ M.lits := by
  rw [fst_mem_vars_iff, not_or]

@[simp]
theorem vars_nil : Trail.vars ([] : Trail V) = ∅ := by
  simp [vars]

@[simp]
theorem vars_cons (a : Literal V × Bool) (M : Trail V) :
    Trail.vars (a :: M) = insert a.fst.fst M.vars := by
  simp [vars]

@[simp]
theorem vars_append (M N : Trail V) : Trail.vars (M ++ N) = M.vars ∪ N.vars := by
  simp [vars, Finset.image_union]

end Basic

/-- A list of literals has pairwise distinct variables exactly when it has no duplicate literals
and contains no literal together with its negation. -/
private theorem nodup_map_fst_lits_iff {L : List (Literal V)} :
    (L.map Prod.fst).Nodup ↔ L.Nodup ∧ ∀ l ∈ L, l.negate ∉ L := by
  induction L with
  | nil => simp
  | cons l L ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, ih, List.mem_cons, forall_eq_or_imp,
      not_or]
    constructor
    · rintro ⟨hnot, hnod, hcons⟩
      refine ⟨⟨fun hl ↦ hnot ⟨l, hl, rfl⟩, hnod⟩,
        ⟨fun h ↦ by rcases l with ⟨_, _ | _⟩ <;> simp [Literal.negate] at h,
          fun hl ↦ hnot ⟨l.negate, hl, Literal.negate_fst l⟩⟩,
        fun k hk ↦ ⟨fun heq ↦ hnot ⟨k, hk, by rw [← Literal.negate_fst k, ← heq]⟩,
          hcons k hk⟩⟩
    · rintro ⟨⟨hlL, hnod⟩, ⟨_, hnlL⟩, hcons⟩
      refine ⟨?_, hnod, fun k hk ↦ (hcons k hk).right⟩
      rintro ⟨⟨v, c⟩, hk, hvf⟩
      obtain ⟨u, b⟩ := l
      cases hvf
      cases b <;> cases c
      · exact hlL hk
      · exact hnlL hk
      · exact hnlL hk
      · exact hlL hk

/-- A trail has pairwise distinct variables exactly when its list of literals has no duplicates and
contains no literal together with its negation. -/
theorem nodup_map_vars_iff {M : Trail V} :
    (M.map fun a ↦ a.fst.fst).Nodup ↔
      (M.map Prod.fst).Nodup ∧ ∀ l ∈ M.map Prod.fst, l.negate ∉ M.map Prod.fst := by
  simpa [List.map_map, Function.comp_def] using (nodup_map_fst_lits_iff (L := M.map Prod.fst))

/-- A trail has pairwise distinct variables exactly when it contains no literal twice and no
literal together with its negation. -/
theorem nodup_map_vars_iff_lits [DecidableEq V] {M : Trail V} :
    (M.map fun a ↦ a.fst.fst).Nodup ↔
      (M.map Prod.fst).Nodup ∧ ∀ l ∈ M.lits, l.negate ∉ M.lits := by
  simpa only [mem_lits_iff_mem_map] using (nodup_map_vars_iff (M := M))

/-- A trail with pairwise distinct variables contains no literal twice. -/
theorem nodup_lits_of_nodup_map_vars {M : Trail V}
    (h : (M.map fun a ↦ a.fst.fst).Nodup) : (M.map Prod.fst).Nodup :=
  (nodup_map_vars_iff.mp h).left

/-- A trail with pairwise distinct variables contains no literal together with its negation. -/
theorem negate_notMem_lits_of_nodup_map_vars [DecidableEq V] {M : Trail V} {l : Literal V}
    (h : (M.map fun a ↦ a.fst.fst).Nodup) (hl : l ∈ M.lits) : l.negate ∉ M.lits :=
  (nodup_map_vars_iff_lits.mp h).right l hl

/-- A trail without repeated literals has length equal to the cardinality of its literal set. -/
theorem length_eq_card_lits [DecidableEq V] {M : Trail V} (h : (M.map Prod.fst).Nodup) :
    M.length = M.lits.card := by
  rw [lits, List.toFinset_card_of_nodup h, List.length_map]

/-- A trail with pairwise distinct variables has length equal to the cardinality of its variable
set. -/
theorem length_eq_card_vars [DecidableEq V] {M : Trail V}
    (h : (M.map fun a ↦ a.fst.fst).Nodup) : M.length = M.vars.card := by
  rw [vars_eq_toFinset_map, List.toFinset_card_of_nodup h, List.length_map]

end Trail

/-! ### States and transition rules -/

namespace State

/-- The variables occurring in the trail or formula of a state (`∅` for `fail`). -/
def vars [DecidableEq V] : State V → Finset V
  | .fail => ∅
  | .run M F => M.vars ∪ F.vars

@[simp]
theorem vars_fail [DecidableEq V] : (State.fail : State V).vars = ∅ := by rfl

@[simp]
theorem vars_run [DecidableEq V] (M : Trail V) (F : CNF V) :
    (State.run M F).vars = M.vars ∪ F.vars := by rfl

end State

/-- The single-step transition relation of abstract DPLL and CDCL, indexed by the nine rules.
Trails are stored most recent literal first. -/
inductive Step [DecidableEq V] : Rule → State V → State V → Prop
  /-- Unit propagation: assert `l ∈ C ∈ F` when all other literals are false and `l` is undef. -/
  | unitPropagate {M : Trail V} {F : CNF V} {C : Clause V} {l : Literal V} :
      C ∈ F → l ∈ C → (∀ k ∈ C, k ≠ l → k.negate ∈ M.lits) → l ∉ M.lits → l.negate ∉ M.lits →
      Step .unitPropagate (.run M F) (.run ((l, false) :: M) F)
  /-- Pure literal: assert `l ∈ C ∈ F` when `l.negate` is absent from `F` and `l` is undef. -/
  | pureLiteral {M : Trail V} {F : CNF V} {C : Clause V} {l : Literal V} :
      C ∈ F → l ∈ C → (∀ D ∈ F, l.negate ∉ D) → l ∉ M.lits → l.negate ∉ M.lits →
      Step .pureLiteral (.run M F) (.run ((l, false) :: M) F)
  /-- Decision: assert `l` as a decision literal when `l.fst ∈ F.vars` and `l` is undefined. -/
  | decide {M : Trail V} {F : CNF V} {l : Literal V} :
      l.fst ∈ F.vars → l ∉ M.lits → l.negate ∉ M.lits →
      Step .decide (.run M F) (.run ((l, true) :: M) F)
  /-- Failure: enter `fail` when a clause of `F` is false in `M` and `M` has no decision. -/
  | fail {M : Trail V} {F : CNF V} {C : Clause V} :
      C ∈ F → (∀ k ∈ C, k.negate ∈ M.lits) → (∀ a ∈ M, a.snd = false) →
      Step .fail (.run M F) .fail
  /-- Backtrack: undo to the most recent decision `(l, true)` and assert `l.negate`. -/
  | backtrack {M N : Trail V} {F : CNF V} {C : Clause V} {l : Literal V} :
      C ∈ F → (∀ k ∈ C, k.negate ∈ Trail.lits (N ++ (l, true) :: M)) → (∀ a ∈ N, a.snd = false) →
      Step .backtrack (.run (N ++ (l, true) :: M) F) (.run ((l.negate, false) :: M) F)
  /-- Backjump: undo to some decision `(l, true)` and assert an entailed literal `l'`. -/
  | backjump {M N : Trail V} {F : CNF V} {C C' : Clause V} {l l' : Literal V} :
      C ∈ F → (∀ k ∈ C, k.negate ∈ Trail.lits (N ++ (l, true) :: M)) →
      Entails (F : Set (Clause V)) (insert l' C') → (∀ k ∈ C', k.negate ∈ M.lits) →
      l' ∉ M.lits → l'.negate ∉ M.lits →
      (l'.fst ∈ F.vars ∨ l'.fst ∈ (Trail.lits (N ++ (l, true) :: M)).image Prod.fst) →
      Step .backjump (.run (N ++ (l, true) :: M) F) (.run ((l', false) :: M) F)
  /-- Learn: add an entailed clause whose variables occur in `F` or `M`. -/
  | learn {M : Trail V} {F : CNF V} {C : Clause V} :
      C.vars ⊆ F.vars ∪ M.lits.image Prod.fst → Entails (F : Set (Clause V)) C →
      Step .learn (.run M F) (.run M (insert C F))
  /-- Forget: remove a clause entailed by the remaining formula. -/
  | forget {M : Trail V} {F : CNF V} {C : Clause V} :
      Entails (F : Set (Clause V)) C → Step .forget (.run M (insert C F)) (.run M F)
  /-- Restart: clear the trail while keeping the formula. -/
  | restart {M : Trail V} {F : CNF V} : Step .restart (.run M F) (.run [] F)

/-- The **Classical DPLL** rule set: `unitPropagate`, `pureLiteral`, `decide`, `fail` and
`backtrack`. -/
def classicalDPLL : Set Rule :=
  {.unitPropagate, .pureLiteral, .decide, .fail, .backtrack}

/-- The **Basic DPLL** rule set: `unitPropagate`, `decide`, `fail` and `backjump`. -/
def basicDPLL : Set Rule :=
  {.unitPropagate, .decide, .fail, .backjump}

/-- The **CDCL** rule set: Basic DPLL together with `learn`, `forget` and `restart`. -/
def cdcl : Set Rule :=
  basicDPLL ∪ {.learn, .forget, .restart}

/-- Basic DPLL is contained in CDCL. -/
theorem basicDPLL_subset_cdcl : basicDPLL ⊆ cdcl :=
  Set.subset_union_left

/-- One transition step by some rule in `R`. -/
def StepIn [DecidableEq V] (R : Set Rule) (S T : State V) : Prop :=
  ∃ r ∈ R, Step r S T

/-- The state `S` is reachable from `run [] F` by rules of `R`. -/
def Reachable [DecidableEq V] (R : Set Rule) (F : CNF V) (S : State V) : Prop :=
  Relation.ReflTransGen (StepIn R) (.run [] F) S

/-- No rule of `R` applies to `S`. -/
def IsFinal [DecidableEq V] (R : Set Rule) (S : State V) : Prop :=
  ∀ T, ¬ StepIn R S T

/-! ### Basic transition properties -/

section BasicStep

variable [DecidableEq V] {R R' : Set Rule} {r : Rule} {S T : State V}
  {F G : CNF V} {M : Trail V}

/-- No transition leaves `fail`. -/
theorem not_step_fail (r : Rule) (T : State V) : ¬ Step r .fail T := by
  intro h
  cases h

/-- The source state of any transition is not `fail`. -/
theorem Step.ne_fail_left (h : Step r S T) : S ≠ .fail := by
  rintro rfl
  exact not_step_fail r T h

/-- Every transition starts from a running state. -/
theorem Step.exists_run_left (h : Step r S T) : ∃ M F, S = .run M F := by
  cases S with
  | fail => exact (not_step_fail r T h).elim
  | run M F => exact ⟨M, F, rfl⟩

/-- Learning a clause already in the formula is a self-loop. -/
theorem Step.learn_self {C : Clause V} (hC : C ∈ F) : Step .learn (.run M F) (.run M F) := by
  have hstep : Step .learn (.run M F) (.run M (insert C F)) :=
    .learn ((CNF.subset_vars_of_mem hC).trans Finset.subset_union_left)
      (entails_of_mem (Finset.mem_coe.mpr hC))
  rwa [Finset.insert_eq_of_mem hC] at hstep

/-- Forgetting a clause already in the remaining formula is a self-loop. -/
theorem Step.forget_self {C : Clause V} (hC : C ∈ F) : Step .forget (.run M F) (.run M F) := by
  have hstep : Step .forget (.run M (insert C F)) (.run M F) :=
    .forget (entails_of_mem (Finset.mem_coe.mpr hC))
  rwa [Finset.insert_eq_of_mem hC] at hstep

/-- Restarting from the empty trail is a self-loop. -/
theorem Step.restart_nil (F : CNF V) : Step .restart (.run [] F) (.run [] F) :=
  .restart

/-- If the empty clause belongs to `F`, then `fail` applies immediately to `run [] F`. -/
theorem step_fail_of_empty_mem (h : ∅ ∈ F) : Step .fail (.run [] F) .fail :=
  .fail h (by simp) (by simp)

/-- A `backtrack` step requires a decision literal on the trail. -/
theorem Step.exists_decision_of_backtrack (h : Step .backtrack (.run M F) T) :
    ∃ l, (l, true) ∈ M := by
  cases h with
  | @backtrack _ _ _ _ l _ _ _ => exact ⟨l, by simp⟩

/-- A `backjump` step requires a decision literal on the trail. -/
theorem Step.exists_decision_of_backjump (h : Step .backjump (.run M F) T) :
    ∃ l, (l, true) ∈ M := by
  cases h with
  | @backjump _ _ _ _ _ l _ _ _ _ _ _ _ _ => exact ⟨l, by simp⟩

/-- Any conflict rule (`fail`, `backtrack`, `backjump`) requires a clause falsified by the trail. -/
theorem Step.exists_false_clause_of_conflict
    (hr : r = .fail ∨ r = .backtrack ∨ r = .backjump) (h : Step r (.run M F) T) :
    ∃ C ∈ F, ∀ k ∈ C, k.negate ∈ M.lits := by
  rcases hr with rfl | rfl | rfl
  · cases h with | fail hC hf _ => exact ⟨_, hC, hf⟩
  · cases h with | backtrack hC hf _ => exact ⟨_, hC, hf⟩
  · cases h with | backjump hC hf _ _ _ _ _ => exact ⟨_, hC, hf⟩

/-- Any trail-extending rule (`unitPropagate`, `pureLiteral`, `decide`) requires an unassigned
variable of the formula. -/
theorem Step.exists_unassigned_var_of_extend
    (hr : r = .unitPropagate ∨ r = .pureLiteral ∨ r = .decide) (h : Step r (.run M F) T) :
    ∃ v ∈ F.vars, v ∉ M.vars := by
  rcases hr with rfl | rfl | rfl
  · cases h with
    | unitPropagate hC hl _ h1 h2 =>
      exact ⟨_, CNF.subset_vars_of_mem hC (Clause.mem_vars_of_mem hl),
        Trail.fst_notMem_vars_iff.mpr ⟨h1, h2⟩⟩
  · cases h with
    | pureLiteral hC hl _ h1 h2 =>
      exact ⟨_, CNF.subset_vars_of_mem hC (Clause.mem_vars_of_mem hl),
        Trail.fst_notMem_vars_iff.mpr ⟨h1, h2⟩⟩
  · cases h with
    | decide hv h1 h2 =>
      exact ⟨_, hv, Trail.fst_notMem_vars_iff.mpr ⟨h1, h2⟩⟩

theorem stepIn_iff : StepIn R S T ↔ ∃ r ∈ R, Step r S T := Iff.rfl

theorem Step.stepIn (hr : r ∈ R) (h : Step r S T) : StepIn R S T := ⟨r, hr, h⟩

/-- `StepIn` is monotone in the rule set. -/
theorem StepIn.mono (h : StepIn R S T) (hR : R ⊆ R') : StepIn R' S T :=
  let ⟨r, hr, hstep⟩ := h
  ⟨r, hR hr, hstep⟩

theorem stepIn_univ_iff : StepIn Set.univ S T ↔ ∃ r, Step r S T := by
  simp [StepIn]

/-- No step in any rule set leaves `fail`. -/
theorem not_stepIn_fail (R : Set Rule) (T : State V) : ¬ StepIn R .fail T :=
  fun ⟨r, _, h⟩ ↦ not_step_fail r T h

/-- The initial state `run [] F` is reachable in zero steps. -/
theorem Reachable.refl (R : Set Rule) (F : CNF V) : Reachable R F (.run [] F) :=
  Relation.ReflTransGen.refl

/-- Extending a reachable derivation by one step in `R` yields a reachable state. -/
theorem Reachable.step (h : Reachable R F S) (hST : StepIn R S T) : Reachable R F T :=
  h.tail hST

/-- Extending a reachable derivation by a single rule in `R` yields a reachable state. -/
theorem Reachable.step_rule (h : Reachable R F S) (hr : r ∈ R) (hST : Step r S T) :
    Reachable R F T :=
  h.tail (hST.stepIn hr)

/-- Reachability is closed under multi-step derivations. -/
theorem Reachable.trans (h : Reachable R F S)
    (hST : Relation.ReflTransGen (StepIn R) S T) : Reachable R F T :=
  Relation.ReflTransGen.trans h hST

/-- Reachability is monotone in the rule set. -/
theorem Reachable.mono (h : Reachable R F S) (hR : R ⊆ R') : Reachable R' F S :=
  Relation.ReflTransGen.mono (fun _ _ hstep ↦ hstep.mono hR) _ _ h

/-- Any derivation starting from `fail` stays at `fail`. -/
theorem eq_fail_of_reflTransGen_fail (h : Relation.ReflTransGen (StepIn R) .fail T) :
    T = .fail := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep _ => exact (not_stepIn_fail R _ hstep).elim

theorem isFinal_iff : IsFinal R S ↔ ∀ T, ¬ StepIn R S T := Iff.rfl

theorem isFinal_iff_forall_step : IsFinal R S ↔ ∀ r ∈ R, ∀ T, ¬ Step r S T := by
  simp only [IsFinal, StepIn, not_exists, not_and]
  exact ⟨fun h r hr T ↦ h T r hr, fun h T r hr ↦ h r hr T⟩

/-- The failure state is final for every rule set. -/
theorem isFinal_fail (R : Set Rule) : IsFinal R (.fail : State V) :=
  fun T ↦ not_stepIn_fail R T

/-- Finality is antitone in the rule set. -/
theorem IsFinal.mono (h : IsFinal R' S) (hR : R ⊆ R') : IsFinal R S :=
  fun T hstep ↦ h T (hstep.mono hR)

theorem IsFinal.not_step (h : IsFinal R S) (hr : r ∈ R) (T : State V) : ¬ Step r S T :=
  fun hstep ↦ h T (hstep.stepIn hr)

/-- No multi-step derivation can leave a final state. -/
theorem IsFinal.eq_of_reflTransGen (h : IsFinal R S)
    (hST : Relation.ReflTransGen (StepIn R) S T) : T = S := by
  cases hST using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep _ => exact (h _ hstep).elim

/-- No running state is final for a rule set containing `restart`. -/
theorem not_isFinal_run_of_restart_mem (hR : .restart ∈ R) (M : Trail V) (F : CNF V) :
    ¬ IsFinal R (.run M F) :=
  fun h ↦ h (.run [] F) (Step.restart.stepIn hR)

/-- A running state is final for `classicalDPLL ∪ basicDPLL` whenever every variable of the
formula is assigned on the trail and no clause of the formula is falsified by the trail. -/
theorem isFinal_classicalDPLL_union_basicDPLL_of_vars_subset
    (hvars : F.vars ⊆ M.vars) (hnoFalse : ∀ C ∈ F, ¬ ∀ k ∈ C, k.negate ∈ M.lits) :
    IsFinal (classicalDPLL ∪ basicDPLL) (.run M F) := by
  intro T ⟨r, hr, hstep⟩
  have hmem : (r = .unitPropagate ∨ r = .pureLiteral ∨ r = .decide) ∨
      (r = .fail ∨ r = .backtrack ∨ r = .backjump) := by
    rcases hr with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;> tauto
  rcases hmem with hext | hconf
  · obtain ⟨v, hv, hnv⟩ := hstep.exists_unassigned_var_of_extend hext
    exact hnv (hvars hv)
  · obtain ⟨C, hC, hf⟩ := hstep.exists_false_clause_of_conflict hconf
    exact hnoFalse C hC hf

/-- The initial state of the empty formula is final for `classicalDPLL ∪ basicDPLL`. -/
theorem isFinal_run_nil_empty :
    IsFinal (classicalDPLL ∪ basicDPLL) (.run [] (∅ : CNF V)) :=
  isFinal_classicalDPLL_union_basicDPLL_of_vars_subset (by simp) (by simp)

end BasicStep

/-! ### Structural and formula invariants -/

section Invariants

variable [DecidableEq V] {R : Set Rule} {r : Rule} {S T : State V}
  {F F' G : CNF V} {M M' M₀ : Trail V}

/-- Every single step by any of the nine rules preserves or shrinks the set of occurring
variables. -/
theorem Step.vars_subset (h : Step r S T) : T.vars ⊆ S.vars := by
  cases h with
  | unitPropagate hC hl _ _ _ =>
    simp only [State.vars_run, Trail.vars_cons, Finset.union_subset_iff, Finset.insert_subset_iff]
    exact ⟨⟨Finset.mem_union_right _ (CNF.subset_vars_of_mem hC (Clause.mem_vars_of_mem hl)),
      Finset.subset_union_left⟩, Finset.subset_union_right⟩
  | pureLiteral hC hl _ _ _ =>
    simp only [State.vars_run, Trail.vars_cons, Finset.union_subset_iff, Finset.insert_subset_iff]
    exact ⟨⟨Finset.mem_union_right _ (CNF.subset_vars_of_mem hC (Clause.mem_vars_of_mem hl)),
      Finset.subset_union_left⟩, Finset.subset_union_right⟩
  | decide hv _ _ =>
    simp only [State.vars_run, Trail.vars_cons, Finset.union_subset_iff, Finset.insert_subset_iff]
    exact ⟨⟨Finset.mem_union_right _ hv, Finset.subset_union_left⟩, Finset.subset_union_right⟩
  | fail _ _ _ => exact Finset.empty_subset _
  | backtrack _ _ _ =>
    simp only [State.vars_run, Trail.vars_cons, Trail.vars_append, Literal.negate_fst,
      Finset.union_subset_iff, Finset.insert_subset_iff]
    refine ⟨⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)),
      fun v hv ↦ Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem hv))⟩,
      Finset.subset_union_right⟩
  | backjump _ _ _ _ _ _ hv =>
    simp only [State.vars_run, Trail.vars_cons, Trail.vars_append, Finset.union_subset_iff,
      Finset.insert_subset_iff]
    refine ⟨⟨?_, fun v hv ↦ Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_insert_of_mem hv))⟩, Finset.subset_union_right⟩
    rcases hv with hv | hv
    · exact Finset.mem_union_right _ hv
    · rw [← Trail.vars_eq_image_lits] at hv
      exact Finset.mem_union_left _ (by simpa [Trail.vars_append, Trail.vars_cons] using hv)
  | learn hC _ =>
    simp only [State.vars_run, CNF.vars_insert, Finset.union_subset_iff]
    refine ⟨Finset.subset_union_left, ?_, Finset.subset_union_right⟩
    exact hC.trans (by rw [Finset.union_comm]; exact subset_rfl)
  | forget _ =>
    simp only [State.vars_run, CNF.vars_insert]
    exact Finset.union_subset_union_right Finset.subset_union_right
  | restart =>
    simp only [State.vars_run, Trail.vars_nil, Finset.empty_union]
    exact Finset.subset_union_right

/-- Every step in any rule set preserves or shrinks the set of occurring variables. -/
theorem StepIn.vars_subset (h : StepIn R S T) : T.vars ⊆ S.vars :=
  let ⟨_, _, hstep⟩ := h
  hstep.vars_subset

/-- Multi-step derivations preserve or shrink the set of occurring variables. -/
theorem vars_subset_of_reflTransGen (h : Relation.ReflTransGen (StepIn R) S T) :
    T.vars ⊆ S.vars := by
  induction h with
  | refl => exact subset_rfl
  | tail _ hstep ih => exact hstep.vars_subset.trans ih

/-- Every variable occurring in a reachable state occurs in the initial formula. -/
theorem Reachable.vars_subset (h : Reachable R F S) : S.vars ⊆ F.vars := by
  simpa [State.vars_run] using vars_subset_of_reflTransGen h

/-- Every variable on the trail of a reachable state occurs in the initial formula. -/
theorem Reachable.vars_trail_subset (h : Reachable R F (.run M G)) : M.vars ⊆ F.vars :=
  Finset.subset_union_left.trans h.vars_subset

/-- Every literal on the trail of a reachable state has its variable in the initial formula. -/
theorem Reachable.mem_vars_of_mem_lits {l : Literal V} (h : Reachable R F (.run M G))
    (hl : l ∈ M.lits) : l.fst ∈ F.vars :=
  h.vars_trail_subset (Trail.mem_vars_of_mem_lits hl)

/-- Every variable in the formula of a reachable state occurs in the initial formula. -/
theorem Reachable.vars_formula_subset (h : Reachable R F (.run M G)) : G.vars ⊆ F.vars :=
  Finset.subset_union_right.trans h.vars_subset

/-- Induction on a multi-step derivation between running states: because no transition leaves
`fail`, every intermediate state along the derivation is a running state. -/
theorem reflTransGen_run_induction {P : Trail V → CNF V → Prop}
    (h : Relation.ReflTransGen (StepIn R) (.run M₀ F) (.run M G))
    (hbase : P M₀ F)
    (hstep : ∀ ⦃r M₁ F₁ M₂ F₂⦄, r ∈ R → Step r (.run M₁ F₁) (.run M₂ F₂) → P M₁ F₁ → P M₂ F₂) :
    P M G := by
  suffices ∀ S T, Relation.ReflTransGen (StepIn R) S T →
      ∀ M₁ F₁ M₂ F₂, S = .run M₁ F₁ → T = .run M₂ F₂ → P M₁ F₁ → P M₂ F₂ from
    this _ _ h M₀ F M G rfl rfl hbase
  intro S T hST
  induction hST with
  | refl =>
    rintro M₁ F₁ M₂ F₂ rfl hEq hP
    obtain ⟨rfl, rfl⟩ := State.run.inj hEq
    exact hP
  | tail _ hst ih =>
    rintro M₁ F₁ M₂ F₂ rfl rfl hP
    obtain ⟨r, hr, hst⟩ := hst
    obtain ⟨M', F', rfl⟩ := hst.exists_run_left
    exact hstep hr hst (ih M₁ F₁ M' F' rfl rfl hP)

/-- Induction on reachable running states starting from `run [] F`. -/
theorem Reachable.run_induction {P : Trail V → CNF V → Prop}
    (h : Reachable R F (.run M G)) (hbase : P [] F)
    (hstep : ∀ ⦃r M₁ F₁ M₂ F₂⦄, r ∈ R → Step r (.run M₁ F₁) (.run M₂ F₂) → P M₁ F₁ → P M₂ F₂) :
    P M G :=
  reflTransGen_run_induction h hbase hstep

/-- Every transition rule other than `learn` and `forget` leaves the formula unchanged. -/
theorem Step.formula_eq (h : Step r (.run M F) (.run M' F'))
    (hl : r ≠ .learn) (hf : r ≠ .forget) : F' = F := by
  cases h with
  | learn _ _ => exact (hl rfl).elim
  | forget _ => exact (hf rfl).elim
  | _ => rfl

/-- Multi-step derivations without `learn` or `forget` leave the formula unchanged. -/
theorem formula_eq_of_reflTransGen (h : Relation.ReflTransGen (StepIn R) (.run M₀ F) (.run M G))
    (hl : .learn ∉ R) (hf : .forget ∉ R) : G = F :=
  reflTransGen_run_induction h rfl fun _ _ _ _ _ hr hstep hEq ↦
    (hstep.formula_eq (fun h ↦ hl (h ▸ hr)) (fun h ↦ hf (h ▸ hr))).trans hEq

/-- Every reachable state in a system without `learn` or `forget` retains the initial formula. -/
theorem Reachable.formula_eq (h : Reachable R F (.run M G))
    (hl : .learn ∉ R) (hf : .forget ∉ R) : G = F :=
  formula_eq_of_reflTransGen h hl hf

/-- Every transition by any of the nine rules preserves the models of the formula. -/
theorem Step.models_iff {τ : V → Bool} (h : Step r (.run M F) (.run M' F')) :
    Models τ (F' : Set (Clause V)) ↔ Models τ (F : Set (Clause V)) := by
  cases h with
  | learn _ hEnt =>
    rw [Finset.coe_insert, models_insert]
    exact ⟨And.right, fun hτ ↦ ⟨hEnt.satisfies hτ, hτ⟩⟩
  | forget hEnt =>
    rw [Finset.coe_insert, models_insert]
    exact ⟨fun hτ ↦ ⟨hEnt.satisfies hτ, hτ⟩, And.right⟩
  | _ => rfl

/-- Multi-step derivations by any rule set preserve the models of the formula. -/
theorem models_iff_of_reflTransGen {τ : V → Bool}
    (h : Relation.ReflTransGen (StepIn R) (.run M₀ F) (.run M G)) :
    Models τ (G : Set (Clause V)) ↔ Models τ (F : Set (Clause V)) :=
  reflTransGen_run_induction h Iff.rfl fun _ _ _ _ _ _ hstep hIff ↦
    hstep.models_iff.trans hIff

/-- The formula of any reachable running state has the same models as the initial formula. -/
theorem Reachable.models_iff {τ : V → Bool} (h : Reachable R F (.run M G)) :
    Models τ (G : Set (Clause V)) ↔ Models τ (F : Set (Clause V)) :=
  models_iff_of_reflTransGen h

/-- The formula of any reachable running state is equisatisfiable with the initial formula. -/
theorem Reachable.satisfiable_iff (h : Reachable R F (.run M G)) :
    Satisfiable (G : Set (Clause V)) ↔ Satisfiable (F : Set (Clause V)) := by
  rw [Propositional.satisfiable_iff, Propositional.satisfiable_iff]
  exact exists_congr fun _ ↦ h.models_iff

/-- Every single step by any of the nine rules preserves pairwise distinctness of trail
variables. -/
theorem Step.nodup_map_vars (h : Step r (.run M F) (.run M' F'))
    (hM : (M.map fun a ↦ a.fst.fst).Nodup) : (M'.map fun a ↦ a.fst.fst).Nodup := by
  cases h with
  | unitPropagate _ _ _ h1 h2 =>
    refine List.nodup_cons.mpr ⟨?_, hM⟩
    rw [← Trail.mem_vars_iff_mem_map]
    exact Trail.fst_notMem_vars_iff.mpr ⟨h1, h2⟩
  | pureLiteral _ _ _ h1 h2 =>
    refine List.nodup_cons.mpr ⟨?_, hM⟩
    rw [← Trail.mem_vars_iff_mem_map]
    exact Trail.fst_notMem_vars_iff.mpr ⟨h1, h2⟩
  | decide _ h1 h2 =>
    refine List.nodup_cons.mpr ⟨?_, hM⟩
    rw [← Trail.mem_vars_iff_mem_map]
    exact Trail.fst_notMem_vars_iff.mpr ⟨h1, h2⟩
  | @backtrack M₁ N₁ _ _ l _ _ _ =>
    rw [List.map_append, List.nodup_append] at hM
    simpa [Literal.negate_fst] using hM.right.left
  | @backjump M₁ N₁ _ _ _ l l' _ _ _ _ h1 h2 _ =>
    rw [List.map_append, List.nodup_append, List.map_cons, List.nodup_cons] at hM
    refine List.nodup_cons.mpr ⟨?_, hM.right.left.right⟩
    rw [← Trail.mem_vars_iff_mem_map]
    exact Trail.fst_notMem_vars_iff.mpr ⟨h1, h2⟩
  | learn _ _ => exact hM
  | forget _ => exact hM
  | restart => exact List.nodup_nil

/-- Multi-step derivations preserve pairwise distinctness of trail variables. -/
theorem nodup_map_vars_of_reflTransGen
    (h : Relation.ReflTransGen (StepIn R) (.run M₀ F) (.run M G))
    (hM₀ : (M₀.map fun a ↦ a.fst.fst).Nodup) : (M.map fun a ↦ a.fst.fst).Nodup :=
  reflTransGen_run_induction h hM₀ fun _ _ _ _ _ _ hstep hNod ↦ hstep.nodup_map_vars hNod

/-- Every trail reachable from the empty trail by any rule set has pairwise distinct variables. -/
theorem Reachable.nodup_map_vars (h : Reachable R F (.run M G)) :
    (M.map fun a ↦ a.fst.fst).Nodup :=
  nodup_map_vars_of_reflTransGen h List.nodup_nil

/-- Every trail reachable from the empty trail contains no literal twice. -/
theorem Reachable.nodup_lits (h : Reachable R F (.run M G)) : (M.map Prod.fst).Nodup :=
  Trail.nodup_lits_of_nodup_map_vars h.nodup_map_vars

/-- Every trail reachable from the empty trail contains no literal together with its negation. -/
theorem Reachable.negate_notMem_lits {l : Literal V} (h : Reachable R F (.run M G))
    (hl : l ∈ M.lits) : l.negate ∉ M.lits :=
  Trail.negate_notMem_lits_of_nodup_map_vars h.nodup_map_vars hl

/-- The length of a reachable trail is at most the number of variables of the initial formula. -/
theorem Reachable.length_le_card_vars (h : Reachable R F (.run M G)) :
    M.length ≤ F.vars.card := by
  rw [Trail.length_eq_card_vars h.nodup_map_vars]
  exact Finset.card_le_card h.vars_trail_subset

/-- Every reachable trail extends to a total truth assignment. -/
theorem Reachable.exists_assignment (h : Reachable R F (.run M G)) :
    ∃ τ : V → Bool, ∀ l ∈ M.lits, τ l.fst = l.snd := by
  simpa only [Finset.mem_coe] using
    exists_assignment_of_negate_notMem (L := (M.lits : Set (Literal V))) fun l hl ↦
      h.negate_notMem_lits hl

end Invariants

/-! ### Examples and sharpness checks -/

section Examples

/-- On `F = {{x}, {¬x, y}}`, two `unitPropagate` steps reach `[(y, false), (x, false)] ‖ F`,
which is final for `classicalDPLL ∪ basicDPLL` (the head is the literal assigned last). -/
example :
    let x : Literal (Fin 2) := (0, true)
    let y : Literal (Fin 2) := (1, true)
    let F : CNF (Fin 2) := {{x}, {x.negate, y}}
    let M : Trail (Fin 2) := [(y, false), (x, false)]
    Reachable basicDPLL F (.run M F) ∧
      Reachable classicalDPLL F (.run M F) ∧
      IsFinal (classicalDPLL ∪ basicDPLL) (.run M F) := by
  dsimp only
  set x : Literal (Fin 2) := (0, true)
  set y : Literal (Fin 2) := (1, true)
  set F : CNF (Fin 2) := {{x}, {x.negate, y}}
  set M : Trail (Fin 2) := [(y, false), (x, false)]
  have h1 : Step .unitPropagate (.run [] F) (.run [(x, false)] F) :=
    .unitPropagate (C := {x}) (by simp [F]) (by simp) (by simp) (by simp) (by simp)
  have h2 : Step .unitPropagate (.run [(x, false)] F) (.run M F) := by
    refine .unitPropagate (C := {x.negate, y}) (by simp [F]) (by simp) ?_ ?_ ?_
    · intro k hk hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · simp [Literal.negate_negate]
      · exact (hne rfl).elim
    · decide
    · decide
  have hreach : Reachable {.unitPropagate} F (.run M F) :=
    ((Reachable.refl _ F).step_rule (by simp) h1).step_rule (by simp) h2
  refine ⟨hreach.mono (by simp [basicDPLL]), hreach.mono (by simp [classicalDPLL]), ?_⟩
  refine isFinal_classicalDPLL_union_basicDPLL_of_vars_subset ?_ ?_
  · intro v hv
    simp only [F, M, x, y, Literal.negate_mk, Bool.not_true, CNF.vars_insert, CNF.vars_singleton,
      Clause.vars_insert, Clause.vars_singleton, Trail.vars_cons, Trail.vars_nil] at hv ⊢
    simpa [or_comm] using hv
  · intro C hC hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · have h0 : x.negate ∈ M.lits := hf x (by simp)
      simp [M, x, y] at h0
    · have h1 : y.negate ∈ M.lits := hf y (by simp)
      simp [M, x, y] at h1

/-- The undefinedness guard in `unitPropagate` prevents duplicating `x` on
`[(x, false)] ‖ {{x}}`. -/
example :
    let x : Literal Unit := ((), true)
    ¬ Step .unitPropagate (.run [(x, false)] {{x}}) (.run [(x, false), (x, false)] {{x}}) := by
  dsimp only
  intro h
  cases h with
  | unitPropagate _ _ _ hx _ => exact hx (by simp)

/-- Sharpness of `Step.nodup_map_vars`: consistency alone (without duplicate-free literals) is not
preserved by `backtrack`. -/
example :
    let x : Literal Unit := ((), true)
    let M : Trail Unit := [(x, true), (x, false)]
    let M' : Trail Unit := [(x.negate, false), (x, false)]
    (∀ l ∈ M.lits, l.negate ∉ M.lits) ∧
      Step .backtrack (.run M {{x.negate}}) (.run M' {{x.negate}}) ∧
      ¬ (∀ l ∈ M'.lits, l.negate ∉ M'.lits) := by
  refine ⟨by decide, ?_, by decide⟩
  exact .backtrack (M := [(((), true), false)]) (N := []) (C := {((), false)})
    (by simp) (by decide) (by simp)

/-- Sharpness of `Step.nodup_map_vars`: duplicate-free literals alone (without consistency) are
not preserved by `backtrack`. -/
example :
    let x : Literal Unit := ((), true)
    let M : Trail Unit := [(x, true), (x.negate, false)]
    let M' : Trail Unit := [(x.negate, false), (x.negate, false)]
    (M.map Prod.fst).Nodup ∧
      Step .backtrack (.run M {{x.negate}}) (.run M' {{x.negate}}) ∧
      ¬ (M'.map Prod.fst).Nodup := by
  refine ⟨by decide, ?_, by decide⟩
  exact .backtrack (M := [(((), false), false)]) (N := []) (C := {((), false)})
    (by simp) (by decide) (by simp)

/-- Sharpness of `Step.formula_eq`: `learn` and `forget` can genuinely change the formula. -/
example :
    let x : Literal (Fin 2) := (0, true)
    let y : Literal (Fin 2) := (1, true)
    let F : CNF (Fin 2) := {{x}, {y}}
    let G : CNF (Fin 2) := {{x, y}, {x}, {y}}
    (Step .learn (.run [] F) (.run [] G) ∧ G ≠ F) ∧
      (Step .forget (.run [] ({{x, x.negate}} : CNF (Fin 2))) (.run [] ∅) ∧
        ({{x, x.negate}} : CNF (Fin 2)) ≠ ∅) := by
  dsimp only
  refine ⟨⟨?_, by decide⟩, ⟨?_, by decide⟩⟩
  · refine .learn (C := {(0, true), (1, true)}) ?_ ?_
    · intro v hv
      simp only [Clause.vars_insert, Clause.vars_singleton, CNF.vars_insert, CNF.vars_singleton,
        Trail.lits_nil, Finset.image_empty, Finset.union_empty] at hv ⊢
      simpa using hv
    · exact entails_of_mem_of_subset (D := {(0, true)}) (by simp) (by decide)
  · exact .forget (C := {(0, true), (0, false)}) (F := ∅)
      (Clause.isTautology_iff.mpr ⟨(0, true), by simp, by simp⟩).entails

/-- Sharpness of `Trail.length_eq_card_vars`: duplicate-free literals alone do not make the trail
length equal to the number of distinct variables. -/
example :
    let x : Literal Unit := ((), true)
    let M : Trail Unit := [(x, false), (x.negate, false)]
    (M.map Prod.fst).Nodup ∧ M.length = M.lits.card ∧ M.length ≠ M.vars.card := by
  dsimp only
  refine ⟨by decide, by decide, ?_⟩
  simp [Trail.vars, Trail.lits]

end Examples

end TauCeti.Propositional
