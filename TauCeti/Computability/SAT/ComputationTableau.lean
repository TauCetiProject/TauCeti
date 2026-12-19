/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.BitString.ListEncoding
public import TauCeti.Computability.TuringMachine.BitPrinter.Counts
public import TauCeti.Computability.TuringMachine.Window
public import TauCeti.Logic.Propositional.Clause
import TauCeti.Data.List.GetElem
import Mathlib.Data.List.Enum

/-!
# Bounded computation tableaux for stack machines

For each possible local window, the transition clauses specify the next control and stack cells.
The initial clauses fix the input prefix and leave space for a witness. The final clauses fix
the output configuration. The number of clauses is polynomial in the time and height bounds.
-/

public section

namespace TauCeti.Propositional.Tableau

open Std.Internal.Sat Turing Function

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

-- The specification and its printer use the same chosen enumeration of each finite alphabet.
attribute [local instance high] Fintype.ofFinite

/-- Variables indicating a control value or a stack cell value in a computation row. -/
inductive Atom (tm : FinTM2)
  | control (time : ℕ) (label : Option tm.Λ) (state : tm.σ)
  | cell (time : ℕ) (stack : tm.K) (index : ℕ) (symbol : Option (tm.Letter stack))

private noncomputable def windowAtoms {tm : FinTM2} (t : ℕ) (w : tm.Window) : List (Atom tm) :=
  .control t w.control.1 w.control.2 ::
    (Finset.univ.toList.flatMap fun k =>
      (List.range tm.readDepth).map fun i => .cell t k i (w.prefixes k).val[i]?)

private noncomputable def cellRules {tm : FinTM2} [Finite (tm.Γ tm.k₁)]
    (t height : ℕ) (w : tm.Window) (k : tm.K) (i : ℕ) : List (List (Atom tm) × Atom tm) :=
  let guard := windowAtoms t w
  let p := w.nextPrefix k
  if i < p.length then [(guard, .cell (t + 1) k i p[i]?)]
  else
    let j := tm.readDepth + (i - p.length)
    if j < height then
      Finset.univ.toList.map fun a =>
        (.cell t k j a :: guard, .cell (t + 1) k i a)
    else [(guard, .cell (t + 1) k i none)]

-- A successor cell comes from the new prefix, the old stack suffix, or a blank beyond the row.
private theorem cellRules_cases {tm : FinTM2} [Finite (tm.Γ tm.k₁)]
    (t height : ℕ) (w : tm.Window) (k : tm.K) (i : ℕ) :
    let p := w.nextPrefix k
    let j := tm.readDepth + (i - p.length)
    let rs := cellRules t height w k i
    (i < p.length ∧ rs = [(windowAtoms t w, .cell (t + 1) k i p[i]?)]) ∨
      (p.length ≤ i ∧ j < height ∧ rs = Finset.univ.toList.map fun a =>
        (.cell t k j a :: windowAtoms t w, .cell (t + 1) k i a)) ∨
      (p.length ≤ i ∧ height ≤ j ∧ rs = [(windowAtoms t w, .cell (t + 1) k i none)]) := by
  dsimp only
  by_cases hp : i < (w.nextPrefix k).length
  · exact Or.inl ⟨hp, ite_eq_left hp⟩
  · have hle := Nat.le_of_not_gt hp
    by_cases hj : tm.readDepth + (i - (w.nextPrefix k).length) < height
    · exact Or.inr (Or.inl ⟨hle, hj, by simp [cellRules, hp, hj]⟩)
    · exact Or.inr (Or.inr ⟨hle, Nat.le_of_not_gt hj, by simp [cellRules, hp, hj]⟩)

private noncomputable def windowRules {tm : FinTM2} [Finite (tm.Γ tm.k₁)]
    (t height : ℕ) (w : tm.Window) :
    List (List (Atom tm) × Atom tm) :=
  let q := tm.stepOrStay w.toCfg
  (windowAtoms t w, .control (t + 1) q.l q.var) ::
    (Finset.univ.toList.flatMap fun k => (List.range height).flatMap (cellRules t height w k))

/-- The clauses encoding the transition from row t to row t + 1 up to the given stack height. -/
noncomputable def stepClauses (tm : FinTM2) [Finite (tm.Γ tm.k₁)] (t height : ℕ) :
    List (List (Literal (Atom tm))) :=
  (Finset.univ.toList.flatMap (windowRules t height)).map ruleClause

private theorem rule_of_models {tm : FinTM2} [Finite (tm.Γ tm.k₁)] [DecidableEq (Atom tm)]
    {τ : Atom tm → Bool} {t height : ℕ} (h : Models τ (cnfOfLists
      (stepClauses tm t height) : Set (Clause (Atom tm)))) {w : tm.Window}
    {r : List (Atom tm) × Atom tm} (hr : r ∈ windowRules t height w)
    (hguard : ∀ v ∈ r.1, τ v = true) : τ r.2 = true := by
  have hm : ruleClause r ∈ stepClauses tm t height :=
    List.mem_map_of_mem (List.mem_flatMap.mpr ⟨w, by simp, hr⟩)
  exact (exists_mem_ruleClause_iff τ r).mp ((models_cnfOfLists_iff.mp h) _ hm) hguard

/-- An assignment represents a configuration at row `t` when it asserts its control atom and
the atom for each observed stack cell, including blanks. -/
structure Represents {tm : FinTM2} (τ : Atom tm → Bool) (t height : ℕ) (c : tm.Cfg)
    (hc : tm.UsesActiveLetters c) : Prop where
  /-- The row asserts the configuration's label and control state. -/
  control : τ (.control t c.l c.var) = true
  /-- The row asserts the symbol, or blank, at every cell below the height bound. -/
  cell : ∀ k i, i < height → τ (.cell t k i (tm.activeStack c hc k)[i]?) = true

private theorem activeWindowAtoms {tm : FinTM2} {τ : Atom tm → Bool} {t height : ℕ}
    {c : tm.Cfg} {hc : tm.UsesActiveLetters c} (h : Represents τ t height c hc)
    (hd : tm.readDepth ≤ height) (v : Atom tm) (hv : v ∈ windowAtoms t (.ofCfg c hc)) :
    τ v = true := by
  simp only [windowAtoms, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range] at hv
  obtain rfl | ⟨k, -, i, hi, rfl⟩ := hv
  · simpa only [FinTM2.Window.control_ofCfg] using h.control
  · have he : (((FinTM2.Window.ofCfg c hc).prefixes k).val)[i]? =
        (tm.activeStack c hc k)[i]? := by
      rw [FinTM2.Window.val_prefixes_ofCfg, List.getElem?_take_of_lt hi]
    rw [he]
    exact h.cell k i (hi.trans_le hd)

/-- If a row contains the correct current values, the transition clauses force the correct
successor values. The bound ensures that the original stacks fit in the row. -/
theorem represents_stepOrStay {tm : FinTM2} [Finite (tm.Γ tm.k₁)] [DecidableEq (Atom tm)]
    {τ : Atom tm → Bool} {t height : ℕ} {c : tm.Cfg} {hc : tm.UsesActiveLetters c}
    (hr : Represents τ t height c hc) (hd : tm.readDepth ≤ height)
    (hlen : ∀ k, (c.stk k).length ≤ height)
    (hmodel : Models τ (cnfOfLists (stepClauses tm t height) : Set (Clause (Atom tm)))) :
    Represents τ (t + 1) height (tm.stepOrStay c) (tm.usesActiveLetters_stepOrStay c hc) := by
  let w := FinTM2.Window.ofCfg c hc
  let q := tm.stepOrStay w.toCfg
  have hg : ∀ v ∈ windowAtoms t w, τ v = true := activeWindowAtoms hr hd
  have hctrl : τ (.control (t + 1) q.l q.var) = true :=
    rule_of_models hmodel (w := w) (List.mem_cons_self) hg
  have heq := FinTM2.Window.stepOrStay_eq_append_nextPrefix c hc
  refine ⟨?_, fun k i hi => ?_⟩
  · exact (congrArg TM2.Cfg.l heq).symm ▸ (congrArg TM2.Cfg.var heq).symm ▸ hctrl
  · let p := w.nextPrefix k
    have hget : tm.activeStack (tm.stepOrStay c) (tm.usesActiveLetters_stepOrStay c hc) k =
        p ++ (tm.activeStack c hc k).drop tm.readDepth :=
      FinTM2.Window.activeStack_stepOrStay c hc k
    rw [hget, List.getElem?_append]
    have hcell {r : List (Atom tm) × Atom tm} (h : r ∈ cellRules t height w k i) :
        r ∈ windowRules t height w := List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨k, by simp,
        List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, h⟩⟩)
    rcases cellRules_cases t height w k i with ⟨hp, hrows⟩ | ⟨hp, hj, hrows⟩ | ⟨hp, hj, hrows⟩
    · rw [ite_eq_left hp]
      exact rule_of_models hmodel (hcell (hrows ▸ List.mem_cons_self)) hg
    · rw [ite_eq_right (Nat.not_lt_of_ge hp), List.getElem?_drop]
      let j := tm.readDepth + (i - p.length)
      let a := (tm.activeStack c hc k)[j]?
      have hm := hcell (hrows ▸ List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ a)))
      apply rule_of_models hmodel hm
      intro v hv
      obtain rfl | hv := List.mem_cons.mp hv
      · exact hr.cell k j hj
      · exact hg v hv
    · rw [ite_eq_right (Nat.not_lt_of_ge hp), List.getElem?_drop,
        List.getElem?_eq_none ((FinTM2.length_activeStack _ _ _ _).trans_le ((hlen k).trans hj))]
      exact rule_of_models hmodel (hcell (hrows ▸ List.mem_cons_self)) hg

/-- The one-hot assignment given by a sequence of configurations. -/
noncomputable def assignment (tm : FinTM2) (run : ℕ → tm.Cfg)
    (h : ∀ t, tm.UsesActiveLetters (run t)) : Atom tm → Bool := by
  classical
  exact fun
    | .control t l s => decide ((run t).l = l ∧ (run t).var = s)
    | .cell t k i a => decide ((tm.activeStack (run t) (h t) k)[i]? = a)

@[simp]
theorem assignment_control_eq_true_iff {tm : FinTM2} (run : ℕ → tm.Cfg)
    (h : ∀ t, tm.UsesActiveLetters (run t)) (t : ℕ) (l : Option tm.Λ) (s : tm.σ) :
    assignment tm run h (.control t l s) = true ↔ (run t).l = l ∧ (run t).var = s := by
  simp [assignment]

@[simp]
theorem assignment_cell_eq_true_iff {tm : FinTM2} (run : ℕ → tm.Cfg)
    (h : ∀ t, tm.UsesActiveLetters (run t)) (t : ℕ) (k : tm.K) (i : ℕ)
    (a : Option (tm.Letter k)) :
    assignment tm run h (.cell t k i a) = true ↔ (tm.activeStack (run t) (h t) k)[i]? = a := by
  simp [assignment]

private theorem window_eq_of_assignment {tm : FinTM2} (run : ℕ → tm.Cfg)
    (h : ∀ t, tm.UsesActiveLetters (run t)) {t : ℕ} {w : tm.Window}
    (hguard : ∀ v ∈ windowAtoms t w, assignment tm run h v = true) :
    w = FinTM2.Window.ofCfg (run t) (h t) := by
  have hctrl := (assignment_control_eq_true_iff run h t _ _).mp (hguard _ List.mem_cons_self)
  have hc : w.control = ((run t).l, (run t).var) := Prod.ext hctrl.1.symm hctrl.2.symm
  have hstk : w.prefixes = (FinTM2.Window.ofCfg (run t) (h t)).prefixes := by
    funext k
    apply Subtype.ext
    apply List.ext_getElem?
    intro i
    by_cases hi : i < tm.readDepth
    · have hmem : Atom.cell t k i (w.prefixes k).val[i]? ∈ windowAtoms t w :=
        List.mem_cons_of_mem _ (List.mem_flatMap.mpr
          ⟨k, by simp, List.mem_map_of_mem (List.mem_range.mpr hi)⟩)
      rw [FinTM2.Window.val_prefixes_ofCfg, List.getElem?_take_of_lt hi]
      exact ((assignment_cell_eq_true_iff run h t k i _).mp (hguard _ hmem)).symm
    · rw [List.getElem?_eq_none ((w.prefixes k).property.trans (Nat.le_of_not_gt hi)),
        List.getElem?_eq_none
          (((FinTM2.Window.ofCfg (run t) (h t)).prefixes k).property.trans (Nat.le_of_not_gt hi))]
  exact FinTM2.Window.ext (by simpa only [FinTM2.Window.control_ofCfg] using hc) hstk

private theorem windowAtoms_subset_cellRule {tm : FinTM2} [Finite (tm.Γ tm.k₁)]
    {t height : ℕ} {w : tm.Window} {k : tm.K} {i : ℕ} {r : List (Atom tm) × Atom tm}
    (hr : r ∈ cellRules t height w k i) : windowAtoms t w ⊆ r.1 := by
  rcases cellRules_cases t height w k i with ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩
  · obtain rfl := List.mem_singleton.mp (he ▸ hr)
    exact fun _ h => h
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp (he ▸ hr)
    exact fun _ h => List.mem_cons_of_mem _ h
  · obtain rfl := List.mem_singleton.mp (he ▸ hr)
    exact fun _ h => h

/-- A genuine transition satisfies all its tableau clauses, when the old stacks fit in the row. -/
theorem models_stepClauses_of_step {tm : FinTM2} [Finite (tm.Γ tm.k₁)]
    [DecidableEq (Atom tm)] (run : ℕ → tm.Cfg) (h : ∀ t, tm.UsesActiveLetters (run t))
    (t height : ℕ) (ht : run (t + 1) = tm.stepOrStay (run t))
    (hlen : ∀ k, ((run t).stk k).length ≤ height) :
    Models (assignment tm run h)
      (cnfOfLists (stepClauses tm t height) : Set (Clause (Atom tm))) := by
  apply models_cnfOfLists_iff.mpr
  intro C hC
  obtain ⟨r, hm, rfl⟩ := List.mem_map.mp hC
  obtain ⟨w, -, hr⟩ := List.mem_flatMap.mp hm
  apply (exists_mem_ruleClause_iff _ r).mpr
  intro hguard
  simp only [windowRules, List.mem_cons, List.mem_flatMap, List.mem_range] at hr
  rcases hr with rfl | ⟨k, -, i, -, hr⟩
  · have hwin := window_eq_of_assignment run h hguard
    simp only [assignment_control_eq_true_iff, hwin, ht]
    have he := FinTM2.Window.stepOrStay_eq_append_nextPrefix (run t) (h t)
    have hl := congrArg TM2.Cfg.l he
    have hv := congrArg TM2.Cfg.var he
    exact ⟨hl, hv⟩
  · have hbody : ∀ v ∈ windowAtoms t w, assignment tm run h v = true :=
      fun v hv => hguard v (windowAtoms_subset_cellRule hr hv)
    have hwin := window_eq_of_assignment run h hbody
    have he : tm.activeStack (run (t + 1)) (h (t + 1)) k =
        w.nextPrefix k ++ (tm.activeStack (run t) (h t) k).drop tm.readDepth := by
      rw [hwin]
      have he := FinTM2.Window.activeStack_stepOrStay (run t) (h t) k
      simpa only [ht] using he
    rcases cellRules_cases t height w k i with ⟨hp, heq⟩ | ⟨hp, _, heq⟩ | ⟨hp, hj, heq⟩
    · obtain rfl := List.mem_singleton.mp (heq ▸ hr)
      rw [assignment_cell_eq_true_iff, he, List.getElem?_append_left hp]
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp (heq ▸ hr)
      rw [assignment_cell_eq_true_iff, he, List.getElem?_append_right hp, List.getElem?_drop]
      exact (assignment_cell_eq_true_iff run h t k _ a).mp (hguard _ List.mem_cons_self)
    · obtain rfl := List.mem_singleton.mp (heq ▸ hr)
      rw [assignment_cell_eq_true_iff, he, List.getElem?_append_right hp, List.getElem?_drop]
      exact List.getElem?_eq_none ((FinTM2.length_activeStack _ _ _ _).trans_le ((hlen k).trans hj))

/-!
### Initial and final configurations
-/

attribute [local instance] FinTM2.Γk₀Fin

private def initialStack (tm : FinTM2) (x : List (tm.Γ tm.k₀)) (k : tm.K) :
    List (tm.Letter k) :=
  tm.activeStack (initList tm x) (tm.usesActiveLetters_initList x) k

private def inputLetters (tm : FinTM2) (x : List (tm.Γ tm.k₀)) : List (tm.Letter tm.k₀) :=
  x.map fun a => ⟨a, tm.mem_activeLetters_input a⟩

private theorem initialStack_input (tm : FinTM2) (x : List (tm.Γ tm.k₀)) :
    initialStack tm x tm.k₀ = inputLetters tm x := by
  apply List.map_injective_iff.mpr Subtype.val_injective
  simp [initialStack, initList_stk, inputLetters, List.map_map, comp_def]

private theorem initialStack_of_ne (tm : FinTM2) (x : List (tm.Γ tm.k₀))
    {k : tm.K} (hk : k ≠ tm.k₀) : initialStack tm x k = [] := by
  apply List.map_injective_iff.mpr Subtype.val_injective
  simp [initialStack, initList_stk, hk]

private theorem initialStack_fixed (tm : FinTM2) (x w : List (tm.Γ tm.k₀))
    (bound : ℕ) (hw : w.length ≤ bound) (k : tm.K) (i : ℕ)
    (h : ¬(k = tm.k₀ ∧ x.length ≤ i ∧ i < x.length + bound)) :
    (initialStack tm (x ++ w) k)[i]? = (initialStack tm x k)[i]? := by
  obtain rfl | hk := eq_or_ne k tm.k₀
  · simp only [initialStack_input, inputLetters, List.map_append]
    by_cases hi : i < x.length
    · exact List.getElem?_append_left (by simpa using hi)
    · have hlarge : x.length + bound ≤ i :=
        Nat.le_of_not_gt fun hj => h ⟨rfl, Nat.le_of_not_gt hi, hj⟩
      rw [List.getElem?_eq_none (by
        simpa using (Nat.add_le_add_left hw x.length).trans hlarge)]
      exact (List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hi)).symm
  · simp [initialStack_of_ne _ _ hk]

private theorem initialStack_witness (tm : FinTM2) (x w : List (tm.Γ tm.k₀)) (j : ℕ) :
    (initialStack tm (x ++ w) tm.k₀)[x.length + j]? = (inputLetters tm w)[j]? := by
  have hm : inputLetters tm (x ++ w) = inputLetters tm x ++ inputLetters tm w := List.map_append
  rw [initialStack_input, hm, List.getElem?_append_right]
  · simp [inputLetters]
  · simp [inputLetters]

private noncomputable def fixedCells (tm : FinTM2) (x : List (tm.Γ tm.k₀))
    (bound blanks : ℕ) (k : tm.K) : List (Literal (Atom tm)) := by
  classical
  exact if k = tm.k₀ then
    ((inputLetters tm x).zipIdx.map fun (a, i) => (.cell 0 tm.k₀ i (some a), true)) ++
      ((List.range' (x.length + bound) blanks).map fun i => (.cell 0 tm.k₀ i none, true))
    else (List.range (x.length + bound + blanks)).map fun i => (.cell 0 k i none, true)

private theorem models_fixedCells_iff {tm : FinTM2} (τ : Atom tm → Bool)
    (x : List (tm.Γ tm.k₀)) (bound blanks : ℕ) (k : tm.K) :
    (∀ l ∈ fixedCells tm x bound blanks k, τ l.1 = l.2) ↔
      ∀ i < x.length + bound + blanks, ¬(k = tm.k₀ ∧ x.length ≤ i ∧ i < x.length + bound) →
        τ (.cell 0 k i (initialStack tm x k)[i]?) = true := by
  obtain rfl | hk := eq_or_ne k tm.k₀
  · simp only [fixedCells, ite_true, List.forall_mem_append, List.forall_mem_map,
      List.forall_mem_zipIdx', List.mem_range'_1, initialStack_input, true_and]
    have hlen : (inputLetters tm x).length = x.length := List.length_map _
    constructor
    · rintro ⟨hprefix, hblank⟩ i hi hw
      by_cases hj : i < (inputLetters tm x).length
      · rw [List.getElem?_eq_getElem hj]
        exact hprefix i hj
      · rw [List.getElem?_eq_none (Nat.le_of_not_gt hj)]
        exact hblank i ⟨by omega, hi⟩
    · refine fun h => ⟨fun i hi => ?_, fun i hi => ?_⟩
      · simpa only [List.getElem?_eq_getElem hi] using h i (by omega) (by omega)
      · simpa only [List.getElem?_eq_none (by omega : (inputLetters tm x).length ≤ i)] using
          h i hi.2 (by omega)
  · simp [fixedCells, hk, initialStack_of_ne _ _ hk]

private noncomputable def fixedStart (tm : FinTM2) (x : List (tm.Γ tm.k₀))
    (bound blanks : ℕ) : List (Literal (Atom tm)) :=
  (.control 0 (some tm.main) tm.initialState, true) ::
    Finset.univ.toList.flatMap (fixedCells tm x bound blanks)

private noncomputable def witnessChoices (tm : FinTM2) (start bound : ℕ) :
    List (List (Literal (Atom tm))) :=
  (List.range bound).map fun j =>
    Finset.univ.toList.map fun a => (.cell 0 tm.k₀ (start + j) a, true)

private def witnessBlanks (tm : FinTM2) (start bound : ℕ) : List (List (Literal (Atom tm))) :=
  (List.range (bound - 1)).map fun j =>
    ruleClause ([.cell 0 tm.k₀ (start + j) none], .cell 0 tm.k₀ (start + (j + 1)) none)

/-- The start row asserts the input prefix and leaves room for a bounded witness. A blank
assertion forces a blank assertion at the next witness position. The cells after the witness
region are asserted blank. -/
noncomputable def initialClauses (tm : FinTM2) (x : List (tm.Γ tm.k₀)) (bound blanks : ℕ) :
    List (List (Literal (Atom tm))) :=
  (fixedStart tm x bound blanks).map (fun l => [l]) ++
    witnessChoices tm x.length bound ++ witnessBlanks tm x.length bound

/-- The initial clauses require the starting control. Below height `x.length + bound + blanks`,
each cell outside the witness interval must assert its initial value. Each witness position
needs at least one asserted value. A blank forces a blank at the next position when both
positions are in the witness interval. -/
@[simp]
theorem models_initialClauses_iff {tm : FinTM2} [DecidableEq (Atom tm)]
    {τ : Atom tm → Bool} (x : List (tm.Γ tm.k₀)) (bound blanks : ℕ) :
    Models τ (cnfOfLists (initialClauses tm x bound blanks) : Set (Clause (Atom tm))) ↔
      τ (.control 0 (some tm.main) tm.initialState) = true ∧
      (∀ k i, i < x.length + bound + blanks → ¬(k = tm.k₀ ∧ x.length ≤ i ∧ i < x.length + bound) →
        τ (.cell 0 k i
          (tm.activeStack (initList tm x) (tm.usesActiveLetters_initList x) k)[i]?) = true) ∧
      (∀ j, j < bound → ∃ a, τ (.cell 0 tm.k₀ (x.length + j) a) = true) ∧
      (∀ j, j + 1 < bound →
        τ (.cell 0 tm.k₀ (x.length + j) none) = true →
          τ (.cell 0 tm.k₀ (x.length + (j + 1)) none) = true) := by
  rw [models_cnfOfLists_iff]
  simp only [initialClauses, List.forall_mem_append, List.forall_mem_map, List.mem_singleton,
    exists_eq_left]
  have hfixed :
      (∀ l ∈ fixedStart tm x bound blanks, τ l.1 = l.2) ↔
        τ (.control 0 (some tm.main) tm.initialState) = true ∧
        ∀ k i, i < x.length + bound + blanks → ¬(k = tm.k₀ ∧ x.length ≤ i ∧ i < x.length + bound) →
          τ (.cell 0 k i (initialStack tm x k)[i]?) = true := by
    simp only [fixedStart, List.forall_mem_cons, List.forall_mem_flatMap, Finset.mem_toList,
      Finset.mem_univ, forall_const, models_fixedCells_iff]
  have hchoice :
      (∀ C ∈ witnessChoices tm x.length bound, ∃ l ∈ C, τ l.1 = l.2) ↔
        ∀ j, j < bound → ∃ a, τ (.cell 0 tm.k₀ (x.length + j) a) = true := by
    simp [witnessChoices, List.mem_map]
  have hblank :
      (∀ C ∈ witnessBlanks tm x.length bound, ∃ l ∈ C, τ l.1 = l.2) ↔
        ∀ j, j + 1 < bound → τ (.cell 0 tm.k₀ (x.length + j) none) = true →
          τ (.cell 0 tm.k₀ (x.length + (j + 1)) none) = true := by
    have hb (j : ℕ) : j < bound - 1 ↔ j + 1 < bound := by omega
    simp only [witnessBlanks, List.forall_mem_map, List.mem_range, exists_mem_ruleClause_iff, hb,
      List.mem_singleton, forall_eq]
  simp only [hfixed, hchoice, hblank, and_assoc, initialStack]

/-- A model of the initial clauses determines a witness and contains the corresponding initial
configuration. -/
theorem exists_witness_of_models_initialClauses {tm : FinTM2} [DecidableEq (Atom tm)]
    {τ : Atom tm → Bool} {x : List (tm.Γ tm.k₀)} {bound blanks : ℕ}
    (h : Models τ (cnfOfLists (initialClauses tm x bound blanks) : Set (Clause (Atom tm)))) :
    ∃ w : List (tm.Γ tm.k₀), w.length ≤ bound ∧
      Represents τ 0 (x.length + bound + blanks) (initList tm (x ++ w))
        (tm.usesActiveLetters_initList (x ++ w)) := by
  obtain ⟨hctrl, hfixed, hchoice, hblank⟩ := (models_initialClauses_iff x bound blanks).mp h
  obtain ⟨u, hu, hvalues⟩ := List.exists_getElem?_of_padded_choices _ bound hchoice hblank
  let w := u.map Subtype.val
  have hw : w.length ≤ bound := by simpa [w] using hu
  have hinput : inputLetters tm w = u := by
    apply List.map_injective_iff.mpr Subtype.val_injective
    simp [inputLetters, w, List.map_map, comp_def]
  refine ⟨w, hw, hctrl, fun k i hi => ?_⟩
  rw [← initialStack]
  by_cases hj : k = tm.k₀ ∧ x.length ≤ i ∧ i < x.length + bound
  · obtain ⟨rfl, ha, hb⟩ := hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [initialStack_witness, hinput]
    exact hvalues j (by omega)
  · rw [initialStack_fixed tm x w bound hw k i hj]
    exact hfixed k i hi hj

/-- A computation starting with a bounded witness satisfies the initial clauses. -/
theorem models_initialClauses_of_init {tm : FinTM2} [DecidableEq (Atom tm)]
    (run : ℕ → tm.Cfg) (h : ∀ t, tm.UsesActiveLetters (run t))
    (x w : List (tm.Γ tm.k₀)) (bound blanks : ℕ)
    (hx : run 0 = initList tm (x ++ w)) (hw : w.length ≤ bound) :
    Models (assignment tm run h)
      (cnfOfLists (initialClauses tm x bound blanks) : Set (Clause (Atom tm))) := by
  have hstk (k) : tm.activeStack (run 0) (h 0) k = initialStack tm (x ++ w) k := by
    simp only [hx, initialStack]
  apply (models_initialClauses_iff x bound blanks).mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [assignment_control_eq_true_iff, hx]
    exact ⟨rfl, rfl⟩
  · intro k i _ hk
    rw [assignment_cell_eq_true_iff, hstk, initialStack_fixed tm x w bound hw k i hk,
      initialStack]
  · intro j _
    exact ⟨_, (assignment_cell_eq_true_iff run h _ _ _ _).mpr rfl⟩
  · intro j _ hb
    rw [assignment_cell_eq_true_iff, hstk, initialStack_witness] at hb ⊢
    exact List.getElem?_eq_none ((List.getElem?_eq_none_iff.mp hb).trans (Nat.le_succ j))

private noncomputable def rowAtoms (tm : FinTM2) [Finite (tm.Γ tm.k₁)] (t height : ℕ) :
    List (Atom tm) :=
  (Finset.univ.toList.map fun p : Option tm.Λ × tm.σ => .control t p.1 p.2) ++
    (Finset.univ.toList.flatMap fun k =>
      (List.range height).flatMap fun i =>
        Finset.univ.toList.map fun a => .cell t k i a)

/-- Unit clauses fix the final row to a given configuration. -/
noncomputable def finalClauses (tm : FinTM2) [Finite (tm.Γ tm.k₁)]
    (t height : ℕ) (c : tm.Cfg) (hc : tm.UsesActiveLetters c) :
    List (List (Literal (Atom tm))) :=
  (rowAtoms tm t height).map fun v => [(v, assignment tm (fun _ => c) (fun _ => hc) v)]

/-- A final row asserts exactly the prescribed control pair and the prescribed value of
each cell below the height bound, including blanks. -/
@[simp]
theorem models_finalClauses_iff {tm : FinTM2} [Finite (tm.Γ tm.k₁)] [DecidableEq (Atom tm)]
    {τ : Atom tm → Bool} (t height : ℕ) (c : tm.Cfg) (hc : tm.UsesActiveLetters c) :
    Models τ (cnfOfLists (finalClauses tm t height c hc) : Set (Clause (Atom tm))) ↔
      (∀ l s, τ (.control t l s) = true ↔ c.l = l ∧ c.var = s) ∧
      (∀ k i, i < height → ∀ a, τ (.cell t k i a) = true ↔ (tm.activeStack c hc k)[i]? = a) := by
  have agrees (v : Atom tm) :
      (τ v = assignment tm (fun _ => c) (fun _ => hc) v) ↔
        (τ v = true ↔ assignment tm (fun _ => c) (fun _ => hc) v = true) :=
    Bool.eq_iff_iff
  simp only [models_cnfOfLists_iff, finalClauses, List.forall_mem_map, List.mem_singleton,
    exists_eq_left, agrees, rowAtoms, List.forall_mem_append, List.forall_mem_flatMap,
    Finset.mem_toList, Finset.mem_univ, forall_const, Prod.forall, List.mem_range,
    assignment_control_eq_true_iff, assignment_cell_eq_true_iff]

/-- Agreement of a represented row with the final unit clauses identifies its configuration. -/
theorem eq_of_models_finalClauses {tm : FinTM2} [Finite (tm.Γ tm.k₁)] [DecidableEq (Atom tm)]
    {τ : Atom tm → Bool} {t height : ℕ} {c d : tm.Cfg}
    {hc : tm.UsesActiveLetters c} {hd : tm.UsesActiveLetters d}
    (hrow : Represents τ t height c hc) (hcLen : ∀ k, (c.stk k).length ≤ height)
    (hdLen : ∀ k, (d.stk k).length ≤ height)
    (hmodel : Models τ (cnfOfLists (finalClauses tm t height d hd) : Set (Clause (Atom tm)))) :
    c = d := by
  obtain ⟨hcontrol, hcell⟩ := (models_finalClauses_iff t height d hd).mp hmodel
  have hctrl := (hcontrol c.l c.var).mp hrow.control
  have hstk (k : tm.K) : tm.activeStack d hd k = tm.activeStack c hc k := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < height
    · exact (hcell k i hi _).mp (hrow.cell k i hi)
    · have hc' : (tm.activeStack c hc k).length ≤ i := by
        rw [FinTM2.length_activeStack]
        exact (hcLen k).trans (Nat.le_of_not_gt hi)
      have hd' : (tm.activeStack d hd k).length ≤ i := by
        rw [FinTM2.length_activeStack]
        exact (hdLen k).trans (Nat.le_of_not_gt hi)
      rw [List.getElem?_eq_none hc', List.getElem?_eq_none hd']
  have he : d.stk = c.stk := by
    funext k
    simpa only [FinTM2.unattach_activeStack] using congrArg List.unattach (hstk k)
  cases d
  cases c
  exact (TM2.Cfg.mk.injEq _ _ _ _ _ _).mpr ⟨hctrl.1.symm, hctrl.2.symm, he.symm⟩

/-- A trace ending in the required configuration satisfies the final clauses. -/
theorem models_finalClauses_of_final {tm : FinTM2} [Finite (tm.Γ tm.k₁)]
    [DecidableEq (Atom tm)] (run : ℕ → tm.Cfg) (h : ∀ t, tm.UsesActiveLetters (run t))
    (t height : ℕ) (c : tm.Cfg) (hc : tm.UsesActiveLetters c) (ht : run t = c) :
    Models (assignment tm run h) (cnfOfLists (finalClauses tm t height c hc) :
      Set (Clause (Atom tm))) := by
  apply (models_finalClauses_iff t height c hc).mpr
  simp [ht]

/-!
### Correctness of the bounded tableau
-/

private noncomputable def blankCount (tm : FinTM2) [Finite (tm.Γ tm.k₁)]
    (time output : ℕ) : ℕ :=
  tm.readDepth + tm.maxNextPrefixLength * time + output

/-- Enough cells to hold the input, every possible witness, and every letter pushed within
the time bound. The local window and the prescribed output also fit. -/
private noncomputable def heightBound (tm : FinTM2) [Finite (tm.Γ tm.k₁)]
    (pref witness time output : ℕ) : ℕ :=
  pref + witness + blankCount tm time output

/-- The whole bounded computation tableau, including the initial witness and the final
configuration. -/
noncomputable def clauses (tm : FinTM2) [Finite (tm.Γ tm.k₁)]
    (x : List (tm.Γ tm.k₀)) (bound time : ℕ) (y : List (tm.Γ tm.k₁)) :
    List (List (Literal (Atom tm))) :=
  let height := heightBound tm x.length bound time y.length
  initialClauses tm x bound (blankCount tm time y.length) ++
    (List.range time).flatMap (stepClauses tm · height) ++
    finalClauses tm time height (haltList tm y) (tm.usesActiveLetters_haltList y)

private theorem length_stk_trace_le {tm : FinTM2} [Finite (tm.Γ tm.k₁)]
    {x w : List (tm.Γ tm.k₀)}
    {bound time t : ℕ} (hw : w.length ≤ bound) (ht : t ≤ time)
    (output : ℕ) (k : tm.K) :
    ((tm.stepOrStay^[t] (initList tm (x ++ w))).stk k).length ≤
      heightBound tm x.length bound time output := by
  have hlen := tm.length_stk_iterate_stepOrStay_le (x ++ w) t k
  have hpush := Nat.mul_le_mul_left tm.maxNextPrefixLength ht
  simp only [heightBound, blankCount, List.length_append] at hlen ⊢
  omega

private theorem length_stk_haltList_le (tm : FinTM2) [Finite (tm.Γ tm.k₁)]
    (y : List (tm.Γ tm.k₁)) (pref bound time : ℕ) (k : tm.K) :
    ((haltList tm y).stk k).length ≤ heightBound tm pref bound time y.length := by
  obtain rfl | hk := eq_or_ne k tm.k₁
  · rw [haltList_stk, update_self]
    calc
      y.length ≤ blankCount tm time y.length := Nat.le_add_left _ _
      _ ≤ heightBound tm pref bound time y.length := Nat.le_add_left _ _
  · simp [haltList_stk, hk]

/-- A model of the tableau satisfies its initial conditions, the transition clauses at
each time before the bound, and the final conditions on the prescribed output. -/
@[simp]
theorem models_clauses_iff {tm : FinTM2} [Finite (tm.Γ tm.k₁)] [DecidableEq (Atom tm)]
    {τ : Atom tm → Bool} (x : List (tm.Γ tm.k₀)) (bound time : ℕ) (y : List (tm.Γ tm.k₁)) :
    Models τ (cnfOfLists (clauses tm x bound time y) : Set (Clause (Atom tm))) ↔
      let blanks := tm.readDepth + tm.maxNextPrefixLength * time + y.length
      let height := x.length + bound + blanks
      Models τ (cnfOfLists (initialClauses tm x bound blanks) : Set (Clause (Atom tm))) ∧
      (∀ t < time, Models τ (cnfOfLists (stepClauses tm t height) : Set (Clause (Atom tm)))) ∧
      Models τ (cnfOfLists (finalClauses tm time height (haltList tm y)
        (tm.usesActiveLetters_haltList y)) : Set (Clause (Atom tm))) := by
  simp only [clauses, heightBound, blankCount, models_cnfOfLists_iff, List.forall_mem_append,
    List.forall_mem_flatMap, List.mem_range, and_assoc]

/-- The bounded tableau is satisfiable exactly when some witness within the length bound
makes the machine reach the prescribed output by the time limit. -/
theorem satisfiable_clauses_iff {tm : FinTM2} [Finite (tm.Γ tm.k₁)] [DecidableEq (Atom tm)]
    (x : List (tm.Γ tm.k₀)) (bound time : ℕ) (y : List (tm.Γ tm.k₁)) :
    Satisfiable (cnfOfLists (clauses tm x bound time y) : Set (Clause (Atom tm))) ↔
      ∃ w : List (tm.Γ tm.k₀), w.length ≤ bound ∧
        tm.stepOrStay^[time] (initList tm (x ++ w)) = haltList tm y := by
  simp only [satisfiable_iff, models_clauses_iff]
  let height := heightBound tm x.length bound time y.length
  constructor
  · rintro ⟨τ, hfirst, hstep, hlast⟩
    obtain ⟨w, hw, hinit⟩ := exists_witness_of_models_initialClauses hfirst
    let run := fun n => tm.stepOrStay^[n] (initList tm (x ++ w))
    let hsafe n : tm.UsesActiveLetters (run n) := tm.usesActiveLetters_iterate (x ++ w) n
    have hrow (n : ℕ) (hn : n ≤ time) : Represents τ n height (run n) (hsafe n) := by
      induction n with
      | zero => exact hinit
      | succ n ih =>
        have hn' : n < time := hn
        have he : run (n + 1) = tm.stepOrStay (run n) := Function.iterate_succ_apply' _ _ _
        have hdepth : tm.readDepth ≤ height := by unfold height heightBound blankCount; omega
        have hr := represents_stepOrStay (ih hn'.le) hdepth
          (length_stk_trace_le hw hn'.le y.length) (hstep n hn')
        simpa only [he] using hr
    exact ⟨w, hw, eq_of_models_finalClauses (hrow time le_rfl)
      (length_stk_trace_le hw le_rfl y.length) (length_stk_haltList_le _ _ _ _ _) hlast⟩
  · rintro ⟨w, hw, ht⟩
    let run := fun n => tm.stepOrStay^[n] (initList tm (x ++ w))
    let hsafe n : tm.UsesActiveLetters (run n) := tm.usesActiveLetters_iterate (x ++ w) n
    exact ⟨assignment tm run hsafe,
      models_initialClauses_of_init run hsafe x w bound (blankCount tm time y.length) rfl hw,
      fun n hn => models_stepClauses_of_step run hsafe n height
        (Function.iterate_succ_apply' _ _ _) (length_stk_trace_le hw hn.le y.length),
      models_finalClauses_of_final run hsafe time height _ (tm.usesActiveLetters_haltList y) ht⟩

/-!
### Printing the tableau

The machine, its local windows, and its alphabet are fixed. Only the coordinates and
the input prefix vary during printing. The loops below enumerate the clauses in the
same order as their logical definitions.
-/

open BitPrinter

/-- An encoding of literals with printers for the control and cell constructors. -/
structure LiteralPrinter (tm : FinTM2) where
  /-- The payload of one literal in the clause encoding. -/
  bits : Literal (Atom tm) → List Bool
  /-- Control literals are printable when the row index is a polynomial-time unary count. -/
  control {V : Type} {t : (V → List Bool) → ℕ} (ht : IsPolyCount t)
    (l : Option tm.Λ) (s : tm.σ) (sign : Bool) :
    IsPoly (fun X => bits (.control (t X) l s, sign))
  /-- Cell literals are printable when the row and cell indices are polynomial-time unary counts. -/
  cell {V : Type} {t i : (V → List Bool) → ℕ} (ht : IsPolyCount t) (hi : IsPolyCount i)
    (k : tm.K) (a : Option (tm.Letter k)) (sign : Bool) :
    IsPoly (fun X => bits (.cell (t X) k (i X) a, sign))

namespace LiteralPrinter

variable {tm : FinTM2} {V : Type}
variable (p : LiteralPrinter tm)

/-- One clause with its opening and closing bits. -/
def clauseBits (C : List (Literal (Atom tm))) : List Bool :=
  true :: BitString.encodeList p.bits C

private abbrev entryBits (l : Literal (Atom tm)) : List Bool := true :: p.bits l

/-- Each literal has an opening tag and the clause ends with a closing tag. -/
theorem clauseBits_eq_flatMap (C : List (Literal (Atom tm))) :
    p.clauseBits C = true :: ((C.flatMap fun l => true :: p.bits l) ++ [false]) := by
  rw [clauseBits, BitString.encodeList_eq_flatMap]

private theorem isPoly_entry {l : (V → List Bool) → Literal (Atom tm)}
    (hl : IsPoly (fun X => p.bits (l X))) : IsPoly (fun X => p.entryBits (l X)) :=
  (isPoly_const [true]).append hl

/-- The concatenated clause codes, before the end marker of the formula. -/
def formulaBits (F : List (List (Literal (Atom tm)))) : List Bool :=
  F.flatMap p.clauseBits

/-- The formula body concatenates its clause codes in order. -/
theorem formulaBits_eq_flatMap (F : List (List (Literal (Atom tm)))) :
    p.formulaBits F = F.flatMap p.clauseBits := (rfl)

private theorem isPoly_clause {f : (V → List Bool) → List Bool} (hf : IsPoly f) :
    IsPoly (fun X => true :: (f X ++ [false])) :=
  (isPoly_const [true]).append (hf.append (isPoly_const [false]))

private theorem isPoly_unit {l : (V → List Bool) → Literal (Atom tm)}
    (hl : IsPoly (fun X => p.bits (l X))) : IsPoly (fun X => p.clauseBits [l X]) := by
  simpa only [clauseBits_eq_flatMap, List.flatMap_singleton] using
    isPoly_clause (p.isPoly_entry hl)

private theorem isPoly_window {t : (V → List Bool) → ℕ} (ht : IsPolyCount t) (w : tm.Window) :
    IsPoly (fun X => (windowAtoms (t X) w).flatMap fun a => p.entryBits (a, false)) := by
  simp only [windowAtoms, List.flatMap_cons, List.flatMap_assoc, List.flatMap_map]
  refine (p.isPoly_entry (p.control ht _ _ false)).append (.flatMap_const _ _ fun k _ =>
    .flatMap_const _ _ fun i _ => ?_)
  exact p.isPoly_entry (p.cell ht (isPolyCount_const i) k (w.prefixes k).val[i]? false)

private theorem isPoly_windowRule {t : (V → List Bool) → ℕ} (ht : IsPolyCount t)
    (w : tm.Window) {guard : (V → List Bool) → List Bool} (hg : IsPoly guard)
    {a : (V → List Bool) → Atom tm} (ha : IsPoly (fun X => p.bits (a X, true))) :
    IsPoly (fun X => true :: ((guard X ++
      (ruleClause (windowAtoms (t X) w, a X)).flatMap p.entryBits) ++ [false])) := by
  simp only [ruleClause_def, List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
  exact isPoly_clause (hg.append ((p.isPoly_window ht w).append (p.isPoly_entry ha)))

private theorem isPoly_cellRule {t i : (V → List Bool) → ℕ}
    (ht : IsPolyCount t) (hi : IsPolyCount i) (w : tm.Window)
    (k : tm.K) (a : Option (tm.Letter k)) :
    IsPoly (fun X =>
      p.clauseBits (ruleClause (windowAtoms (t X) w, .cell (t X + 1) k (i X) a))) := by
  simpa only [clauseBits_eq_flatMap, List.nil_append] using
    p.isPoly_windowRule ht w (isPoly_const []) (p.cell (ht.add (isPolyCount_const 1)) hi k a true)

section Transition

variable [Finite (tm.Γ tm.k₁)]

private theorem isPoly_copyRules {t i : (V → List Bool) → ℕ} (ht : IsPolyCount t)
    (hi : IsPolyCount i) (w : tm.Window) (k : tm.K) :
    IsPoly (fun X => Finset.univ.toList.flatMap fun a =>
      p.clauseBits (ruleClause
        (.cell (t X) k (tm.readDepth + (i X - (w.nextPrefix k).length)) a :: windowAtoms (t X) w,
          .cell (t X + 1) k (i X) a))) := by
  apply IsPoly.flatMap_const
  intro a _
  have hj := (isPolyCount_const tm.readDepth).add (hi.subConst (w.nextPrefix k).length)
  simpa only [clauseBits_eq_flatMap, ruleClause_def, List.map_cons, List.cons_append,
    List.flatMap_cons]
    using p.isPoly_windowRule ht w (p.isPoly_entry (p.cell ht hj k a false))
      (p.cell (ht.add (isPolyCount_const 1)) hi k a true)

private noncomputable def cellBits (w : tm.Window) (k : tm.K) (t i rest : ℕ) :
    Option (tm.Letter k) → List Bool
  | some a => p.clauseBits (ruleClause (windowAtoms t w, .cell (t + 1) k i (some a)))
  | none =>
    if rest < tm.readDepth - (w.nextPrefix k).length then
      p.clauseBits (ruleClause (windowAtoms t w, .cell (t + 1) k i none))
    else
      Finset.univ.toList.flatMap fun a =>
        p.clauseBits (ruleClause
          (.cell t k (tm.readDepth + (i - (w.nextPrefix k).length)) a :: windowAtoms t w,
            .cell (t + 1) k i a))

private theorem cellBits_eq (w : tm.Window) (k : tm.K) (t height i : ℕ) (hi : i < height) :
    p.cellBits w k t i (height - 1 - i) (w.nextPrefix k)[i]? =
      (cellRules t height w k i).flatMap (p.clauseBits ∘ ruleClause) := by
  have he (h : (w.nextPrefix k).length ≤ i) :
      height - 1 - i < tm.readDepth - (w.nextPrefix k).length ↔
        ¬tm.readDepth + (i - (w.nextPrefix k).length) < height := by omega
  rcases cellRules_cases t height w k i with ⟨hp, hr⟩ | ⟨hp, hj, hr⟩ | ⟨hp, hj, hr⟩
  · simp [cellBits, hr, hp]
  · simp [List.getElem?_eq_none hp, cellBits, hr, he hp, hj, List.flatMap_map, comp_def]
  · simp [List.getElem?_eq_none hp, cellBits, hr, he hp, Nat.not_lt_of_ge hj]

private theorem isPoly_cellBits {t i rest : (V → List Bool) → ℕ} (ht : IsPolyCount t)
    (hi : IsPolyCount i) (hr : IsPolyCount rest) (w : tm.Window) (k : tm.K) :
    IsPoly (fun X => p.cellBits w k (t X) (i X) (rest X) (w.nextPrefix k)[i X]?) := by
  refine hi.lookup (w.nextPrefix k) (fun a X => p.cellBits w k (t X) (i X) (rest X) a) ?_
  rintro (_ | a) _
  · exact hr.ifLtConst _ (p.isPoly_cellRule ht hi w k none) (p.isPoly_copyRules ht hi w k)
  · exact p.isPoly_cellRule ht hi w k (some a)

private theorem isPoly_windowRules {t height : (V → List Bool) → ℕ} (ht : IsPolyCount t)
    (hh : IsPolyCount height) (w : tm.Window) :
    IsPoly (fun X => (windowRules (t X) (height X) w).flatMap (p.clauseBits ∘ ruleClause)) := by
  have hcontrol := p.isPoly_windowRule ht w (isPoly_const [])
    (p.control (ht.add (isPolyCount_const 1)) (tm.stepOrStay w.toCfg).l
      (tm.stepOrStay w.toCfg).var true)
  simp only [windowRules, List.flatMap_cons, List.flatMap_assoc]
  refine (IsPoly.append ?_ ?_)
  · simpa only [clauseBits_eq_flatMap, comp_def, List.nil_append] using hcontrol
  refine IsPoly.flatMap_const _ _ fun k _ => ?_
  have h := hh.forRange (f := fun X i r => p.cellBits w k (t X) i r (w.nextPrefix k)[i]?)
    (p.isPoly_cellBits (IsPoly.precomp ht Sum.inr) (isPolyCount_length (.inl LoopArg.index))
      (isPolyCount_length (.inl LoopArg.rest)) w k)
  have he (X : V → List Bool) :
      ((List.range (height X)).flatMap fun i =>
        p.cellBits w k (t X) i (height X - 1 - i) (w.nextPrefix k)[i]?) =
        (List.range (height X)).flatMap fun i =>
          (cellRules (t X) (height X) w k i).flatMap (p.clauseBits ∘ ruleClause) :=
    List.flatMap_congr fun i hi => p.cellBits_eq w k _ _ i (List.mem_range.mp hi)
  simpa only [he] using h

private theorem isPoly_step {t height : (V → List Bool) → ℕ} (ht : IsPolyCount t)
    (hh : IsPolyCount height) :
    IsPoly (fun X => p.formulaBits (stepClauses tm (t X) (height X))) := by
  simp only [formulaBits, stepClauses, List.flatMap_map, List.flatMap_assoc]
  exact IsPoly.flatMap_const _ _ fun w _ => p.isPoly_windowRules ht hh w

end Transition

private theorem isPoly_blankCells {height i : (V → List Bool) → ℕ} (hh : IsPolyCount height)
    (hi : IsPolyCount i) (k : tm.K) :
    IsPoly (fun X => (List.range (height X)).flatMap fun j =>
      p.clauseBits [(.cell 0 k (i X + j) none, true)]) :=
  hh.forRange (f := fun X j _ => p.clauseBits [(.cell 0 k (i X + j) none, true)])
    (p.isPoly_unit
      (p.cell (isPolyCount_const 0)
        (IsPolyCount.add (IsPoly.precomp hi Sum.inr)
          (isPolyCount_length (.inl LoopArg.index))) k none true))

private theorem isPoly_inputCells (e : Bool → tm.Γ tm.k₀) {x : (V → List Bool) → List Bool}
    (hx : IsPoly x) :
    IsPoly (fun X => (x X).zipIdx.flatMap fun bi =>
      p.clauseBits [(.cell 0 tm.k₀ bi.2 (some ⟨e bi.1, tm.mem_activeLetters_input _⟩), true)]) := by
  apply hx.forBits (f := fun _ i b =>
    p.clauseBits [(.cell 0 tm.k₀ i (some ⟨e b, tm.mem_activeLetters_input _⟩), true)])
  let hi := isPolyCount_length (.inl LoopArg.index : LoopArg ⊕ V)
  have h (b : Bool) := p.isPoly_unit
    (p.cell (isPolyCount_const 0) hi tm.k₀ (some ⟨e b, tm.mem_activeLetters_input _⟩) true)
  have hbranch := (h true).branch (h false) (.inl .bit) (fun o => o.getD false)
  convert hbranch using 1
  funext X
  cases (X (.inl LoopArg.bit)).head?.getD false <;> rfl

private theorem isPoly_fixedCells (e : Bool → tm.Γ tm.k₀) {x : (V → List Bool) → List Bool}
    (hx : IsPoly x) {bound tail : (V → List Bool) → ℕ}
    (hb : IsPolyCount bound) (ht : IsPolyCount tail) (k : tm.K) :
    IsPoly (fun X => (fixedCells tm ((x X).map e) (bound X) (tail X) k).flatMap
      (fun l => p.clauseBits [l])) := by
  obtain rfl | hk := eq_or_ne k tm.k₀
  · simpa only [fixedCells, ite_true, List.flatMap_append, List.flatMap_map,
      List.range'_eq_map_range, List.length_map, inputLetters, List.zipIdx_map, List.map_map,
      Prod.map, id_eq, comp_def] using
      (p.isPoly_inputCells e hx).append (p.isPoly_blankCells ht (hx.length.add hb) tm.k₀)
  · simpa only [fixedCells, hk, ite_false, List.length_map, List.flatMap_map,
      comp_def, Nat.zero_add]
      using p.isPoly_blankCells ((hx.length.add hb).add ht) (isPolyCount_const 0) k

private theorem isPoly_witnessChoices {start bound : (V → List Bool) → ℕ}
    (hs : IsPolyCount start) (hb : IsPolyCount bound) :
    IsPoly (fun X => p.formulaBits (witnessChoices tm (start X) (bound X))) := by
  classical
  simp only [formulaBits, witnessChoices, List.flatMap_map, clauseBits_eq_flatMap]
  apply hb.forRange (f := fun X j _ =>
    true :: (Finset.univ.toList.flatMap (fun a =>
      p.entryBits (.cell 0 tm.k₀ (start X + j) a, true)) ++ [false]))
  refine isPoly_clause (.flatMap_const _ _ fun a _ => ?_)
  exact p.isPoly_entry (p.cell (isPolyCount_const 0)
    (IsPolyCount.add (IsPoly.precomp hs Sum.inr)
      (isPolyCount_length (.inl LoopArg.index))) tm.k₀ a true)

private theorem isPoly_witnessBlanks {start bound : (V → List Bool) → ℕ}
    (hs : IsPolyCount start) (hb : IsPolyCount bound) :
    IsPoly (fun X => p.formulaBits (witnessBlanks tm (start X) (bound X))) := by
  simp only [formulaBits, witnessBlanks, List.flatMap_map, ruleClause_def, clauseBits_eq_flatMap,
    List.map_singleton, List.singleton_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  apply (hb.subConst 1).forRange (f := fun X j _ =>
    true :: ((p.entryBits (.cell 0 tm.k₀ (start X + j) none, false) ++
      p.entryBits (.cell 0 tm.k₀ (start X + (j + 1)) none, true)) ++ [false]))
  have hi := isPolyCount_length (.inl LoopArg.index : LoopArg ⊕ V)
  have hs' : IsPolyCount (fun X : LoopArg ⊕ V → List Bool => start (X ∘ Sum.inr)) :=
    IsPoly.precomp hs Sum.inr
  exact isPoly_clause ((p.isPoly_entry (p.cell (isPolyCount_const 0)
    (hs'.add hi) tm.k₀ none false)).append (p.isPoly_entry
      (p.cell (isPolyCount_const 0) (hs'.add (hi.add (isPolyCount_const 1))) tm.k₀ none true)))

private theorem isPoly_initial (e : Bool → tm.Γ tm.k₀) {x : (V → List Bool) → List Bool}
    (hx : IsPoly x) {bound tail : (V → List Bool) → ℕ}
    (hb : IsPolyCount bound) (ht : IsPolyCount tail) :
    IsPoly (fun X => p.formulaBits (initialClauses tm ((x X).map e) (bound X) (tail X))) := by
  have h := (p.isPoly_unit (p.control (isPolyCount_const 0) (some tm.main) tm.initialState true)
    |>.append (.flatMap_const Finset.univ.toList _ fun k _ => p.isPoly_fixedCells e hx hb ht k))
  simpa only [initialClauses, formulaBits, fixedStart, List.flatMap_append, List.flatMap_map,
    List.flatMap_cons, List.flatMap_assoc, List.length_map, comp_def] using
    (h.append (p.isPoly_witnessChoices hx.length hb)).append
      (p.isPoly_witnessBlanks hx.length hb)

variable [Finite (tm.Γ tm.k₁)]

private theorem isPoly_finalCells {t height : (V → List Bool) → ℕ} (ht : IsPolyCount t)
    (hh : IsPolyCount height) (c : tm.Cfg) (hc : tm.UsesActiveLetters c) (k : tm.K) :
    IsPoly (fun X => (List.range (height X)).flatMap fun i =>
      Finset.univ.toList.flatMap fun a =>
        p.clauseBits [(.cell (t X) k i a,
          assignment tm (fun _ => c) (fun _ => hc) (.cell (t X) k i a))]) := by
  classical
  let letters := tm.activeStack c hc k
  let row : (V → List Bool) → ℕ → ℕ → List Bool := fun X i _ =>
    Finset.univ.toList.flatMap fun a =>
      p.clauseBits [(.cell (t X) k i a, decide (letters[i]? = a))]
  refine hh.forRange (f := row) ?_
  let hi := isPolyCount_length (.inl LoopArg.index : LoopArg ⊕ V)
  exact hi.lookup letters
    (fun o X => Finset.univ.toList.flatMap fun a =>
      p.clauseBits [(.cell (t (X ∘ Sum.inr)) k (X (.inl .index)).length a, decide (o = a))])
    (fun o _ => .flatMap_const _ _ fun a _ =>
      p.isPoly_unit (p.cell (IsPoly.precomp ht Sum.inr) hi k a (decide (o = a))))

private theorem isPoly_final {t height : (V → List Bool) → ℕ} (ht : IsPolyCount t)
    (hh : IsPolyCount height) (c : tm.Cfg) (hc : tm.UsesActiveLetters c) :
    IsPoly (fun X => p.formulaBits (finalClauses tm (t X) (height X) c hc)) := by
  classical
  simp only [formulaBits, finalClauses, rowAtoms, List.flatMap_map, List.flatMap_append,
    List.flatMap_assoc]
  refine (IsPoly.flatMap_const _ _ fun q _ =>
    p.isPoly_unit (p.control ht q.1 q.2 (decide (c.l = q.1 ∧ c.var = q.2)))).append ?_
  exact IsPoly.flatMap_const _ _ fun k _ => p.isPoly_finalCells ht hh c hc k

/-- A bounded tableau has a polynomial-time printer when its input and unary bounds do. -/
theorem isPoly_tableau (e : Bool → tm.Γ tm.k₀) {x : (V → List Bool) → List Bool}
    (hx : IsPoly x) {bound time : (V → List Bool) → ℕ} (hb : IsPolyCount bound)
    (ht : IsPolyCount time) (y : List (tm.Γ tm.k₁)) :
    IsPoly (fun X => p.formulaBits (clauses tm ((x X).map e) (bound X) (time X) y)) := by
  let tail (X : V → List Bool) := blankCount tm (time X) y.length
  let height (X : V → List Bool) :=
    heightBound tm (x X).length (bound X) (time X) y.length
  have htail : IsPolyCount tail := ((isPolyCount_const _).add
    ((isPolyCount_const tm.maxNextPrefixLength).mul ht)).add (isPolyCount_const y.length)
  have hh : IsPolyCount height := (hx.length.add hb).add htail
  have hinit := p.isPoly_initial e hx hb htail
  have hsteps := ht.forRange (f := fun X t _ => p.formulaBits (stepClauses tm t (height X)))
    (p.isPoly_step (isPolyCount_length (.inl LoopArg.index : LoopArg ⊕ V))
      (IsPoly.precomp hh Sum.inr))
  have hfinal := p.isPoly_final ht hh (haltList tm y) (tm.usesActiveLetters_haltList y)
  simpa only [clauses, formulaBits, List.flatMap_append, List.flatMap_assoc, height,
    List.length_map] using (hinit.append hsteps).append hfinal

end LiteralPrinter

end TauCeti.Propositional.Tableau
