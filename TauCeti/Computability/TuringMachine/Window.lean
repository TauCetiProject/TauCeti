/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.TuringMachine.FiniteAlphabet

/-!
# Finite local windows of a stack machine

The control label and state, together with the fixed-length prefixes of the stacks,
determine the next control and the new portions of the stacks. All remaining letters
are carried across the transition by an index shift.
-/

public section

namespace Turing.FinTM2

open Function

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- A symbol in the finite alphabet used in a computation. -/
abbrev Letter (tm : FinTM2) (k : tm.K) := ↥(tm.activeLetters k)

/-- The control and the window of visible letters at each stack. -/
structure Window (tm : FinTM2) where
  /-- The label and finite control state. -/
  control : Option tm.Λ × tm.σ
  /-- The part of each stack that the next instruction can inspect. -/
  prefixes : ∀ k, {xs : List (tm.Letter k) // xs.length ≤ tm.readDepth}

private theorem finite_shortLists (A : Type*) [Finite A] (d : ℕ) :
    Finite {xs : List A // xs.length ≤ d} := by
  apply Finite.of_injective (f := fun xs (i : Fin d) => xs.val[i.val]?)
  intro xs ys h
  apply Subtype.ext
  apply List.ext_getElem?
  intro j
  by_cases hj : j < d
  · exact congrFun h ⟨j, hj⟩
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- The machine's local windows range over a fixed finite type, independently of the run length
and total stack heights. -/
theorem finite_window (tm : FinTM2) [Finite (tm.Γ tm.k₁)] : Finite tm.Window := by
  have hA (k : tm.K) : Finite (tm.Letter k) := tm.finite_activeLetters k
  let _ (k : tm.K) : Finite {xs : List (tm.Letter k) // xs.length ≤ tm.readDepth} :=
    finite_shortLists _ _
  exact Finite.of_injective (fun w : tm.Window => (w.control, w.prefixes)) (by
    rintro ⟨c, p⟩ ⟨c', p'⟩ h
    cases h
    rfl)

/-- The word on a stack, with its letters in the active alphabet. -/
def activeStack (tm : FinTM2) (c : tm.Cfg) (hc : tm.UsesActiveLetters c) (k : tm.K) :
    List (tm.Letter k) :=
  (c.stk k).attach.map fun a => ⟨a.val, hc k a.val a.property⟩

/-- Forgetting the active-alphabet refinement recovers the original stack. -/
theorem map_val_activeStack (tm : FinTM2) (c : tm.Cfg) (hc : tm.UsesActiveLetters c) (k : tm.K) :
    (tm.activeStack c hc k).map Subtype.val = c.stk k := by
  simp [activeStack, List.map_map, comp_def]

@[simp]
theorem length_activeStack (tm : FinTM2) (c : tm.Cfg) (hc : tm.UsesActiveLetters c) (k : tm.K) :
    (tm.activeStack c hc k).length = (c.stk k).length := by simp [activeStack]

namespace Window

variable {tm : FinTM2}

/-- View a window as a configuration consisting of just its visible prefixes. -/
def toCfg (w : tm.Window) : tm.Cfg :=
  ⟨w.control.1, w.control.2, fun k => (w.prefixes k).val.map Subtype.val⟩

/-- Take the visible window of a configuration. -/
@[expose]
def ofCfg (c : tm.Cfg) (hc : tm.UsesActiveLetters c) : tm.Window :=
  ⟨(c.l, c.var), fun k => ⟨(tm.activeStack c hc k).take tm.readDepth,
    (List.length_take_le _ _)⟩⟩

@[simp]
theorem ofCfg_toCfg_stk (c : tm.Cfg) (hc : tm.UsesActiveLetters c) (k : tm.K) :
    ((ofCfg c hc).toCfg.stk k) = (c.stk k).take tm.readDepth := by
  simp only [ofCfg, toCfg, List.map_take, map_val_activeStack]

private theorem toCfg_usesActiveLetters (w : tm.Window) : tm.UsesActiveLetters w.toCfg := by
  intro k a ha
  have ha' : a ∈ (w.prefixes k).val.map Subtype.val := ha
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha'
  exact b.property

/-- The finite output of the transition on the window alone, expressed in the active alphabet. -/
def nextPrefix (w : tm.Window) (k : tm.K) : List (tm.Letter k) :=
  tm.activeStack (tm.stepOrStay w.toCfg)
    (tm.usesActiveLetters_stepOrStay _ w.toCfg_usesActiveLetters) k

/-- The next control is computed from the window. The rest of each stack is the output
prefix on that stack followed by its original suffix. -/
theorem stepOrStay_eq_append_nextPrefix (c : tm.Cfg) (hc : tm.UsesActiveLetters c) :
    tm.stepOrStay c =
      let w := ofCfg c hc
      let q := tm.stepOrStay w.toCfg
      { q with
        stk := fun k => (w.nextPrefix k).map Subtype.val ++ (c.stk k).drop tm.readDepth } := by
  have h : (ofCfg c hc).toCfg = ⟨c.l, c.var, fun k => (c.stk k).take tm.readDepth⟩ := by
    simp only [ofCfg, toCfg, List.map_take, map_val_activeStack]
    rfl
  simp only [nextPrefix, map_val_activeStack, h]
  rcases c with ⟨_ | l, v, S⟩
  · change TM2.Cfg.mk none v S =
      TM2.Cfg.mk none v (fun k => (S k).take tm.readDepth ++ (S k).drop tm.readDepth)
    simp only [List.take_append_drop]
  · exact TM2.stepAux_eq_window _ _ _ _ (tm.readDepth_stmt_le l)

/-- The new active-alphabet word is the output prefix followed by the original suffix. -/
theorem activeStack_stepOrStay (c : tm.Cfg) (hc : tm.UsesActiveLetters c) (k : tm.K) :
    tm.activeStack (tm.stepOrStay c) (tm.usesActiveLetters_stepOrStay c hc) k =
      (ofCfg c hc).nextPrefix k ++ (tm.activeStack c hc k).drop tm.readDepth := by
  apply List.map_injective_iff.mpr Subtype.val_injective
  have h := congrArg (fun q : tm.Cfg => q.stk k) (stepOrStay_eq_append_nextPrefix c hc)
  simpa only [map_val_activeStack, List.map_append, List.map_drop] using h

end Window

/-- The largest output prefix length over all local windows and stacks. -/
noncomputable def maxNextPrefixLength (tm : FinTM2) [Finite (tm.Γ tm.k₁)] : ℕ :=
  let _ : Finite tm.Window := tm.finite_window
  let _ := Fintype.ofFinite tm.Window
  Finset.univ.sup fun w : tm.Window => Finset.univ.sup fun k => (w.nextPrefix k).length

/-- Each output prefix is bounded by the maximum over the finite set of local windows. -/
theorem length_nextPrefix_le {tm : FinTM2} [Finite (tm.Γ tm.k₁)]
    (w : tm.Window) (k : tm.K) : (w.nextPrefix k).length ≤ tm.maxNextPrefixLength := by
  let _ : Finite tm.Window := tm.finite_window
  let _ := Fintype.ofFinite tm.Window
  exact (Finset.le_sup (f := fun j => (w.nextPrefix j).length) (Finset.mem_univ k)).trans
    (Finset.le_sup (f := fun w' : tm.Window => Finset.univ.sup fun j =>
      (w'.nextPrefix j).length) (Finset.mem_univ w))

/-- Stack length grows by at most one maximal output prefix per extended transition. -/
theorem stackLength_iterate_stepOrStay_le (tm : FinTM2) [Finite (tm.Γ tm.k₁)]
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
    change (c.stk k).length ≤ x.length + tm.maxNextPrefixLength * n at ih
    omega

end Turing.FinTM2
