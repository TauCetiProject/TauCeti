/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.TuringMachine.Scan
public import TauCeti.Logic.Propositional.Encoding
import Mathlib.Data.Sum.Basic
import Mathlib.Tactic.DeriveFintype

/-!
# Searching a SAT certificate by binary digits

A certificate is scanned from left to right. The binary numeral of the queried variable is
compared with each entry's numeral, then restored from the portion already read. This uses time
polynomial in the bit lengths even for variable names of arbitrarily large numerical value.
-/

public section

namespace TauCeti.Propositional

open Std.Sat Turing.TM2 Function

namespace CertificateSearch

/-- Positions in a scan of the tagged list of signed binary numerals. -/
inductive Position
  | entry
  | sign
  | tag
  | digit
  | done
  deriving DecidableEq, Fintype

/-- Finite control of the search. The sign and comparison flag refer to the current entry. -/
structure Control where
  /-- Position in the syntax of the certificate. -/
  pos : Position
  /-- Sign of the current entry. -/
  positive : Bool
  /-- Whether all digits compared in the current entry agree. -/
  equal : Bool
  /-- Whether a matching positive entry has already been seen. -/
  found : Bool

instance : Finite Control :=
  Finite.of_injective
    (fun s : Control => (s.pos, s.positive, s.equal, s.found)) (by
      rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
      cases h
      rfl)

/-- Initial control flags for a fresh certificate search. -/
def initial (found : Bool := false) : Control := ⟨.entry, false, true, found⟩

private def inDigits (s : Control) : Bool := decide (s.pos = .digit)

private def closesEntry (s : Control) (b : Bool) : Bool :=
  decide (s.pos = .tag) && !b

private def afterRead (s : Control) (b : Bool) : Control :=
  match s.pos with
  | .entry => { s with pos := if b then .sign else .done }
  | .sign => { s with pos := .tag, positive := b }
  | .tag => { s with pos := .digit }
  | .digit => { s with pos := .tag }
  | .done => s

private def afterCompare (s : Control) (b : Bool) (r : Option Bool) : Control :=
  { s with pos := .tag, equal := s.equal && (r == some b) }

private def afterEntry (s : Control) (empty : Bool) : Control :=
  initial (s.found || (s.positive && s.equal && empty))

private structure Cursor where
  ctrl : Control
  left : List Bool
  read : List Bool

private def advance (c : Cursor) (b : Bool) : Cursor :=
  if closesEntry c.ctrl b then
    ⟨afterEntry c.ctrl c.left.isEmpty, c.read.reverse ++ c.left, []⟩
  else if inDigits c.ctrl then
    ⟨afterCompare c.ctrl b c.left.head?, c.left.tail, c.left.head?.toList ++ c.read⟩
  else
    { c with ctrl := afterRead c.ctrl b }

private theorem advance_key (c : Cursor) (b : Bool) :
    (advance c b).read.reverse ++ (advance c b).left = c.read.reverse ++ c.left := by
  rw [advance]
  split
  · simp
  · split
    · cases c.left <;> simp [List.append_assoc]
    · rfl

/-- Scan a certificate code for a positive literal with the given binary digits. -/
def search (digits bits : List Bool) : Bool :=
  (bits.foldl advance ⟨initial, digits, []⟩).ctrl.found

private theorem advance_delim (key digits taken : List Bool) (positive eq found : Bool) :
    (BitString.delim digits).foldl advance ⟨⟨.tag, positive, eq, found⟩, key, taken⟩ =
      ⟨initial (found || (positive && eq && (key == digits))), taken.reverse ++ key, []⟩ := by
  induction digits generalizing key taken eq with
  | nil =>
    simp only [BitString.delim_nil, List.foldl_cons, List.foldl_nil, advance, closesEntry,
      decide_true, Bool.not_false, Bool.and_self, ↓reduceIte, afterEntry]
    cases key <;> rfl
  | cons b digits ih =>
    simp only [BitString.delim_cons, List.foldl_cons, advance, closesEntry, inDigits, afterRead,
      afterCompare, reduceCtorEq, decide_true, decide_false, Bool.not_true, Bool.and_false,
      Bool.false_and, ↓reduceIte]
    cases key with
    | nil =>
      simp [ih, Bool.and_false]
    | cons k key =>
      simp only [List.head?_cons, List.tail_cons, Option.toList_some, ih,
        List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
        Option.some_beq_some, List.cons_beq_cons, Bool.and_assoc]

private theorem foldl_encodeClause (digits : List Bool) (C : List (Literal ℕ)) (found : Bool) :
    ((encodeClause C).foldl advance ⟨initial found, digits, []⟩).ctrl.found =
      (found || (C.any fun l => l.2 && (digits == Computability.encodeNat l.1))) := by
  induction C generalizing found with
  | nil => simp [encodeClause_nil, advance, closesEntry, inDigits, initial, afterRead]
  | cons l C ih =>
    simp only [encodeClause_cons, encodeLit_def, List.cons_append, List.foldl_cons,
      List.foldl_append]
    have hhead :
        advance (advance ⟨initial found, digits, []⟩ true) l.2 =
          ⟨⟨.tag, l.2, true, found⟩, digits, []⟩ := by
      simp [advance, initial, afterRead, closesEntry, inDigits]
    rw [hhead, advance_delim]
    simp only [List.reverse_nil, List.nil_append, Bool.and_true, ih, List.any_cons,
      Bool.or_assoc]

/-- On a correctly encoded clause, the search tests membership of the positive literal. -/
theorem search_encodeClause (v : ℕ) (C : List (Literal ℕ)) :
    search (Computability.encodeNat v) (encodeClause C) = true ↔ (v, true) ∈ C := by
  simp only [search, foldl_encodeClause, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq]
  constructor
  · rintro ⟨⟨w, b⟩, hw, hb, h⟩
    have heq := congrArg Computability.decodeNat h
    simp only [Computability.decode_encodeNat] at heq
    subst w
    have hs : b = true := hb
    exact hs ▸ hw
  · intro h
    exact ⟨(v, true), h, rfl, rfl⟩

/-!
### Stack implementation

The witness and the compared prefix are each saved on a work stack. The prefix is restored
after each comparison and the witness is restored at the end of the scan.
-/

/-- The four stacks used while searching the certificate. -/
inductive Stack
  | witness
  | savedWitness
  | query
  | savedQuery
  deriving DecidableEq, Fintype

/-- The search flags and its one-letter buffer, together with a caller's control state. -/
abbrev Registers (ρ : Type) := (ρ × Control) × Option Bool

section StackContents

variable {K : Type} (bits saved key taken : List Bool) (S : K → List Bool)

/-- Contents of the four search stacks together with the caller's stacks. -/
def stackContents : Stack ⊕ K → List Bool :=
  Sum.elim (fun
    | .witness => bits
    | .savedWitness => saved
    | .query => key
    | .savedQuery => taken) S

/-- Reading a local address selects the corresponding witness or query stack. -/
@[simp] theorem stackContents_inl (k : Stack) :
    stackContents bits saved key taken S (.inl k) =
      match k with
      | .witness => bits
      | .savedWitness => saved
      | .query => key
      | .savedQuery => taken := (rfl)

/-- A caller's stack has the contents specified by `S`. -/
@[simp] theorem stackContents_inr (k : K) : stackContents bits saved key taken S (.inr k) = S k :=
  (rfl)

/-- Writing a local address replaces its contents and preserves every other stack. -/
@[simp] theorem update_stackContents_inl [DecidableEq K] (k : Stack) (xs : List Bool) :
    update (stackContents bits saved key taken S) (.inl k) xs =
      match k with
      | .witness => stackContents xs saved key taken S
      | .savedWitness => stackContents bits xs key taken S
      | .query => stackContents bits saved xs taken S
      | .savedQuery => stackContents bits saved key xs S := by
  funext j
  cases k <;> rcases j with (_ | _ | _ | _) | j <;> rfl

/-- Writing a caller's stack preserves all four search stacks. -/
@[simp] theorem update_stackContents_inr [DecidableEq K] (k : K) (xs : List Bool) :
    update (stackContents bits saved key taken S) (.inr k) xs =
      stackContents bits saved key taken (update S k xs) :=
  Sum.update_elim_inr ..

/-- Empty search stacks together with empty caller stacks form the empty store. -/
@[simp] theorem stackContents_empty :
    stackContents [] [] [] [] (fun _ : K => []) = fun _ => [] := by
  funext k
  rcases k with (_ | _ | _ | _) | k <;> rfl

end StackContents

section Machine

variable {K ρ : Type} [DecidableEq K]

private abbrev Statement := Stmt (fun _ : Stack ⊕ K => Bool) Unit (Registers ρ)

private abbrev SearchProgram := Turing.TM2.Program (fun _ : Stack ⊕ K => Bool) (Registers ρ)

private def compare : Statement (K := K) (ρ := ρ) :=
  .pop (.inl .query) (fun s r => ((s.1.1, afterCompare s.1.2 (s.2.getD false) r), r))
    (.branch (fun s => s.2.isSome)
      (.push (.inl .savedQuery) (fun s => s.2.getD false) .halt) .halt)

private def matchDigit : Statement (K := K) (ρ := ρ) :=
  .branch (fun s => inDigits s.1.2) compare
    (.load (fun s => ((s.1.1, afterRead s.1.2 (s.2.getD false)), s.2)) .halt)

private def finishEntry : Statement (K := K) (ρ := ρ) :=
  .peek (.inl .query) (fun s r => ((s.1.1, afterEntry s.1.2 r.isNone), s.2)) .halt

private def step : SearchProgram (K := K) (ρ := ρ) :=
  .seq (.instruction (.push (.inl .savedWitness) (fun s => s.2.getD false) .halt))
    (.branch (fun s => closesEntry s.1.2 (s.2.getD false))
      (.seq (.instruction finishEntry) (Turing.TM2.Program.drain (.inl .savedQuery)
        (some ((.inl .query), false))))
      (.instruction matchDigit))

private def reset : Statement (K := K) (ρ := ρ) :=
  .load (fun s => ((s.1.1, initial), none)) .halt

private def scanWitness : SearchProgram (K := K) (ρ := ρ) :=
  Turing.TM2.Program.scan (.inl .witness) (fun s r => (s.1, r)) (fun s => s.2.isSome) step

/-- Search the witness stack for the positive literal named by the query stack. -/
def program : Turing.TM2.Program (fun _ : Stack ⊕ K => Bool) (Registers ρ) :=
  .seq (.instruction reset)
    (.seq scanWitness
      (.seq (Turing.TM2.Program.drain (.inl .savedQuery) (some ((.inl .query), false)))
        (Turing.TM2.Program.drain (.inl .savedWitness) (some ((.inl .witness), false)))))

/-- Move the buffered query prefix back onto the query stack, restoring its order. -/
theorem eval_restore_query (context : ρ) (ctrl : Control) (r : Option Bool)
    (bits saved key taken : List Bool) (S : K → List Bool) :
    ∃ n ≤ 3 * taken.length + 2,
      Turing.TM2.Program.Eval (Turing.TM2.Program.drain (.inl .savedQuery)
          (some (.inl .query, false)))
        (((context, ctrl), r), stackContents bits saved key taken S) n
        (((context, ctrl), none), stackContents bits saved (taken.reverse ++ key) [] S) := by
  simpa only [stackContents_inl, update_stackContents_inl]
    using Turing.TM2.Program.eval_drain_some (src := .inl Stack.savedQuery)
      (dst := .inl Stack.query) (by simp) false (context, ctrl) r
      (stackContents bits saved key taken S)

private theorem eval_matchDigit (context : ρ) (c : Cursor) (b : Bool)
    (bits saved : List Bool) (S : K → List Bool) (h : closesEntry c.ctrl b = false) :
    ∃ r, Turing.TM2.Program.Eval (.instruction matchDigit)
      (((context, c.ctrl), some b), stackContents bits saved c.left c.read S) 1
      (((context, (advance c b).ctrl), r),
        stackContents bits saved (advance c b).left (advance c b).read S) := by
  let s := (((context, c.ctrl), some b), stackContents bits saved c.left c.read S)
  let out := Turing.TM2.Program.execute matchDigit s
  refine ⟨out.1.2, ?_⟩
  have hstep := Turing.TM2.Program.Eval.instruction matchDigit s
  cases hd : inDigits c.ctrl
  · simpa [out, s, matchDigit, Turing.TM2.Program.execute_def, advance, h, hd] using hstep
  · cases hs : c.left <;>
      simpa [out, s, matchDigit, compare, Turing.TM2.Program.execute_def,
        advance, h, hd, hs] using hstep

private theorem eval_step (context : ρ) (c : Cursor) (b : Bool)
    (bits saved : List Bool) (S : K → List Bool) :
    ∃ n ≤ 3 * c.read.length + 5, ∃ r, Turing.TM2.Program.Eval step
      (((context, c.ctrl), some b), stackContents bits saved c.left c.read S) n
      (((context, (advance c b).ctrl), r),
        stackContents bits (b :: saved) (advance c b).left (advance c b).read S) := by
  let before := (((context, c.ctrl), some b), stackContents bits saved c.left c.read S)
  have hp : Turing.TM2.Program.Eval
      (.instruction (.push (.inl .savedWitness) (fun s : Registers ρ => s.2.getD false) .halt))
      before 1 (((context, c.ctrl), some b), stackContents bits (b :: saved) c.left c.read S) := by
    simpa only [before, Turing.TM2.Program.execute_def, stepAux, Option.getD_some,
      stackContents_inl, update_stackContents_inl] using
      Turing.TM2.Program.Eval.instruction (.push (.inl .savedWitness)
        (fun s : Registers ρ => s.2.getD false) .halt) before
  cases h : closesEntry c.ctrl b with
  | false =>
    obtain ⟨r, hr⟩ := eval_matchDigit context c b bits (b :: saved) S h
    exact ⟨3, by omega, r, .seq hp (.branch_false h hr)⟩
  | true =>
    let ctrl := afterEntry c.ctrl c.left.isEmpty
    have hpeek : Turing.TM2.Program.Eval (.instruction finishEntry)
        (((context, c.ctrl), some b), stackContents bits (b :: saved) c.left c.read S) 1
        (((context, ctrl), some b), stackContents bits (b :: saved) c.left c.read S) := by
      have htest : c.left.head?.isNone = c.left.isEmpty := by
        rw [Bool.eq_iff_iff]
        simp
      simpa [finishEntry, Turing.TM2.Program.execute_def, ctrl, htest] using
        Turing.TM2.Program.Eval.instruction finishEntry
          (((context, c.ctrl), some b), stackContents bits (b :: saved) c.left c.read S)
    obtain ⟨n, hn, hnrun⟩ := eval_restore_query context ctrl (some b) bits (b :: saved)
      c.left c.read S
    refine ⟨n + 1 + 1 + 1, by omega, none, ?_⟩
    · have hdone := Turing.TM2.Program.Eval.seq hp
        (Turing.TM2.Program.Eval.branch_true
          (test := fun s : Registers ρ => closesEntry s.1.2 (s.2.getD false))
          (p := .seq (.instruction finishEntry)
            (Turing.TM2.Program.drain (.inl .savedQuery) (some ((.inl .query), false))))
          (q := .instruction matchDigit) h (.seq hpeek hnrun))
      simpa only [before, step, advance, h, ↓reduceIte, ctrl] using hdone

private theorem comparedLength_le (c : Cursor) {key : List Bool}
    (h : c.read.reverse ++ c.left = key) : c.read.length ≤ key.length := by
  simpa only [h, List.length_reverse] using
    (List.sublist_append_left c.read.reverse c.left).length_le

private theorem eval_scanWitness (context : ρ) (bits key : List Bool) (S : K → List Bool) :
    let result := bits.foldl advance ⟨initial, key, []⟩
    ∃ n ≤ (3 * key.length + 7) * bits.length + 2, result.read.reverse ++ result.left = key ∧
      Turing.TM2.Program.Eval scanWitness
        (((context, initial), none), stackContents bits [] key [] S) n
        (((context, result.ctrl), none),
          stackContents [] bits.reverse result.left result.read S) := by
  let R : Cursor × List Bool → List Bool →
      Turing.TM2.Program.Store (fun _ : Stack ⊕ K => Bool) (Registers ρ) → Prop :=
    fun p xs s => p.1.read.reverse ++ p.1.left = key ∧
      ∃ r, s = (((context, p.1.ctrl), r), stackContents xs p.2 p.1.left p.1.read S)
  have hsrc (p : Cursor × List Bool) (xs : List Bool) (s) (hs : R p xs s) :
      s.2 (.inl .witness) = xs := by
    obtain ⟨r, rfl⟩ := hs.2
    rfl
  have hbody (p : Cursor × List Bool) (b : Bool) (xs : List Bool) (s)
      (hs : R p (b :: xs) s) :
      ∃ n ≤ 3 * key.length + 5, ∃ t,
        R (advance p.1 b, b :: p.2) xs t ∧
          Turing.TM2.Program.Eval step ((s.1.1, some b), update s.2 (.inl .witness) xs) n t := by
    obtain ⟨r, rfl⟩ := hs.2
    obtain ⟨n, hn, r', hrun⟩ := eval_step context p.1 b xs p.2 S
    have hsize := comparedLength_le p.1 hs.1
    refine ⟨n, hn.trans (by omega), _, ⟨(advance_key p.1 b).trans hs.1, r', rfl⟩, ?_⟩
    simpa only [update_stackContents_inl] using hrun
  let c : Cursor := ⟨initial, key, []⟩
  have hstart : R (c, []) bits (((context, initial), none), stackContents bits [] key [] S) :=
    ⟨rfl, none, rfl⟩
  let advancePair (p : Cursor × List Bool) (b : Bool) := (advance p.1 b, b :: p.2)
  obtain ⟨n, hn, t, ht, hrun⟩ := Turing.TM2.Program.eval_scan
    (Γ := fun _ : Stack ⊕ K => Bool) (σ := Registers ρ) (.inl Stack.witness)
    (fun s r => (s.1, r)) (fun s => s.2.isSome)
    step advancePair (3 * key.length + 5) R (fun _ _ _ _ => rfl)
    hsrc hbody hstart
  rw [List.foldl_hom₂ bits Prod.mk advance (fun xs b => b :: xs) advancePair c []
    (fun _ _ _ => rfl), List.foldl_flip_cons_eq_append', List.append_nil] at ht
  obtain ⟨htrace, r', rfl⟩ := ht
  exact ⟨n, hn, htrace, hrun⟩

/-- Searching uses a polynomial number of TM2 steps and restores both the query and the witness.
It preserves the caller's stacks and control state. -/
theorem eval_program (context : ρ) (start : Control) (r : Option Bool)
    (bits key : List Bool) (S : K → List Bool) :
    ∃ n ≤ (3 * key.length + 7) * bits.length + 3 * bits.length + 3 * key.length + 7,
      ∃ result : Control, result.found = search key bits ∧
        Turing.TM2.Program.Eval program
          (((context, start), r), stackContents bits [] key [] S) n
          (((context, result), none), stackContents bits [] key [] S) := by
  let result := bits.foldl advance ⟨initial, key, []⟩
  obtain ⟨n, hn, hkey, hrun⟩ := eval_scanWitness context bits key S
  obtain ⟨nq, hnq, hq⟩ := eval_restore_query context result.ctrl none [] bits.reverse
    result.left result.read S
  rw [hkey] at hq
  obtain ⟨nw, hnw, hw⟩ := Turing.TM2.Program.eval_drain_some
    (src := .inl Stack.savedWitness) (dst := .inl Stack.witness) (by simp) false
    (context, result.ctrl) none (stackContents [] bits.reverse key [] S)
  simp only [stackContents_inl, update_stackContents_inl,
    List.reverse_reverse, List.append_nil, List.length_reverse] at hw hnw
  have hsize := comparedLength_le result hkey
  refine ⟨nw + nq + n + 1, ?_, result.ctrl, rfl, ?_⟩
  · omega
  · have hreset := Turing.TM2.Program.Eval.instruction reset
      (((context, start), r), stackContents bits [] key [] S)
    simp only [Turing.TM2.Program.execute_def, reset, stepAux] at hreset
    have hdone := Turing.TM2.Program.Eval.seq hreset
      (Turing.TM2.Program.Eval.seq hrun (Turing.TM2.Program.Eval.seq hq hw))
    simpa only [program, reset, Nat.add_assoc] using hdone

end Machine

end CertificateSearch

end TauCeti.Propositional
