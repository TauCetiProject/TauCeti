/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SAT.WitnessSearch
public import TauCeti.Computability.PolyTime

/-!
# Checking a CNF under a certificate assignment

The verifier scans the clauses using the assignment supplied by the witness. A variable is
true when the witness search finds a completed positive entry for its binary numeral before
the first list terminator. Any witness string defines an assignment, including an unfinished
encoding.

On paired input, the TM2 program separates the formula and witness into two stacks and
checks the formula one literal at a time. `checkPair_eq_true_iff` characterizes all accepted
strings. `isPolyTime_checkPair` gives the polynomial-time verifier for SAT certificates.
-/

public section

namespace TauCeti.Propositional.CNFCertificateVerifier

open Std.Sat Function Turing.TM2
open TauCeti.Computability (Program)

/-- The payload stores the sign while reading a literal's numeral. -/
private abbrev Position := CNFParseState × Bool

private def nextPosition : Position → Bool → Position :=
  CNFParseState.withPayload fun phase positive b =>
    match phase with
    | .sign => b
    | .numeral _ => b && positive
    | .digit => positive
    | _ => false

private structure Control where
  pos : Position
  clauseSat : Bool
  prefixSat : Bool
  deriving Fintype

private structure Scan where
  ctrl : Control
  digits : List Bool

private def start : Scan := ⟨⟨(.clause, false), false, true⟩, []⟩

private def closesLiteral (p : Position) (b : Bool) : Bool :=
  match p.1 with
  | .numeral canonical => !b && canonical
  | _ => false

private theorem closesLiteral_true (p : Position) : closesLiteral p true = false := by
  rcases p with ⟨p, _⟩
  cases p <;> rfl

private def readingDigit (p : Position) : Bool := p.1 == .digit

private def nextControl (s : Control) (b value : Bool) : Control :=
  let closeClause := s.pos.1 == .literal && !b
  { pos := nextPosition s.pos b
    clauseSat := if closeClause then false else
      s.clauseSat || (closesLiteral s.pos b && (value == s.pos.2))
    prefixSat := if closeClause then s.prefixSat && s.clauseSat else s.prefixSat }

private def advance (w : List Bool) (s : Scan) (b : Bool) : Scan :=
  if closesLiteral s.ctrl.pos b then
    ⟨nextControl s.ctrl b (CertificateSearch.search s.digits.reverse w), []⟩
  else if readingDigit s.ctrl.pos then ⟨nextControl s.ctrl b false, b :: s.digits⟩
  else ⟨nextControl s.ctrl b false, s.digits⟩

section

variable {w ds : List Bool} {sat all positive canonical b : Bool}

attribute [local simp] advance closesLiteral readingDigit nextControl nextPosition
  CNFParseState.withPayload CNFParseState.next

private theorem advance_clause_true :
    advance w ⟨⟨(.clause, false), sat, all⟩, ds⟩ true =
      ⟨⟨(.literal, false), sat, all⟩, ds⟩ := by simp

private theorem advance_clause_false :
    advance w ⟨⟨(.clause, false), sat, all⟩, ds⟩ false =
      ⟨⟨(.done, false), sat, all⟩, ds⟩ := by simp

private theorem advance_literal_true :
    advance w ⟨⟨(.literal, false), sat, all⟩, ds⟩ true =
      ⟨⟨(.sign, false), sat, all⟩, ds⟩ := by simp

private theorem advance_literal_false :
    advance w ⟨⟨(.literal, false), sat, all⟩, ds⟩ false =
      ⟨⟨(.clause, false), false, all && sat⟩, ds⟩ := by simp

private theorem advance_sign :
    advance w ⟨⟨(.sign, false), sat, all⟩, ds⟩ b = ⟨⟨(.numeral true, b), sat, all⟩, ds⟩ := by simp

private theorem advance_numeral_true :
    advance w ⟨⟨(.numeral canonical, positive), sat, all⟩, ds⟩ true =
      ⟨⟨(.digit, positive), sat, all⟩, ds⟩ := by simp

private theorem advance_numeral_close :
    advance w ⟨⟨(.numeral true, positive), sat, all⟩, ds⟩ false =
      ⟨⟨(.literal, false), sat || (CertificateSearch.search ds.reverse w == positive),
        all⟩, []⟩ := by simp

private theorem advance_digit :
    advance w ⟨⟨(.digit, positive), sat, all⟩, ds⟩ b =
      ⟨⟨(.numeral b, positive), sat, all⟩, b :: ds⟩ := by
  simp

end

private def accepted (s : Control) : Bool := decide (s.pos.1 = .done) && s.prefixSat

/-- Check a formula field under the assignment obtained by searching an arbitrary witness. -/
def check (bits w : List Bool) : Bool := accepted (bits.foldl (advance w) start).ctrl

private theorem advance_length_le (w : List Bool) (s : Scan) (b : Bool) :
    (advance w s b).digits.length ≤ s.digits.length + 1 := by
  rw [advance]
  split
  · exact Nat.zero_le _
  · split <;> simp

private abbrev taggedDigits (digits : List Bool) := digits.flatMap fun b => [true, b]

private theorem foldl_num (w digits pending : List Bool) (positive canonical sat all : Bool) :
    ((taggedDigits digits).foldl (advance w)
      ⟨⟨(.numeral canonical, positive), sat, all⟩, pending⟩) =
      ⟨⟨(.numeral (digits.getLast?.getD canonical), positive), sat, all⟩,
        digits.reverse ++ pending⟩ := by
  induction digits generalizing canonical pending with
  | nil => rfl
  | cons b digits ih =>
    simp only [taggedDigits, List.flatMap_cons, List.cons_append, List.nil_append,
      List.foldl_cons, advance_numeral_true, advance_digit]
    rw [ih (b :: pending) b]
    cases digits <;> simp [List.reverse_cons, List.append_assoc, List.getLast?_cons]

private theorem foldl_lit (w : List Bool) (v : ℕ) (b sat all : Bool) :
    ((true :: encodeLit (v, b)).foldl (advance w) ⟨⟨(.literal, false), sat, all⟩, []⟩) =
      ⟨⟨(.literal, false), sat || (CertificateSearch.search (Computability.encodeNat v) w == b),
        all⟩, []⟩ := by
  simp only [encodeLit_def, BitString.delim_eq_flatMap, List.foldl_cons, advance_literal_true,
    advance_sign, List.foldl_append, foldl_num, Computability.getLast?_encodeNat_getD,
    List.append_nil, List.foldl_nil, advance_numeral_close, List.reverse_reverse]

private def assignment (w : List Bool) (v : ℕ) : Bool :=
  CertificateSearch.search (Computability.encodeNat v) w

private theorem foldl_clause (w : List Bool) (C : List (Literal ℕ)) (sat all : Bool) :
    (encodeClause C).foldl (advance w) ⟨⟨(.literal, false), sat, all⟩, []⟩ =
      ⟨⟨(.clause, false), false,
        all && (sat || (C.any fun l => assignment w l.1 == l.2))⟩, []⟩ := by
  induction C generalizing sat with
  | nil => simp [advance_literal_false]
  | cons l C ih =>
    rcases l with ⟨v, b⟩
    rw [encodeClause_cons, ← List.cons_append, List.foldl_append, foldl_lit, ih]
    simp [assignment, Bool.or_assoc]

private theorem foldl_cnf (w : List Bool) (F : List (List (Literal ℕ))) (all : Bool) :
    (encodeCNF F).foldl (advance w) ⟨⟨(.clause, false), false, all⟩, []⟩ =
      ⟨⟨(.done, false), false,
        all && (F.all fun C => C.any fun l => assignment w l.1 == l.2)⟩, []⟩ := by
  induction F generalizing all with
  | nil => simp [advance_clause_false]
  | cons C F ih =>
    simp only [encodeCNF_cons, List.foldl_cons, advance_clause_true, List.foldl_append,
      foldl_clause, ih]
    simp [Bool.and_assoc]

/-- On a complete CNF code, the checker evaluates the formula under the certificate assignment. -/
theorem check_encodeCNF_eq_true_iff (F : List (List (Literal ℕ))) (w : List Bool) :
    check (encodeCNF F) w = true ↔
      Models (fun v => CertificateSearch.search (Computability.encodeNat v) w)
        (cnfOfLists F : Set (Clause ℕ)) := by
  simp only [check, start, foldl_cnf, accepted, decide_true, Bool.true_and, List.all_eq_true,
    List.any_eq_true, beq_iff_eq, models_cnfOfLists_iff, assignment]

/-- Acceptance requires a complete, canonical formula code. -/
private theorem exists_encodeCNF_of_check {bits w : List Bool} (h : check bits w = true) :
    ∃ F, encodeCNF F = bits := by
  apply CNFParseState.mem_range_encodeCNF_of_done (fun s : Scan => s.ctrl.pos.1)
    (advance w) ?_ start rfl bits ?_
  · intro s b
    simp only [advance]
    split <;> first | rfl | (split <;> rfl)
  · exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

/-- The formula field is accepted exactly when it is canonical and satisfied by the assignment
obtained from the completed positive entries of the witness field. -/
theorem check_eq_true_iff (x w : List Bool) :
    check x w = true ↔ ∃ F, x = encodeCNF F ∧
      Models (fun v => CertificateSearch.search (Computability.encodeNat v) w)
        (cnfOfLists F : Set (Clause ℕ)) := by
  constructor
  · intro h
    obtain ⟨F, rfl⟩ := exists_encodeCNF_of_check h
    exact ⟨F, rfl, (check_encodeCNF_eq_true_iff F w).mp h⟩
  · rintro ⟨F, rfl, h⟩
    exact (check_encodeCNF_eq_true_iff F w).mpr h

/-!
### TM2 verification

The formula is consumed once. The machine collects each variable's digits in reverse,
restores their order, and calls the certificate search before continuing the formula scan.
-/

open BitString (PairDecoder)
open BitString.PairDecoder (Phase)

open CertificateSearch (stackContents stackContents_empty stackContents_inl stackContents_inr
  update_stackContents_inl update_stackContents_inr)

private abbrev K := CertificateSearch.Stack ⊕ Unit

private abbrev Registers := CertificateSearch.Registers (Control × Phase)

private abbrev Instruction := Stmt (fun _ : K => Bool) Unit Registers

private abbrev VerifierProgram := Program (fun _ : K => Bool) Registers

private abbrev Store := Program.Store (fun _ : K => Bool) Registers

private abbrev input : K := .inr ()

private abbrev witness : K := .inl .witness

private abbrev savedWitness : K := .inl .savedWitness

private abbrev query : K := .inl .query

private abbrev digitsStack : K := .inl .savedQuery

private theorem update_input (w saved key taken x xs : List Bool) :
    update (stackContents w saved key taken fun _ : Unit => x) input xs =
      stackContents w saved key taken fun _ : Unit => xs := by
  rw [update_stackContents_inr, update_eq_const_of_subsingleton]
  rfl

private def store (s : Scan) (phase : Phase) (search : CertificateSearch.Control)
    (b : Option Bool) (x w : List Bool) : Store :=
  ((((s.ctrl, phase), search), b), stackContents w [] [] s.digits fun _ => x)

private def digitOrTag : Instruction :=
  let next : Instruction :=
    .load (fun s => (((nextControl s.1.1.1 (s.2.getD false) false, s.1.1.2), s.1.2), s.2)) .halt
  .branch (fun s => readingDigit s.1.1.1.pos)
    (.push digitsStack (fun s => s.2.getD false) next) next

private def commitLiteral : Instruction :=
  .load (fun s => (((nextControl s.1.1.1 false s.1.2.found, s.1.1.2), s.1.2), s.2)) .halt

private def finishLiteral : VerifierProgram :=
  .seq (Program.transfer digitsStack query false)
    (.seq CertificateSearch.program
      (.seq (Program.clear query) (.instruction commitLiteral)))

private def formulaStep : VerifierProgram :=
  .branch (fun s => closesLiteral s.1.1.1.pos (s.2.getD false))
    finishLiteral (.instruction digitOrTag)

private def evalFormula : VerifierProgram :=
  Program.scan input (fun s b => (s.1, b)) (fun s => s.2.isSome) formulaStep

private def stepBound (d w : ℕ) := (3 * d + 7) * w + 3 * w + 9 * d + 13

private theorem stepBound_mono {d d' w w' : ℕ} (hd : d ≤ d') (hw : w ≤ w') :
    stepBound d w ≤ stepBound d' w' := by
  unfold stepBound
  gcongr

private theorem eval_formulaStep (s : Scan) (phase : Phase) (z : CertificateSearch.Control)
    (b : Bool) (x w : List Bool) :
    ∃ n ≤ stepBound s.digits.length w.length, ∃ z' r,
      Program.Eval formulaStep (store s phase z (some b) x w) n
        (store (advance w s b) phase z' r x w) := by
  cases h : closesLiteral s.ctrl.pos b with
  | false =>
    refine ⟨2, by unfold stepBound; omega, z, some b, .branch_false h ?_⟩
    apply Program.Eval.instruction_of_execute
    cases hm : readingDigit s.ctrl.pos <;>
      simp only [digitOrTag, store, Stmt.execute_def, stepAux, hm,
        Option.getD_some, stackContents_inl, update_stackContents_inl, cond_eq_ite,
        Bool.false_eq_true, ↓reduceIte, advance, h]
  | true =>
    have hb : b = false := by
      cases b
      · rfl
      · simp only [closesLiteral_true, Bool.false_eq_true] at h
    subst b
    obtain ⟨nr, hnr, hr⟩ := CertificateSearch.eval_restore_query (s.ctrl, phase) z
      (some false) w [] [] s.digits (fun (_ : Unit) => x)
    rw [List.append_nil] at hr
    obtain ⟨ns, hns, z', hz', hs⟩ := CertificateSearch.eval_program (s.ctrl, phase) z none w
      s.digits.reverse (fun (_ : Unit) => x)
    obtain ⟨nc, hnc, hc⟩ := Program.eval_clear query
      ((s.ctrl, phase), z') none (stackContents w [] s.digits.reverse [] fun _ => x)
    simp only [stackContents_inl, update_stackContents_inl,
      List.length_reverse] at hc hnc
    have hfinish : Program.Eval (.instruction commitLiteral)
        ((((s.ctrl, phase), z'), none), stackContents w [] [] [] fun _ => x) 1
        (store (advance w s false) phase z' none x w) := by
      apply Program.Eval.instruction_of_execute
      simp only [commitLiteral, Stmt.execute_def, stepAux, hz', store,
        advance, h, ↓reduceIte]
    simp only [List.length_reverse] at hns
    refine ⟨(1 + nc + ns + nr) + 1, ?_, z', none, ?_⟩
    · unfold stepBound
      omega
    · exact .branch_true h (.seq hr (.seq hs (.seq hc hfinish)))

private theorem eval_formula (x w : List Bool) (phase : Phase)
    (z : CertificateSearch.Control) :
    ∃ n ≤ (stepBound x.length w.length + 2) * x.length + 2, ∃ z',
      (x.foldl (advance w) start).digits.length ≤ x.length ∧
        Program.Eval evalFormula (store start phase z none x w) n
          (store (x.foldl (advance w) start) phase z' none [] w) := by
  let R : Scan → List Bool → Store → Prop := fun s xs t =>
    s.digits.length + xs.length ≤ x.length ∧ ∃ z r, t = store s phase z r xs w
  have hsrc (s : Scan) (xs : List Bool) (t) (h : R s xs t) : t.2 input = xs := by
    obtain ⟨z, r, rfl⟩ := h.2
    exact stackContents_inr ..
  have hbody (s : Scan) (b : Bool) (xs : List Bool) (t) (h : R s (b :: xs) t) :
      ∃ n ≤ stepBound x.length w.length, ∃ u,
        R (advance w s b) xs u ∧
          Program.Eval formulaStep ((t.1.1, some b), update t.2 input xs) n u := by
    obtain ⟨z, r, rfl⟩ := h.2
    obtain ⟨n, hn, z', r', hr⟩ := eval_formulaStep s phase z b xs w
    have hd : s.digits.length ≤ x.length := by
      have := h.1
      omega
    have hbound := stepBound_mono hd (le_refl w.length)
    have hlen := advance_length_le w s b
    refine ⟨n, hn.trans hbound, _, ⟨?_, z', r', rfl⟩, ?_⟩
    · have hx := h.1
      simp only [List.length_cons] at hx
      omega
    · simpa only [store, update_input] using hr
  have hstart : R start x (store start phase z none x w) := ⟨by simp [start], z, none, rfl⟩
  obtain ⟨n, hn, t, ht, hr⟩ := Program.eval_scan
    (Γ := fun _ : K => Bool) (σ := Registers) input (fun s b => (s.1, b)) (fun s => s.2.isSome)
    formulaStep (advance w) _ R (fun _ _ _ _ => rfl) hsrc hbody hstart
  obtain ⟨hd, z', r, rfl⟩ := ht
  exact ⟨n, hn, z', by simpa using hd, hr⟩

/-!
### Paired inputs

A first scan distributes the formula and certificate over separate stacks. The two transfers
restore the order of the fields. The result is accepted only if the first field's closing tag
was read.
-/

/-- Split the paired input and check the formula using its second field as an arbitrary witness. -/
def checkPair (bits : List Bool) : Bool :=
  match BitString.unpair bits with
  | some (x, w) => check x w
  | none => false

@[simp]
theorem checkPair_pair (x w : List Bool) : checkPair (BitString.pair x w) = check x w := by
  simp [checkPair]

/-- A bit string is accepted exactly when it pairs a canonical formula code with a certificate
whose completed positive entries induce a satisfying assignment. -/
theorem checkPair_eq_true_iff (bits : List Bool) :
    checkPair bits = true ↔ ∃ F w, bits = BitString.pair (encodeCNF F) w ∧
      Models (fun v => CertificateSearch.search (Computability.encodeNat v) w)
        (cnfOfLists F : Set (Clause ℕ)) := by
  constructor
  · intro h
    cases hd : BitString.unpair bits with
    | none => simp [checkPair, hd] at h
    | some fields =>
      obtain ⟨x, w⟩ := fields
      have hx : check x w = true := by simpa only [checkPair, hd] using h
      obtain ⟨F, rfl, hF⟩ := (check_eq_true_iff x w).mp hx
      exact ⟨F, w, BitString.unpair_eq_some_iff.mp hd, hF⟩
  · rintro ⟨F, w, rfl, h⟩
    simpa only [checkPair_pair] using (check_encodeCNF_eq_true_iff F w).mpr h

private def advanceField : Instruction :=
  .load (fun s => (((s.1.1.1, s.1.1.2.next (s.2.getD false)), s.1.2), s.2)) .halt

private def splitStep : Instruction :=
  .branch (fun s => decide (s.1.1.2 = .bit))
    (.push witness (fun s => s.2.getD false) advanceField)
    (.branch (fun s => decide (s.1.1.2 = .suffix))
      (.push savedWitness (fun s => s.2.getD false) advanceField) advanceField)

private def split : VerifierProgram :=
  .seq (Program.scan input (fun s b => (s.1, b)) (fun s => s.2.isSome)
    (.instruction splitStep))
    (.seq (Program.transfer witness input false)
      (Program.transfer savedWitness witness false))

private def initial : Registers :=
  (((start.ctrl, .tag), CertificateSearch.initial), none)

private def splitStore (f : PairDecoder) (b : Option Bool) (xs : List Bool) : Store :=
  ((((start.ctrl, f.phase), CertificateSearch.initial), b),
    stackContents f.firstRev f.secondRev [] [] fun _ => xs)

private theorem eval_splitStep (f : PairDecoder) (b : Bool) (xs : List Bool) :
    Program.Eval (.instruction splitStep)
      (splitStore f (some b) xs) 1 (splitStore (f.step b) (some b) xs) := by
  apply Program.Eval.instruction_of_execute
  rcases f with ⟨phase, form, cert⟩
  cases phase <;>
    simp only [splitStep, advanceField, splitStore, Stmt.execute_def, stepAux,
      reduceCtorEq, decide_false, decide_true, Option.getD_some, stackContents_inl,
      update_stackContents_inl, Phase.next_tag, Phase.next_bit, Phase.next_suffix,
      cond_eq_ite, Bool.false_eq_true, ↓reduceIte, PairDecoder.step_tag, PairDecoder.step_bit,
      PairDecoder.step_suffix]


private theorem eval_split (bits : List Bool) :
    let f := PairDecoder.read bits
    ∃ n ≤ 6 * bits.length + 6, f.firstRev.length + f.secondRev.length ≤ bits.length ∧
      Program.Eval split (initial, update (fun _ => []) input bits) n
        (store start f.phase CertificateSearch.initial none
          f.firstRev.reverse f.secondRev.reverse) := by
  let R : PairDecoder → List Bool → Store → Prop := fun f xs s =>
    ∃ r, s = splitStore f r xs
  have hsrc (f xs s) (h : R f xs s) : s.2 input = xs := by
    obtain ⟨r, rfl⟩ := h
    exact stackContents_inr ..
  have hbody (f b xs s) (h : R f (b :: xs) s) :
      ∃ n ≤ 1, ∃ t, R (f.step b) xs t ∧
        Program.Eval (.instruction splitStep) ((s.1.1, some b), update s.2 input xs)
          n t := by
    obtain ⟨r, rfl⟩ := h
    refine ⟨1, le_rfl, _, ⟨some b, rfl⟩, ?_⟩
    simpa only [splitStore, update_input] using eval_splitStep f b xs
  have hstart : R (PairDecoder.read []) bits (splitStore (PairDecoder.read []) none bits) :=
    ⟨none, rfl⟩
  obtain ⟨n, hn, t, ht, h⟩ := Program.eval_scan
    (Γ := fun _ : K => Bool) (σ := Registers) input (fun s b => (s.1, b)) (fun s => s.2.isSome)
    _ PairDecoder.step 1 R (fun _ _ _ _ => rfl) hsrc hbody hstart
  rw [PairDecoder.foldl_step_read, List.nil_append] at ht
  let f := PairDecoder.read bits
  obtain ⟨r, rfl⟩ := ht
  have hsize : f.firstRev.length + f.secondRev.length ≤ bits.length :=
    PairDecoder.length_fields_le bits
  obtain ⟨nf, hnf, hf⟩ := Program.eval_transfer
    (src := witness) (dst := input) (by decide) false
    ((start.ctrl, f.phase), CertificateSearch.initial) none
    (stackContents f.firstRev f.secondRev [] [] fun _ => [])
  simp only [stackContents_inl, stackContents_inr, update_stackContents_inl,
    update_input, List.append_nil] at hf hnf
  obtain ⟨nw, hnw, hw⟩ := Program.eval_transfer
    (src := savedWitness) (dst := witness) (by decide) false
    ((start.ctrl, f.phase), CertificateSearch.initial) none
    (stackContents [] f.secondRev [] [] fun _ => f.firstRev.reverse)
  simp only [stackContents_inl, update_stackContents_inl, List.append_nil] at hw hnw
  have heq : splitStore (PairDecoder.read []) none bits =
      (initial, update (fun _ => []) input bits) := by
    simp only [splitStore, PairDecoder.read_nil, initial]
    congr 1
    simpa only [update_input]
      using congrArg (fun S => update S input bits) (stackContents_empty (K := Unit))
  refine ⟨nw + nf + n, by omega, hsize, ?_⟩
  rw [← heq]
  exact .seq h (.seq hf hw)

private def acceptedPair (phase : Phase) (s : Control) : Bool :=
  decide (phase = .suffix) && accepted s

private def output (phase : Phase) (s : Control) : List Bool :=
  if acceptedPair phase s then [true] else []

private def writeOutput : Instruction :=
  .branch (fun s => acceptedPair s.1.1.2 s.1.1.1)
    (.push input (fun _ => true) (.load (fun _ => initial) .halt))
    (.load (fun _ => initial) .halt)

private def finish : VerifierProgram :=
  .seq (Program.clear digitsStack)
    (.seq (Program.clear witness) (.instruction writeOutput))

private theorem eval_finish (s : Scan) (phase : Phase) (z : CertificateSearch.Control)
    (w : List Bool) :
    ∃ n ≤ 3 * s.digits.length + 3 * w.length + 5,
      Program.Eval finish (store s phase z none [] w) n
        (initial, update (fun _ => []) input (output phase s.ctrl)) := by
  obtain ⟨nd, hnd, hd⟩ := Program.eval_clear digitsStack
    ((s.ctrl, phase), z) none (stackContents w [] [] s.digits fun _ => [])
  simp only [stackContents_inl, update_stackContents_inl] at hd hnd
  obtain ⟨nw, hnw, hw⟩ := Program.eval_clear witness
    ((s.ctrl, phase), z) none (stackContents w [] [] [] fun _ => [])
  simp only [stackContents_inl, update_stackContents_inl] at hw hnw
  have hresult : Program.Eval (.instruction writeOutput)
      ((((s.ctrl, phase), z), none), stackContents [] [] [] [] fun _ => []) 1
      (initial, update (fun _ => []) input (output phase s.ctrl)) := by
    apply Program.Eval.instruction_of_execute
    cases h : acceptedPair phase s.ctrl <;>
      simp only [writeOutput, stackContents_empty, Stmt.execute_def, stepAux, h,
        cond_eq_ite, Bool.false_eq_true, ↓reduceIte, output, update_eq_self]
  exact ⟨1 + nw + nd, by omega, .seq hd (.seq hw hresult)⟩

private theorem eval_verifier (bits : List Bool) :
    ∃ n ≤ (stepBound bits.length bits.length + 2) * bits.length + 12 * bits.length + 13,
      Program.Eval (.seq split (.seq evalFormula finish))
        (initial, update (fun _ => []) input bits) n
        (initial, update (fun _ => []) input (if checkPair bits then [true] else [])) := by
  obtain ⟨ns, hns, hfields, hs⟩ := eval_split bits
  let f := PairDecoder.read bits
  have hsize : f.firstRev.length + f.secondRev.length ≤ bits.length := hfields
  let x := f.firstRev.reverse
  let w := f.secondRev.reverse
  obtain ⟨nv, hnv, z, hdigits, hv⟩ := eval_formula x w f.phase CertificateSearch.initial
  let s := x.foldl (advance w) start
  obtain ⟨ne, hne, he⟩ := eval_finish s f.phase z w
  have hx : x.length ≤ bits.length := by
    have : f.firstRev.length ≤ bits.length := by omega
    simpa only [x, List.length_reverse] using this
  have hw : w.length ≤ bits.length := by
    have : f.secondRev.length ≤ bits.length := by omega
    simpa only [w, List.length_reverse] using this
  have hvle : nv ≤ (stepBound bits.length bits.length + 2) * bits.length + 2 := by
    apply hnv.trans
    gcongr
    exact stepBound_mono hx hw
  have hfbound : s.digits.length ≤ bits.length := hdigits.trans hx
  have hcheck : checkPair bits = acceptedPair f.phase s.ctrl := by
    by_cases h : f.phase = .suffix
    · simp [checkPair, BitString.unpair_of_phase_eq_suffix h, acceptedPair, f, h, x, w, s, check]
    · simp [checkPair, BitString.unpair_of_phase_ne_suffix h, acceptedPair, h]
  exact ⟨ne + nv + ns, by omega, .seq hs (.seq hv (by simpa only [output, hcheck] using he))⟩

/-- The paired SAT certificate verifier is computed by a TM2 machine in polynomial time. -/
theorem isPolyTime_checkPair :
    Computability.IsPolyTime (fun bits => if checkPair bits then [true] else []) := by
  let X : Polynomial ℕ := Polynomial.X
  let q := ((3 * X + 7) * X + 3 * X + 9 * X + 13 + 2) * X + 12 * X + 13
  refine Computability.isPolyTime_iff.mpr ?_
  apply Exists.nonempty
  apply Program.exists_tm2ComputableInPolyTime (.seq split (.seq evalFormula finish))
    input input initial id id _ q
  intro bits
  simpa only [q, X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat, id_eq, stepBound] using eval_verifier bits

end TauCeti.Propositional.CNFCertificateVerifier
