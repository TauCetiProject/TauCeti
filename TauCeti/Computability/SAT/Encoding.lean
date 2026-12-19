/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.BinaryNumeral
public import TauCeti.Computability.BitString.Pairing
public import TauCeti.Computability.BitString.ListEncoding
public import TauCeti.Logic.Propositional.Clause
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.DeriveFintype

/-!
# Binary encodings of conjunctive normal forms

The input to SAT is a binary code for a list of lists of literals. A literal is encoded by its sign
and the delimited binary numeral of its variable. The same list delimiters mark the boundaries of
literals and clauses, so both empty formulas and empty clauses have unambiguous encodings.
A scan following the canonical CNF transitions from `clause` reaches `done` exactly on the words
`encodeCNF F` for clause presentations `F`.
-/

public section

namespace TauCeti.Propositional

open Std.Internal.Sat

/-- The literal's sign, followed by the delimited binary numeral of its variable. -/
def encodeLit (l : Literal ℕ) : List Bool := l.2 :: BitString.delim (Computability.encodeNat l.1)

/-- The first bit records the sign and the remaining bits delimit the variable numeral. -/
theorem encodeLit_def (l : Literal ℕ) :
    encodeLit l = l.2 :: BitString.delim (Computability.encodeNat l.1) := (rfl)

/-- Encode the entries of a list of literals, including a tag before each entry. -/
def encodeClause (C : List (Literal ℕ)) : List Bool := BitString.encodeList encodeLit C

/-- Encode the list of clauses in a CNF presentation. -/
def encodeCNF (F : List (List (Literal ℕ))) : List Bool := BitString.encodeList encodeClause F

@[simp]
theorem encodeClause_nil : encodeClause [] = [false] := by
  simp [encodeClause]

@[simp]
theorem encodeClause_cons (l : Literal ℕ) (C : List (Literal ℕ)) :
    encodeClause (l :: C) = true :: (encodeLit l ++ encodeClause C) := by
  simp [encodeClause]

@[simp]
theorem encodeCNF_nil : encodeCNF [] = [false] := by
  simp [encodeCNF]

@[simp]
theorem encodeCNF_cons (C : List (Literal ℕ)) (F : List (List (Literal ℕ))) :
    encodeCNF (C :: F) = true :: (encodeClause C ++ encodeCNF F) := by
  simp [encodeCNF]

/-- The literal codes with their entry tags, followed by the clause's closing tag. -/
theorem encodeClause_eq_flatMap (C : List (Literal ℕ)) :
    encodeClause C = (C.flatMap fun l => true :: encodeLit l) ++ [false] := by
  rw [encodeClause, BitString.encodeList_eq_flatMap]

/-- The clause codes with their entry tags, followed by the formula's closing tag. -/
theorem encodeCNF_eq_flatMap (F : List (List (Literal ℕ))) :
    encodeCNF F = (F.flatMap fun C => true :: encodeClause C) ++ [false] := by
  rw [encodeCNF, BitString.encodeList_eq_flatMap]

private def decodeLit : List Bool → Option (Literal ℕ × List Bool)
  | [] => none
  | b :: bits => (BitString.unpair bits).map fun (digits, tail) =>
    ((Computability.decodeNat digits, b), tail)

private theorem decodeLit_encodeLit_append (l : Literal ℕ) (tail : List Bool) :
    decodeLit (encodeLit l ++ tail) = some (l, tail) := by
  rcases l with ⟨v, b⟩
  have h := BitString.unpair_pair (Computability.encodeNat v) tail
  rw [BitString.pair_def] at h
  simp [encodeLit, decodeLit, h]

private def decodeClause (bits : List Bool) : Option (List (Literal ℕ) × List Bool) :=
  BitString.decodeList decodeLit bits

private theorem decodeClause_encodeClause_append (C : List (Literal ℕ)) (tail : List Bool) :
    decodeClause (encodeClause C ++ tail) = some (C, tail) :=
  BitString.decodeList_encodeList_append decodeLit_encodeLit_append C tail

/-- Distinct presentations have distinct CNF codes. -/
theorem encodeCNF_injective : Function.Injective encodeCNF := by
  have h (F : List (List (Literal ℕ))) :
      BitString.decodeList decodeClause (encodeCNF F) = some (F, []) := by
    simpa [encodeCNF] using
      BitString.decodeList_encodeList_append decodeClause_encodeClause_append F []
  intro F G he
  simpa only [h, Option.some.injEq, Prod.mk.injEq, and_true] using
    congrArg (BitString.decodeList decodeClause) he

/-- A clause has a closing tag and three bits of overhead per encoded literal. -/
theorem length_encodeClause (C : List (Literal ℕ)) :
    (encodeClause C).length =
      1 + (C.map fun l => 3 + 2 * l.1.size).sum := by
  have h (l : Literal ℕ) : 1 + (encodeLit l).length =
      3 + 2 * l.1.size := by
    simp only [encodeLit, List.length_cons, BitString.length_delim, Computability.length_encodeNat]
    omega
  simp only [encodeClause, BitString.length_encodeList, h]

/-- Keeping a sublist of the literals can only shorten the clause code. -/
theorem length_encodeClause_le_of_sublist {C D : List (Literal ℕ)} (h : C.Sublist D) :
    (encodeClause C).length ≤ (encodeClause D).length := by
  rw [length_encodeClause, length_encodeClause]
  exact Nat.add_le_add_left ((h.map _).sum_le_sum (fun _ _ => Nat.zero_le _)) _

/-- Encoding a CNF costs one final bit, two bits per clause and three bits plus twice the
variable's bit size per literal. -/
theorem length_encodeCNF (F : List (List (Literal ℕ))) :
    (encodeCNF F).length =
      1 + (F.map fun C => 2 + (C.map fun l => 3 + 2 * l.1.size).sum).sum := by
  simp only [encodeCNF, BitString.length_encodeList, length_encodeClause, ← Nat.add_assoc]

/-- Combining all clauses into one removes their individual delimiters. -/
theorem length_encodeClause_flatten_le (F : List (List (Literal ℕ))) :
    (encodeClause F.flatten).length ≤ (encodeCNF F).length := by
  simp only [length_encodeCNF, length_encodeClause]
  induction F with
  | nil => simp
  | cons C F ih =>
    simp only [List.flatten_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    omega

/-! ## A finite-state recognizer for canonical encodings

A variable numeral is canonical when it is empty or its most significant bit is one.
The recognizer tracks the previous digit and permits both the verifier and the clause splitter
to attach their own finite control data to each input step.
-/

/-- Position of a left-to-right scan of a CNF code. -/
inductive CNFParseState where
  /-- Expect the tag for another clause or the end of the formula. -/
  | clause
  /-- Expect the tag for another literal or the end of the current clause. -/
  | literal
  /-- Expect the polarity bit of a literal. -/
  | sign
  /-- Expect a numeral tag. The flag is true if the digits are empty or the last digit was one. -/
  | numeral (canonical : Bool)
  /-- Expect the next binary digit after a numeral continuation tag. -/
  | digit
  /-- The formula has ended; only an empty suffix is valid. -/
  | done
  /-- A malformed prefix has been read; no suffix can complete the code. -/
  | invalid
  deriving DecidableEq, Fintype

namespace CNFParseState

/-- Consume one bit of the formula. -/
def next : CNFParseState → Bool → CNFParseState
  | .clause, b => if b then .literal else .done
  | .literal, b => if b then .sign else .clause
  | .sign, _ => .numeral true
  | .numeral c, b => if b then .digit else if c then .literal else .invalid
  | .digit, b => .numeral b
  | .done, _ | .invalid, _ => .invalid

@[simp]
theorem next_clause (b : Bool) :
    next .clause b = (if b then .literal else .done) := (rfl)

@[simp]
theorem next_literal (b : Bool) :
    next .literal b = (if b then .sign else .clause) := (rfl)

@[simp] theorem next_sign (b : Bool) : next .sign b = .numeral true := (rfl)

@[simp]
theorem next_numeral (canonical b : Bool) :
    next (.numeral canonical) b =
      (if b then .digit else if canonical then .literal else .invalid) :=
  (rfl)

@[simp] theorem next_digit (b : Bool) : next .digit b = .numeral b := (rfl)

@[simp] theorem next_done (b : Bool) : next .done b = .invalid := (rfl)

@[simp] theorem next_invalid (b : Bool) : next .invalid b = .invalid := (rfl)

/-- Advance the common syntax state and update the caller's payload on the same input bit. -/
def withPayload {α : Type*} (update : CNFParseState → α → Bool → α)
    (s : CNFParseState × α) (b : Bool) : CNFParseState × α :=
  (s.1.next b, update s.1 s.2 b)

@[simp]
theorem withPayload_apply {α : Type*} (update : CNFParseState → α → Bool → α)
    (s : CNFParseState × α) (b : Bool) :
    withPayload update s b = (s.1.next b, update s.1 s.2 b) := (rfl)

/-- The possible input suffixes from a position in a successful parse. -/
private def Suffix : CNFParseState → List Bool → Prop
  | .clause, xs => ∃ F, xs = encodeCNF F
  | .literal, xs => ∃ C F, xs = encodeClause C ++ encodeCNF F
  | .sign, xs => ∃ l C F, xs = encodeLit l ++ (encodeClause C ++ encodeCNF F)
  | .numeral c, xs => ∃ ds C F, ds.getLast?.getD c = true ∧
      xs = BitString.delim ds ++ (encodeClause C ++ encodeCNF F)
  | .digit, xs => ∃ b ds C F, ds.getLast?.getD b = true ∧
      xs = b :: (BitString.delim ds ++ (encodeClause C ++ encodeCNF F))
  | .done, xs => xs = []
  | .invalid, _ => False

/-- A legal continuation after a transition is a legal continuation of the original prefix. -/
private theorem suffix_cons (p : CNFParseState) (b : Bool) (xs : List Bool)
    (h : (p.next b).Suffix xs) : p.Suffix (b :: xs) := by
  cases p with
  | clause =>
    cases b
    · obtain rfl : xs = [] := h
      exact ⟨[], by simp⟩
    · obtain ⟨C, F, rfl⟩ := h
      exact ⟨C :: F, by simp⟩
  | literal =>
    cases b
    · obtain ⟨F, rfl⟩ := h
      exact ⟨[], F, by simp⟩
    · obtain ⟨l, C, F, rfl⟩ := h
      exact ⟨l :: C, F, by simp [List.append_assoc]⟩
  | sign =>
    obtain ⟨ds, C, F, hc, rfl⟩ := h
    have hr : ds ∈ Set.range Computability.encodeNat := by
      apply Computability.mem_range_encodeNat_iff.mpr
      cases ds with
      | nil => exact Or.inl rfl
      | cons a ds => exact Or.inr (by simpa [List.getLast?_cons] using hc)
    obtain ⟨v, rfl⟩ := hr
    exact ⟨(v, b), C, F, by simp [encodeLit_def]⟩
  | numeral c =>
    cases b
    · cases c
      · exact False.elim h
      · obtain ⟨C, F, rfl⟩ := h
        exact ⟨[], C, F, rfl, by simp⟩
    · obtain ⟨d, ds, C, F, hc, rfl⟩ := h
      refine ⟨d :: ds, C, F, ?_, by simp⟩
      cases ds <;> simpa [List.getLast?_cons] using hc
  | digit =>
    obtain ⟨ds, C, F, hc, rfl⟩ := h
    exact ⟨b, ds, C, F, hc, rfl⟩
  | done | invalid => exact False.elim h

private theorem suffix_of_foldl_eq_done (xs : List Bool) (p : CNFParseState)
    (h : xs.foldl next p = .done) : p.Suffix xs := by
  induction xs generalizing p with
  | nil =>
    rw [List.foldl_nil] at h
    exact h ▸ rfl
  | cons b xs ih => exact suffix_cons p b xs (ih (p.next b) h)

private theorem foldl_delim (ds : List Bool) (c : Bool) (h : ds.getLast?.getD c = true) :
    (BitString.delim ds).foldl next (.numeral c) = .literal := by
  induction ds generalizing c with
  | nil =>
    have hc : c = true := h
    simp [hc]
  | cons b ds ih =>
    simp only [BitString.delim_cons, List.foldl_cons, next_numeral, ite_true, next_digit]
    apply ih
    cases ds <;> simpa [List.getLast?_cons] using h

private theorem foldl_encodeClause (C : List (Std.Internal.Sat.Literal ℕ)) :
    (encodeClause C).foldl next .literal = .clause := by
  induction C with
  | nil => simp
  | cons l C ih =>
    simp only [encodeClause_cons, List.foldl_cons, next_literal, ite_true,
      List.foldl_append, encodeLit_def, next_sign]
    rw [foldl_delim _ _ (Computability.getD_getLast?_encodeNat _), ih]

/-- Scanning the canonical code of a formula consumes the whole formula. -/
@[simp]
theorem foldl_encodeCNF (F : List (List (Std.Internal.Sat.Literal ℕ))) :
    (encodeCNF F).foldl next .clause = .done := by
  induction F with
  | nil => simp
  | cons C F ih => simp [List.foldl_append, foldl_encodeClause, ih]

/-- A scanner whose state projects to the CNF transitions finishes in `done` precisely on
canonical formula codes. -/
theorem phase_foldl_eq_done_iff {α : Type*} (phase : α → CNFParseState)
    (step : α → Bool → α) (advance : ∀ s b, phase (step s b) = (phase s).next b)
    (s : α) (hs : phase s = .clause) (bits : List Bool) :
    phase (bits.foldl step s) = .done ↔ bits ∈ Set.range encodeCNF := by
  rw [← List.foldl_hom phase (fun q b => (advance q b).symm), hs]
  constructor
  · intro h
    obtain ⟨F, hF⟩ := suffix_of_foldl_eq_done bits .clause h
    exact ⟨F, hF.symm⟩
  · rintro ⟨F, rfl⟩
    exact foldl_encodeCNF F

end CNFParseState
end TauCeti.Propositional
