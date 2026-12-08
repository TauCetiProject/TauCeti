/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.Language
public import TauCeti.Computability.BinaryNumeral
public import TauCeti.Computability.BitString.Pairing
public import TauCeti.Computability.BitString.ListEncoding
public import TauCeti.Logic.Propositional.Clause
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Binary encodings of conjunctive normal forms

The input to SAT is a binary code for a list of lists of literals. A literal is encoded by its sign
and the delimited binary numeral of its variable. The same list delimiters mark the boundaries of
literals and clauses, so both empty formulas and empty clauses have unambiguous encodings.
-/

public section

namespace TauCeti.Propositional

open Std.Sat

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

/-- The codes of satisfiable CNF formulas. -/
def satLang : Language Bool :=
  {bits | ∃ F, encodeCNF F = bits ∧ Satisfiable (cnfOfLists F : Set (Clause ℕ))}

/-- A string belongs to SAT exactly when it is the code of a satisfiable CNF. -/
theorem mem_satLang_iff {bits : List Bool} :
    bits ∈ satLang ↔ ∃ F, encodeCNF F = bits ∧ Satisfiable (cnfOfLists F : Set (Clause ℕ)) := by
  rfl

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
theorem length_encodeClause_flatten (F : List (List (Literal ℕ))) :
    (encodeClause F.flatten).length ≤ (encodeCNF F).length := by
  simp only [length_encodeCNF, length_encodeClause]
  induction F with
  | nil => simp
  | cons C F ih =>
    simp only [List.flatten_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    omega

end TauCeti.Propositional
