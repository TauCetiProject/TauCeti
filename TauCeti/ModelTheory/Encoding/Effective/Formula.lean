/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.RE
public import Mathlib.ModelTheory.Encoding
public import TauCeti.ModelTheory.Encoding.Effective.Basic
public import TauCeti.ModelTheory.Encoding.Effective.Term
import Mathlib.Data.Set.List
import TauCeti.Computability.Partrec.List
import TauCeti.Computability.RE
import TauCeti.Logic.Equiv.List

/-!
# Effective syntax, validity, and decoding of first-order formulas

Building on `TauCeti.ModelTheory.Encoding.Effective.Basic` (which develops
`FirstOrder.Language.BoundedFormula.boundedCode`, defines `FirstOrder.Language.boundedDecode`,
the primitive recursive constructors and shallow destructors `mkEq`, `mkRel`, `tag`, `args`, and
proves correctness of `mkBot`, `mkImp`, `mkAll`, with `FirstOrder.Language.FormulaAlphabet`,
`boundedCode`, `mkBot`, `mkImp`, and `mkAll` defined in
`TauCeti.ModelTheory.Encoding.BoundedFormula`) and `TauCeti.TermCode`
(from `TauCeti.ModelTheory.Encoding.Effective.Term`), when the function and relation symbols carry
`Primcodable` structures whose arity maps `Sigma.fst` are computable, this file constructs the
computable Polish suffix parser and the remaining operations on formula codes
(`TauCeti.BoundedFormulaCode`): destructors `left` and `right`, the exact validity test `isValid`,
and the computability of the exact decoder on codes. The constructors and destructors (`mkBot`,
`mkEq`, `mkRel`, `mkImp`, `mkAll`, `tag`, `left`, `right`, `args`) are summarized in
`FirstOrder.Language.computable_boundedCode`. Computability of formula validity and exact decoding
are given separately by `TauCeti.BoundedFormulaCode.computable_isValid`,
`TauCeti.BoundedFormulaCode.computablePred_exists_boundedCode_uncurry`,
`TauCeti.BoundedFormulaCode.computablePred_exists_boundedCode`,
`TauCeti.BoundedFormulaCode.computable_map_boundedCode_boundedDecode_uncurry`, and
`TauCeti.BoundedFormulaCode.computable_map_boundedCode_boundedDecode`.

## References

The underlying list encoding of bounded formulas is that of `Mathlib.ModelTheory.Encoding`
(Aaron Anderson).
-/

public section

universe u v w

open Encodable Denumerable

/-! ### Effective syntax, validity, and decoding of bounded formulas -/

namespace TauCeti.BoundedFormulaCode

open FirstOrder Language BoundedFormula

section Definitions

/-- Step of the suffix DP parser for an equality atom starting at `x`. -/
private def parseEqualStep (x : ℕ) (rest : List ℕ)
    (acc : List (Option (List (ℕ × List ℕ)))) : Option (List (ℕ × List ℕ)) :=
  match rest, acc[1]? with
  | y :: _, some (some st) =>
    if y % 2 = 0 ∧ (x / 2).unpair.1 = (y / 2).unpair.1 then
      some (((x / 2).unpair.1, [x, y]) :: st)
    else none
  | _, _ => none

/-- Step of the suffix DP parser for a number tag (`0` = `imp`, `1` = `all`, `n + 2` = `falsum`). -/
private def parseNumStep (x : ℕ)
    (acc : List (Option (List (ℕ × List ℕ)))) : Option (List (ℕ × List ℕ)) :=
  match x / 4, acc.head?.getD none with
  | 0, some ((n₁, l₁) :: (n₂, l₂) :: st) =>
    if n₁ = n₂ then some ((n₁, x :: (l₁ ++ l₂)) :: st) else none
  | 1, some ((n, l) :: st) =>
    if 0 < n then some ((n - 1, x :: l) :: st) else none
  | j + 2, some st => some ((j, [x]) :: st)
  | _, _ => none

/-- Boolean guard checking the bound-variable tag and argument slots of a relation atom. -/
private def parseRelCond (ar y : ℕ) (tail : List ℕ) : Bool :=
  (y % 4 == 3) && decide (ar ≤ tail.length) &&
    (tail.take ar).all fun z => decide (z % 2 = 0 ∧ (z / 2).unpair.1 = y / 4)

/-- Pure arity-indexed helper for `parseRelStep`, keeping `L.Relations` out of `Primrec`
combinators. -/
private def parseRelArity (x : ℕ) (rest : List ℕ)
    (acc : List (Option (List (ℕ × List ℕ)))) (arOpt : Option ℕ) : Option (List (ℕ × List ℕ)) :=
  match arOpt, rest with
  | some ar, y :: tail =>
    if parseRelCond ar y tail then
      match acc[1 + ar]? with
      | some (some st) => some ((y / 4, x :: y :: tail.take ar) :: st)
      | _ => none
    else none
  | _, _ => none

variable (L : Language.{u, v}) [Encodable (Σ l, L.Relations l)]

/-- Step of the suffix DP parser for a relation atom starting at `x`. -/
private def parseRelStep (x : ℕ) (rest : List ℕ)
    (acc : List (Option (List (ℕ × List ℕ)))) : Option (List (ℕ × List ℕ)) :=
  parseRelArity x rest acc ((decode (α := Σ l, L.Relations l) (x / 4)).map Sigma.fst)

/-- One step of the suffix DP parser on coded formula letters. -/
private def parseStep (x : ℕ) (rest : List ℕ)
    (acc : List (Option (List (ℕ × List ℕ)))) : Option (List (ℕ × List ℕ)) :=
  if x % 2 = 0 then parseEqualStep x rest acc
  else if x % 4 = 1 then parseRelStep L x rest acc
  else parseNumStep x acc

/-- Suffix DP table: entry `k` holds `parseList L (ls.drop k)` for all `k ≤ ls.length`. -/
private def parseTable (ls : List ℕ) : List (Option (List (ℕ × List ℕ))) :=
  (ls.reverse.foldl (fun p x => (x :: p.1, parseStep L x p.1 p.2 :: p.2))
    ([], [some (List.nil : List (ℕ × List ℕ))])).2

/-- Parses a list of coded formula letters into pairs `(n, coded spelling)`. -/
private def parseList (ls : List ℕ) : Option (List (ℕ × List ℕ)) :=
  (parseTable L ls).head?.getD none

/-- Selects the `i`-th parsed subformula code from `ls.tail`, or `0` if parsing fails or fewer
than `i + 1` subformulas are present. -/
private def parseSubformula (i : ℕ) (ls : List ℕ) : ℕ :=
  encode (((parseList L ls.tail).getD []).getD i (0, [])).2

/-- The left payload of a coded formula: relation-symbol code for relation atoms, antecedent code
for implications, body code for universal quantifications, and `0` otherwise (in particular on `⊥`
and equalities). -/
protected def left (c : ℕ) : ℕ :=
  let ls := ofNat (List ℕ) c
  let h := ls.head?.getD 0
  if h % 4 = 1 then h / 4
  else if h = 3 then parseSubformula L 0 ls
  else if h = 7 then encode ls.tail
  else 0

/-- The right payload of a coded formula: the consequent code for implications, and `0` otherwise
(in particular on `⊥`, equalities, relation atoms, and universal quantifications). -/
protected def right (c : ℕ) : ℕ :=
  let ls := ofNat (List ℕ) c
  if ls.head?.getD 0 = 3 then parseSubformula L 1 ls
  else 0

variable [Encodable (Σ l, L.Functions l)]

/-- Tests whether `x` is the canonical code of a letter in `L.FormulaAlphabet (Fin m)`. -/
private def isValidLetter (m x : ℕ) : Bool :=
  if x % 2 = 0 then
    TermCode.isValid L m (x / 2).unpair.1 (x / 2).unpair.2
  else if x % 4 = 1 then
    (decode₂ (Σ l, L.Relations l) (x / 4)).isSome
  else true

/-- Tests whether `c` is `boundedCode φ` for some `φ : L.BoundedFormula (Fin m) n`. -/
protected def isValid (m n c : ℕ) : Bool :=
  let ls := ofNat (List ℕ) c
  ls.all (isValidLetter L m) && decide (parseList L ls = some [(n, ls)])

end Definitions

section Correctness

variable {L : Language.{u, v}} [Encodable (Σ l, L.Relations l)]

private theorem fst_foldl_parseStep (ls : List ℕ) :
    (ls.reverse.foldl (fun p x => (x :: p.1, parseStep L x p.1 p.2 :: p.2))
      ([], [some (List.nil : List (ℕ × List ℕ))])).1 = ls := by
  rw [← List.foldl_hom Prod.fst (g₂ := fun xs x => x :: xs) fun _ _ => rfl,
    List.foldl_flip_cons_eq_append', List.reverse_reverse, List.append_nil]

private theorem parseTable_nil :
    parseTable L [] = [some (List.nil : List (ℕ × List ℕ))] := (rfl)

private theorem parseTable_cons (x : ℕ) (ls : List ℕ) :
    parseTable L (x :: ls) = parseStep L x ls (parseTable L ls) :: parseTable L ls := by
  simp only [parseTable, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [fst_foldl_parseStep]

private theorem parseTable_head?_getD (ls : List ℕ) :
    (parseTable L ls).head?.getD none = parseList L ls := (rfl)

private theorem parseList_cons (x : ℕ) (ls : List ℕ) :
    parseList L (x :: ls) = parseStep L x ls (parseTable L ls) := by
  simp [parseList, parseTable_cons]

private theorem parseStep_encode_inl {α : Type*} [Encodable α]
    [Encodable (Σ l, L.Functions l)] {n : ℕ} (t : L.Term (α ⊕ Fin n)) (rest : List ℕ)
    (acc : List (Option (List (ℕ × List ℕ)))) :
    parseStep L (encode (Sum.inl ⟨n, t⟩ : L.FormulaAlphabet α)) rest acc =
      parseEqualStep (encode (Sum.inl ⟨n, t⟩ : L.FormulaAlphabet α)) rest acc := by
  rw [parseStep, ite_eq_left (by rw [FormulaCode.encode_inl_letter]; omega)]

private theorem parseStep_encode_inr_inl {α : Type*} [Encodable α]
    [Encodable (Σ l, L.Functions l)] (R : Σ l, L.Relations l) (rest : List ℕ)
    (acc : List (Option (List (ℕ × List ℕ)))) :
    parseStep L (encode (Sum.inr (Sum.inl R) : L.FormulaAlphabet α)) rest acc =
      parseRelStep L (encode (Sum.inr (Sum.inl R) : L.FormulaAlphabet α)) rest acc := by
  rw [parseStep,
    ite_eq_right (by rw [FormulaCode.encode_inr_inl_letter]; omega),
    ite_eq_left (by rw [FormulaCode.encode_inr_inl_letter]; omega)]

private theorem parseStep_encode_inr_inr {α : Type*} [Encodable α]
    [Encodable (Σ l, L.Functions l)] (j : ℕ) (rest : List ℕ)
    (acc : List (Option (List (ℕ × List ℕ)))) :
    parseStep L (encode (Sum.inr (Sum.inr j) : L.FormulaAlphabet α)) rest acc =
      parseNumStep (encode (Sum.inr (Sum.inr j) : L.FormulaAlphabet α)) acc := by
  rw [parseStep,
    ite_eq_right (by rw [FormulaCode.encode_inr_inr_letter]; omega),
    ite_eq_right (by rw [FormulaCode.encode_inr_inr_letter]; omega)]

private theorem parseTable_getElem? (ls : List ℕ) {k : ℕ} (hk : k ≤ ls.length) :
    (parseTable L ls)[k]? = some (parseList L (ls.drop k)) := by
  induction ls generalizing k with
  | nil => cases hk; simp [parseTable_nil, parseList]
  | cons x ls ih =>
    cases k with
    | zero => simp [parseTable_cons, parseList]
    | succ k =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hk
      rw [parseTable_cons, List.getElem?_cons_succ, List.drop_succ_cons]
      exact ih hk

private theorem parseList_append_rel {α : Type*} [Encodable α]
    [Encodable (Σ l, L.Functions l)] {n l : ℕ}
    (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) (ls : List ℕ) :
    parseList L ((rel R ts).listEncode.map encode ++ ls) =
      (parseList L ls).map fun st => (n, (rel R ts).listEncode.map encode) :: st := by
  let tcodes : List ℕ := ((List.finRange l).map fun i =>
    (Sum.inl ⟨n, ts i⟩ : L.FormulaAlphabet α)).map encode
  have htc_len : tcodes.length = l := by simp [tcodes]
  have htc_all : tcodes.all (fun z => decide (z % 2 = 0 ∧ (z / 2).unpair.1 = n)) = true := by
    simp only [List.all_eq_true, decide_eq_true_eq, tcodes, List.map_map, List.mem_map,
      List.mem_finRange, true_and]
    rintro _ ⟨i, rfl⟩
    simp only [Function.comp_apply, FormulaCode.encode_inl_letter]
    exact ⟨by omega, by rw [Nat.mul_div_cancel_left _ (by omega), Nat.unpair_pair]⟩
  have hdrop : (tcodes ++ ls).drop l = ls := by rw [← htc_len, List.drop_left]
  have htake : (tcodes ++ ls).take l = tcodes := by rw [← htc_len, List.take_left]
  have hacc : (parseTable L ((4 * n + 3) :: (tcodes ++ ls)))[1 + l]? = some (parseList L ls) := by
    rw [parseTable_getElem? _ (by simp [htc_len]; omega), Nat.add_comm 1 l, List.drop_succ_cons,
      hdrop]
  have hcond : parseRelCond l (4 * n + 3) (tcodes ++ ls) = true := by
    rw [parseRelCond, show (4 * n + 3) / 4 = n by omega, show (4 * n + 3) % 4 = 3 by omega, htake,
      htc_all]
    simp [htc_len]
  have hrel_enc : (rel R ts).listEncode.map encode =
      encode (Sum.inr (Sum.inl ⟨l, R⟩) : L.FormulaAlphabet α) :: (4 * n + 3) :: tcodes := by
    simp only [BoundedFormula.listEncode, List.cons_append, List.nil_append, List.map_cons,
      FormulaCode.encode_inr_inr_letter, tcodes]
  have hdiv : encode (Sum.inr (Sum.inl ⟨l, R⟩) : L.FormulaAlphabet α) / 4 =
      encode (⟨l, R⟩ : Σ l, L.Relations l) ∧ (4 * n + 3) / 4 = n := by
    rw [FormulaCode.encode_inr_inl_letter]; omega
  rw [hrel_enc, List.cons_append, List.cons_append, parseList_cons, parseStep_encode_inr_inl]
  simp only [parseRelStep, parseRelArity, hdiv.1, encodek, Option.map_some, hcond, ↓reduceIte,
    hacc, htake, hdiv.2]
  cases parseList L ls <;> rfl

/-- On valid formula spellings followed by any suffix `ls`, `parseList` pushes
`(n, coded spelling)` onto the result of parsing `ls`. -/
private theorem parseList_append_boundedFormula {α : Type*} [Encodable α]
    [Encodable (Σ l, L.Functions l)] {n : ℕ}
    (φ : L.BoundedFormula α n) (ls : List ℕ) :
    parseList L (φ.listEncode.map encode ++ ls) =
      (parseList L ls).map fun st => (n, φ.listEncode.map encode) :: st := by
  induction φ generalizing ls with
  | @falsum n =>
    simp only [BoundedFormula.listEncode, List.map_cons, List.map_nil, List.singleton_append,
      parseList_cons]
    rw [parseStep_encode_inr_inr, parseNumStep, FormulaCode.encode_inr_inr_letter,
      parseTable_head?_getD, show (4 * (n + 2) + 3) / 4 = n + 2 by omega]
    cases parseList L ls <;> rfl
  | @equal n t₁ t₂ =>
    simp only [BoundedFormula.listEncode, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, parseList_cons]
    rw [parseStep_encode_inl]
    have hacc : (parseTable L (encode (Sum.inl ⟨n, t₂⟩ : L.FormulaAlphabet α) :: ls))[1]? =
        some (parseList L ls) :=
      parseTable_getElem? (L := L) _ (by simp)
    have hmod : ∀ a b, (2 * Nat.pair a b) % 2 = 0 ∧ (2 * Nat.pair a b) / 2 = Nat.pair a b :=
      fun _ _ => by omega
    simp only [parseEqualStep, hacc]
    cases parseList L ls with
    | none => rfl
    | some st =>
      simp only [FormulaCode.encode_inl_letter, (hmod _ _).1, (hmod _ _).2, Nat.unpair_pair,
        and_self, ↓reduceIte, Option.map_some]
  | rel R ts => exact parseList_append_rel R ts ls
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [BoundedFormula.listEncode, List.cons_append, List.append_assoc, List.map_cons,
      List.map_append, parseList_cons]
    rw [parseStep_encode_inr_inr, parseNumStep, FormulaCode.encode_inr_inr_letter,
      parseTable_head?_getD, show (4 * 0 + 3) / 4 = 0 by omega, ih₁, ih₂]
    cases parseList L ls <;> simp
  | all φ ih =>
    simp only [BoundedFormula.listEncode, List.cons_append, List.map_cons, parseList_cons]
    rw [parseStep_encode_inr_inr, parseNumStep, FormulaCode.encode_inr_inr_letter,
      parseTable_head?_getD, show (4 * 1 + 3) / 4 = 1 by omega, ih]
    cases parseList L ls <;> simp

private theorem exists_terms_of_take_all {α : Type*} [Encodable α]
    [Encodable (Σ l, L.Functions l)] {l k : ℕ} {tail : List (L.FormulaAlphabet α)}
    (hlen : l ≤ tail.length)
    (hall : ((tail.map encode).take l).all
      (fun z => decide (z % 2 = 0 ∧ (z / 2).unpair.1 = k)) = true) :
    ∃ ts : Fin l → L.Term (α ⊕ Fin k),
      ∀ i : Fin l, tail[i.val]'(i.isLt.trans_le hlen) = Sum.inl ⟨k, ts i⟩ := by
  have hall' : ∀ i : Fin l, ∃ t : L.Term (α ⊕ Fin k),
      tail[i.val]'(i.isLt.trans_le hlen) = Sum.inl ⟨k, t⟩ := by
    intro i
    have hi : encode (tail[i.val]'(i.isLt.trans_le hlen)) ∈ (tail.map encode).take l := by
      rw [← List.map_take]
      exact List.mem_map_of_mem (List.mem_iff_getElem.2 ⟨i.val, by simp [hlen], by simp⟩)
    have hprop := of_decide_eq_true (List.all_eq_true.1 hall _ hi)
    rcases hx : tail[i.val]'(i.isLt.trans_le hlen) with ⟨k', t⟩ | (R' | j)
    · rw [hx, FormulaCode.encode_inl_letter] at hprop
      have hk : k' = k := by
        simpa [Nat.mul_div_cancel_left _ (by omega : 0 < 2), Nat.unpair_pair] using hprop.2
      subst hk; exact ⟨t, rfl⟩
    · rw [hx, FormulaCode.encode_inr_inl_letter] at hprop; omega
    · rw [hx, FormulaCode.encode_inr_inr_letter] at hprop; omega
  choose ts hts using hall'
  exact ⟨ts, hts⟩

private theorem eq_map_listDecode_of_parseRelStep_eq_some {α : Type*} [Encodable α]
    [Encodable (Σ l, L.Functions l)] {l : ℕ}
    (R : L.Relations l) (k : ℕ) (tail : List (L.FormulaAlphabet α))
    {st : List (ℕ × List ℕ)}
    (ih : ∀ {st'}, parseList L ((tail.drop l).map encode) = some st' →
      st' = (BoundedFormula.listDecode (tail.drop l)).map fun φ =>
        (φ.1, φ.2.listEncode.map encode))
    (h : parseRelStep L (encode (Sum.inr (Sum.inl ⟨l, R⟩) : L.FormulaAlphabet α))
      (encode (Sum.inr (Sum.inr k) : L.FormulaAlphabet α) :: tail.map encode)
      (parseTable L (encode (Sum.inr (Sum.inr k) : L.FormulaAlphabet α) :: tail.map encode)) =
        some st) :
    st = (BoundedFormula.listDecode (Sum.inr (Sum.inl ⟨l, R⟩) ::
      Sum.inr (Sum.inr k) :: tail)).map fun φ => (φ.1, φ.2.listEncode.map encode) := by
  have hrel : (4 * encode (⟨l, R⟩ : Σ l, L.Relations l) + 1) / 4 =
      encode (⟨l, R⟩ : Σ l, L.Relations l) ∧ (4 * k + 3) % 4 = 3 ∧ (4 * k + 3) / 4 = k := by omega
  simp only [parseRelStep, parseRelArity, FormulaCode.encode_inr_inl_letter,
    FormulaCode.encode_inr_inr_letter, hrel.1, encodek, Option.map_some, parseRelCond, hrel.2.1,
    hrel.2.2, beq_self_eq_true, Bool.true_and, List.length_map] at h
  split_ifs at h with hcond
  have hcond' : (l ≤ tail.length) ∧
      ((tail.map encode).take l).all
        (fun z => decide (z % 2 = 0 ∧ (z / 2).unpair.1 = k)) = true := by
    simpa [Bool.and_eq_true] using hcond
  rcases hcond' with ⟨hlen, hall⟩
  rw [parseTable_getElem? _ (by simp; omega), Nat.add_comm 1 l, List.drop_succ_cons,
    ← List.map_drop] at h
  cases hd : parseList L ((tail.drop l).map encode) with
  | none => rw [hd] at h; cases h
  | some st' =>
    rw [hd] at h; simp only [Option.some.injEq] at h; subst h
    obtain ⟨ts, hts⟩ := exists_terms_of_take_all hlen hall
    have htake_eq : (tail.map encode).take l =
        ((List.finRange l).map fun i =>
          (Sum.inl ⟨k, ts i⟩ : L.FormulaAlphabet α)).map encode := by
      rw [← List.map_take]; congr 1
      exact List.ext_getElem (by simp [hlen]) fun i hi _ => by
        simp [hts ⟨i, by simpa [hlen] using hi⟩]
    rw [BoundedFormula.listDecode_rel R ts hlen hts, List.map_cons, ← ih hd, htake_eq]
    simp only [BoundedFormula.listEncode, List.cons_append, List.nil_append, List.map_cons,
      FormulaCode.encode_inr_inl_letter, FormulaCode.encode_inr_inr_letter]

private theorem eq_map_listDecode_of_parseNumStep_eq_some {α : Type*} [Encodable α]
    [Encodable (Σ l, L.Functions l)] (j : ℕ) (l : List (L.FormulaAlphabet α))
    {st : List (ℕ × List ℕ)}
    (ih : ∀ {st'}, parseList L (l.map encode) = some st' →
      st' = (BoundedFormula.listDecode l).map fun φ => (φ.1, φ.2.listEncode.map encode))
    (h : parseNumStep (encode (Sum.inr (Sum.inr j) : L.FormulaAlphabet α))
      (parseTable L (l.map encode)) = some st) :
    st = (BoundedFormula.listDecode (Sum.inr (Sum.inr j) :: l)).map fun φ =>
      (φ.1, φ.2.listEncode.map encode) := by
  have hdiv : (4 * j + 3) / 4 = j := by omega
  rw [FormulaCode.encode_inr_inr_letter] at h
  simp only [parseNumStep, hdiv, parseTable_head?_getD] at h
  cases hd : parseList L (l.map encode) with
  | none => rw [hd] at h; rcases j with _ | _ | j <;> simp at h
  | some st' =>
    have hih := ih hd; rw [hd] at h
    rcases j with _ | _ | j
    · rcases hdec : BoundedFormula.listDecode l with _ | ⟨⟨n₁, φ₁⟩, _ | ⟨⟨n₂, φ₂⟩, rest⟩⟩
      · simp [hih, hdec] at h
      · simp [hih, hdec] at h
      · simp only [hih, hdec, List.map_cons] at h
        split_ifs at h with hEq; subst hEq
        simp only [Option.some.injEq] at h; subst h
        simp [BoundedFormula.listDecode, hdec, BoundedFormula.listEncode]
    · rcases hdec : BoundedFormula.listDecode l with _ | ⟨⟨k₁, φ₁⟩, rest⟩
      · simp [hih, hdec] at h
      · simp only [hih, hdec, List.map_cons] at h
        split_ifs at h with hpos
        simp only [Option.some.injEq] at h; subst h
        rcases k₁ with _ | k₁
        · exact absurd hpos (Nat.not_lt_zero 0)
        simp [BoundedFormula.listDecode, hdec, BoundedFormula.listEncode]
    · simp only [Option.some.injEq] at h; subst h
      simp [BoundedFormula.listDecode, hih, BoundedFormula.listEncode]; omega

private theorem eq_map_listDecode_of_parseEqualStep_eq_some {α : Type*} [Encodable α]
    [Encodable (Σ l, L.Functions l)] (n₁ : ℕ) (t₁ : L.Term (α ⊕ Fin n₁))
    (y : L.FormulaAlphabet α) (l : List (L.FormulaAlphabet α)) {st : List (ℕ × List ℕ)}
    (ih : ∀ {st'}, parseList L (l.map encode) = some st' →
      st' = (BoundedFormula.listDecode l).map fun φ => (φ.1, φ.2.listEncode.map encode))
    (h : parseEqualStep (encode (Sum.inl ⟨n₁, t₁⟩ : L.FormulaAlphabet α))
      (encode y :: l.map encode) (parseTable L (encode y :: l.map encode)) = some st) :
    st = (BoundedFormula.listDecode (Sum.inl ⟨n₁, t₁⟩ :: y :: l)).map fun φ =>
      (φ.1, φ.2.listEncode.map encode) := by
  have hacc : (parseTable L (encode y :: l.map encode))[1]? = some (parseList L (l.map encode)) :=
    parseTable_getElem? (L := L) (encode y :: l.map encode) (by simp)
  simp only [parseEqualStep, hacc] at h
  cases hd : parseList L (l.map encode) with
  | none => rw [hd] at h; cases h
  | some st' =>
    rw [hd] at h
    rcases y with ⟨n₂, t₂⟩ | (R' | j')
    · have hmod : ∀ a b, (2 * Nat.pair a b) % 2 = 0 ∧ (2 * Nat.pair a b) / 2 = Nat.pair a b :=
        fun _ _ => by omega
      simp only [FormulaCode.encode_inl_letter, (hmod _ _).1, (hmod _ _).2,
        Nat.unpair_pair, true_and] at h
      split_ifs at h with heq; subst heq
      simp only [Option.some.injEq] at h; subst h
      simp [BoundedFormula.listDecode, ih hd, BoundedFormula.listEncode]
    · simp only [FormulaCode.encode_inr_inl_letter] at h
      rw [ite_eq_right (by omega)] at h; cases h
    · simp only [FormulaCode.encode_inr_inr_letter] at h
      rw [ite_eq_right (by omega)] at h; cases h

/-- When `parseList` succeeds on a list of coded formula letters, its output agrees with
`BoundedFormula.listDecode`. -/
private theorem eq_map_listDecode_of_parseList_eq_some {α : Type*} [Encodable α]
    [Encodable (Σ l, L.Functions l)] (l : List (L.FormulaAlphabet α)) {st : List (ℕ × List ℕ)}
    (h : parseList L (l.map encode) = some st) :
    st = (BoundedFormula.listDecode l).map fun φ => (φ.1, φ.2.listEncode.map encode) := by
  induction hn : l.length using Nat.strong_induction_on generalizing l st with
  | _ len ih =>
    rcases l with _ | ⟨x, l⟩
    · simp only [List.map_nil, parseList, parseTable_nil, List.head?_cons, Option.getD_some,
        Option.some.injEq] at h
      simp [BoundedFormula.listDecode, h.symm]
    rcases x with ⟨n₁, t₁⟩ | (⟨ar, R⟩ | j)
    · rcases l with _ | ⟨y, l⟩
      · rw [List.map_cons, List.map_nil, parseList_cons, parseStep_encode_inl] at h
        simp [parseEqualStep] at h
      rw [List.map_cons, List.map_cons, parseList_cons, parseStep_encode_inl] at h
      exact eq_map_listDecode_of_parseEqualStep_eq_some n₁ t₁ y l
        (fun hd => ih l.length (by simp only [List.length_cons] at hn; omega) l hd rfl) h
    · rcases l with _ | ⟨y, l⟩
      · rw [List.map_cons, List.map_nil, parseList_cons, parseStep_encode_inr_inl] at h
        simp [parseRelStep, parseRelArity] at h
      have hdiv : (4 * encode (⟨ar, R⟩ : Σ l, L.Relations l) + 1) / 4 =
          encode (⟨ar, R⟩ : Σ l, L.Relations l) := by omega
      rcases y with t | (R' | k)
      · rw [List.map_cons, List.map_cons, parseList_cons, parseStep_encode_inr_inl] at h
        simp only [parseRelStep, parseRelArity, FormulaCode.encode_inr_inl_letter,
          hdiv, encodek, Option.map_some, parseRelCond] at h
        simp [show (2 * encode t) % 4 ≠ 3 by omega] at h
      · rw [List.map_cons, List.map_cons, parseList_cons, parseStep_encode_inr_inl] at h
        simp only [parseRelStep, parseRelArity, FormulaCode.encode_inr_inl_letter,
          hdiv, encodek, Option.map_some, parseRelCond] at h
        simp at h
      · rw [List.map_cons, List.map_cons, parseList_cons, parseStep_encode_inr_inl] at h
        exact eq_map_listDecode_of_parseRelStep_eq_some R k l
          (fun hd => ih (l.drop ar).length (by
            simp only [List.length_cons] at hn; simp; omega) (l.drop ar) hd rfl) h
    · rw [List.map_cons, parseList_cons, parseStep_encode_inr_inr] at h
      exact eq_map_listDecode_of_parseNumStep_eq_some j l
        (fun hd => ih l.length (by simp only [List.length_cons] at hn; omega) l hd rfl) h

/-- `left` returns `0` on `BoundedFormulaCode.mkBot n`. -/
@[simp]
theorem left_mkBot (n : ℕ) : BoundedFormulaCode.left L (BoundedFormulaCode.mkBot n) = 0 := by
  rw [BoundedFormulaCode.left, mkBot_def, ofNat_encode_list]
  simp only [List.map_cons, encode_nat, List.head?_cons, Option.getD_some]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- `right` returns `0` on `BoundedFormulaCode.mkBot n`. -/
@[simp]
theorem right_mkBot (n : ℕ) : BoundedFormulaCode.right L (BoundedFormulaCode.mkBot n) = 0 := by
  rw [BoundedFormulaCode.right, mkBot_def, ofNat_encode_list]
  simp only [List.map_cons, encode_nat, List.head?_cons, Option.getD_some]
  rw [ite_eq_right (by omega)]

/-- `left` returns `0` on `BoundedFormulaCode.mkEq p`. -/
@[simp]
theorem left_mkEq (p : ℕ × ℕ × ℕ) :
    BoundedFormulaCode.left L (BoundedFormulaCode.mkEq p) = 0 := by
  rw [BoundedFormulaCode.left, mkEq_def, ofNat_encode_list]
  simp only [List.map_cons, encode_nat, List.head?_cons, Option.getD_some]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- `right` returns `0` on `BoundedFormulaCode.mkEq p`. -/
@[simp]
theorem right_mkEq (p : ℕ × ℕ × ℕ) :
    BoundedFormulaCode.right L (BoundedFormulaCode.mkEq p) = 0 := by
  rw [BoundedFormulaCode.right, mkEq_def, ofNat_encode_list]
  simp only [List.map_cons, encode_nat, List.head?_cons, Option.getD_some]
  rw [ite_eq_right (by omega)]

/-- `left` recovers the relation-symbol code from `BoundedFormulaCode.mkRel p`. -/
@[simp]
theorem left_mkRel (p : ℕ × ℕ × List ℕ) :
    BoundedFormulaCode.left L (BoundedFormulaCode.mkRel p) = p.2.1 := by
  rw [BoundedFormulaCode.left, mkRel_def, ofNat_encode_list]
  simp only [List.map_cons, encode_nat, List.head?_cons, Option.getD_some]
  rw [ite_eq_left (by omega)]
  omega

/-- `right` returns `0` on `BoundedFormulaCode.mkRel p`. -/
@[simp]
theorem right_mkRel (p : ℕ × ℕ × List ℕ) :
    BoundedFormulaCode.right L (BoundedFormulaCode.mkRel p) = 0 := by
  rw [BoundedFormulaCode.right, mkRel_def, ofNat_encode_list]
  simp only [List.map_cons, encode_nat, List.head?_cons, Option.getD_some]
  rw [ite_eq_right (by omega)]

/-- `left` recovers the body code from `BoundedFormulaCode.mkAll c`. -/
@[simp]
theorem left_mkAll (c : ℕ) : BoundedFormulaCode.left L (BoundedFormulaCode.mkAll c) = c := by
  simp [BoundedFormulaCode.left, mkAll_def, encode_ofNat]

/-- `right` returns `0` on `BoundedFormulaCode.mkAll c`. -/
@[simp]
theorem right_mkAll (c : ℕ) : BoundedFormulaCode.right L (BoundedFormulaCode.mkAll c) = 0 := by
  rw [BoundedFormulaCode.right, mkAll_def, ofNat_encode_list]
  simp only [List.map_cons, encode_nat, List.head?_cons, Option.getD_some]
  rw [ite_eq_right (by omega)]

/-- `left` returns `0` on `⊥`. -/
@[simp]
theorem left_boundedCode_bot {α : Type*} [Encodable α] [Encodable (Σ l, L.Functions l)] (n : ℕ) :
    BoundedFormulaCode.left L (⊥ : L.BoundedFormula α n).boundedCode = 0 := by
  rw [← mkBot_eq_boundedCode, left_mkBot]

/-- `right` returns `0` on `⊥`. -/
@[simp]
theorem right_boundedCode_bot {α : Type*} [Encodable α] [Encodable (Σ l, L.Functions l)] (n : ℕ) :
    BoundedFormulaCode.right L (⊥ : L.BoundedFormula α n).boundedCode = 0 := by
  rw [← mkBot_eq_boundedCode, right_mkBot]

/-- `left` returns `0` on an equality atom. -/
@[simp]
theorem left_boundedCode_bdEqual {α : Type*} [Encodable α] [Encodable (Σ l, L.Functions l)]
    {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    BoundedFormulaCode.left L (t₁.bdEqual t₂).boundedCode = 0 := by
  rw [← mkEq_eq_boundedCode, left_mkEq]

/-- `right` returns `0` on an equality atom. -/
@[simp]
theorem right_boundedCode_bdEqual {α : Type*} [Encodable α] [Encodable (Σ l, L.Functions l)]
    {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    BoundedFormulaCode.right L (t₁.bdEqual t₂).boundedCode = 0 := by
  rw [← mkEq_eq_boundedCode, right_mkEq]

/-- `left` recovers the relation-symbol code of a relation atom. -/
@[simp]
theorem left_boundedCode_rel {α : Type*} [Encodable α] [Encodable (Σ l, L.Functions l)] {n l : ℕ}
    (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    BoundedFormulaCode.left L (rel R ts).boundedCode = encode (⟨l, R⟩ : Σ l, L.Relations l) := by
  rw [← mkRel_eq_boundedCode, left_mkRel]

/-- `right` returns `0` on a relation atom. -/
@[simp]
theorem right_boundedCode_rel {α : Type*} [Encodable α] [Encodable (Σ l, L.Functions l)] {n l : ℕ}
    (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    BoundedFormulaCode.right L (rel R ts).boundedCode = 0 := by
  rw [← mkRel_eq_boundedCode, right_mkRel]

private theorem parseList_append_two_boundedFormula {α : Type*} [Encodable α]
    [Encodable (Σ l, L.Functions l)] {n₁ n₂ : ℕ}
    (φ₁ : L.BoundedFormula α n₁) (φ₂ : L.BoundedFormula α n₂) :
    parseList L (φ₁.listEncode.map encode ++ φ₂.listEncode.map encode) =
      some [(n₁, φ₁.listEncode.map encode), (n₂, φ₂.listEncode.map encode)] := by
  have h2 : parseList L (φ₂.listEncode.map encode) = some [(n₂, φ₂.listEncode.map encode)] := by
    simpa [parseList, parseTable_nil] using parseList_append_boundedFormula φ₂ []
  rw [parseList_append_boundedFormula φ₁, h2, Option.map_some]

/-- `left` recovers the code of the antecedent of an implication. -/
@[simp]
theorem left_boundedCode_imp {α : Type*} [Encodable α] [Encodable (Σ l, L.Functions l)] {n : ℕ}
    (φ₁ φ₂ : L.BoundedFormula α n) :
    BoundedFormulaCode.left L (φ₁.imp φ₂).boundedCode = φ₁.boundedCode := by
  rw [BoundedFormulaCode.left, BoundedFormula.boundedCode_def, BoundedFormula.boundedCode_def,
    ofNat_encode_list]
  simp only [BoundedFormula.listEncode, List.cons_append, List.map_cons, List.map_append,
    List.head?_cons, Option.getD_some, List.tail_cons, FormulaCode.encode_inr_inr_letter,
    parseSubformula, parseList_append_two_boundedFormula φ₁ φ₂]
  simp [encode_list_map_encode]

/-- `right` recovers the code of the consequent of an implication. -/
@[simp]
theorem right_boundedCode_imp {α : Type*} [Encodable α] [Encodable (Σ l, L.Functions l)] {n : ℕ}
    (φ₁ φ₂ : L.BoundedFormula α n) :
    BoundedFormulaCode.right L (φ₁.imp φ₂).boundedCode = φ₂.boundedCode := by
  rw [BoundedFormulaCode.right, BoundedFormula.boundedCode_def, BoundedFormula.boundedCode_def,
    ofNat_encode_list]
  simp only [BoundedFormula.listEncode, List.cons_append, List.map_cons, List.map_append,
    List.head?_cons, Option.getD_some, List.tail_cons, FormulaCode.encode_inr_inr_letter,
    parseSubformula, parseList_append_two_boundedFormula φ₁ φ₂]
  simp [encode_list_map_encode]

/-- `left` recovers the code of the body of a universally quantified formula. -/
@[simp]
theorem left_boundedCode_all {α : Type*} [Encodable α] [Encodable (Σ l, L.Functions l)] {n : ℕ}
    (ψ : L.BoundedFormula α (n + 1)) :
    BoundedFormulaCode.left L ψ.all.boundedCode = ψ.boundedCode := by
  rw [← mkAll_eq_boundedCode, left_mkAll]

/-- `right` returns `0` on a universally quantified formula. -/
@[simp]
theorem right_boundedCode_all {α : Type*} [Encodable α] [Encodable (Σ l, L.Functions l)] {n : ℕ}
    (ψ : L.BoundedFormula α (n + 1)) :
    BoundedFormulaCode.right L ψ.all.boundedCode = 0 := by
  rw [← mkAll_eq_boundedCode, right_mkAll]

variable [Encodable (Σ l, L.Functions l)]

private theorem isValidLetter_eq_true_iff (m x : ℕ) :
    isValidLetter L m x = true ↔ x ∈ Set.range (encode : L.FormulaAlphabet (Fin m) → ℕ) := by
  unfold isValidLetter
  by_cases h2 : x % 2 = 0
  · rw [ite_eq_left h2, TermCode.isValid_eq_true_iff]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨Sum.inl ⟨(x / 2).unpair.1, t⟩, by
        rw [FormulaCode.encode_inl_letter, ht, Nat.pair_unpair]; omega⟩
    · rintro ⟨⟨k, t⟩ | (R | j), ha⟩
      · rw [FormulaCode.encode_inl_letter] at ha
        have hp : Nat.pair k (encode t) = x / 2 := by omega
        have hk : k = (x / 2).unpair.1 := by rw [← hp, Nat.unpair_pair]
        have ht : encode t = (x / 2).unpair.2 := by rw [← hp, Nat.unpair_pair]
        subst hk; exact ⟨t, ht⟩
      · rw [FormulaCode.encode_inr_inl_letter] at ha; omega
      · rw [FormulaCode.encode_inr_inr_letter] at ha; omega
  · by_cases h4 : x % 4 = 1
    · rw [ite_eq_right h2, ite_eq_left h4, Option.isSome_iff_exists]
      simp only [decode₂_eq_some, Set.mem_range]
      constructor
      · rintro ⟨R, hR⟩
        exact ⟨Sum.inr (Sum.inl R), by rw [FormulaCode.encode_inr_inl_letter, hR]; omega⟩
      · rintro ⟨⟨k, t⟩ | (R | j), ha⟩
        · rw [FormulaCode.encode_inl_letter] at ha; omega
        · rw [FormulaCode.encode_inr_inl_letter] at ha; exact ⟨R, by omega⟩
        · rw [FormulaCode.encode_inr_inr_letter] at ha; omega
    · rw [ite_eq_right h2, ite_eq_right h4]
      exact ⟨fun _ => ⟨Sum.inr (Sum.inr (x / 4)), by
        rw [FormulaCode.encode_inr_inr_letter]; omega⟩, fun _ => rfl⟩

/-- `BoundedFormulaCode.isValid L m n c` holds exactly when `c` is `boundedCode φ` for some
`φ : L.BoundedFormula (Fin m) n`. -/
theorem isValid_eq_true_iff (m n c : ℕ) :
    BoundedFormulaCode.isValid L m n c = true ↔
      ∃ φ : L.BoundedFormula (Fin m) n, φ.boundedCode = c := by
  simp only [BoundedFormulaCode.isValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    isValidLetter_eq_true_iff]
  constructor
  · rintro ⟨hlet, hparse⟩
    have hmem : ofNat (List ℕ) c ∈ Set.range (List.map (encode : L.FormulaAlphabet (Fin m) → ℕ)) :=
      (Set.ext_iff.1 (Set.range_list_map (encode : L.FormulaAlphabet (Fin m) → ℕ)) _).2 hlet
    obtain ⟨l, hl⟩ := hmem
    rw [← hl] at hparse
    have hdec := eq_map_listDecode_of_parseList_eq_some l hparse
    obtain ⟨⟨k, φ⟩, -, hφ⟩ := List.map_eq_singleton_iff.mp hdec.symm
    rcases Prod.mk.inj hφ with ⟨rfl, hlist⟩
    exact ⟨φ, by rw [BoundedFormula.boundedCode_def, ← encode_list_map_encode, hlist, hl,
      encode_ofNat]⟩
  · rintro ⟨φ, rfl⟩
    rw [BoundedFormula.boundedCode_def, ofNat_encode_list]
    have hmem : φ.listEncode.map encode ∈
        Set.range (List.map (encode : L.FormulaAlphabet (Fin m) → ℕ)) := ⟨φ.listEncode, rfl⟩
    rw [Set.range_list_map] at hmem
    refine ⟨hmem, ?_⟩
    simpa [parseList, parseTable_nil] using parseList_append_boundedFormula φ []

/-- `BoundedFormulaCode.isValid` accepts `φ.boundedCode` for every
`φ : L.BoundedFormula (Fin m) n`. -/
@[simp]
theorem isValid_boundedCode {m n : ℕ} (φ : L.BoundedFormula (Fin m) n) :
    BoundedFormulaCode.isValid L m n φ.boundedCode = true :=
  (isValid_eq_true_iff m n φ.boundedCode).2 ⟨φ, rfl⟩

/-- Applying `boundedCode` to `L.boundedDecode (Fin m) n c` returns `some c` exactly on valid
formula codes, and `none` otherwise. -/
theorem map_boundedCode_boundedDecode (m n c : ℕ) :
    (L.boundedDecode (Fin m) n c).map BoundedFormula.boundedCode =
      if BoundedFormulaCode.isValid L m n c then some c else none := by
  by_cases h : BoundedFormulaCode.isValid L m n c = true
  · obtain ⟨φ, hφ⟩ := (isValid_eq_true_iff m n c).1 h
    simp [h, boundedDecode_eq_some_iff.2 hφ, hφ]
  · have hnone : L.boundedDecode (Fin m) n c = none :=
      boundedDecode_eq_none_iff.2 fun φ hφ => h ((isValid_eq_true_iff m n c).2 ⟨φ, hφ⟩)
    simp [h, hnone]

end Correctness

section Computability

private theorem primrec_parseEqualStep :
    Primrec fun p : ℕ × List ℕ × List (Option (List (ℕ × List ℕ))) =>
      parseEqualStep p.1 p.2.1 p.2.2 := by
  let P := ℕ × List ℕ × List (Option (List (ℕ × List ℕ)))
  have hy : Primrec fun p : P => p.2.1.head?.getD 0 :=
    Primrec.option_getD.comp (Primrec.list_head?.comp (Primrec.fst.comp Primrec.snd)) (.const 0)
  have hx1 : Primrec fun p : P => (p.1 / 2).unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.nat_div.comp Primrec.fst (.const 2)))
  have hy1 : Primrec fun p : P => ((p.2.1.head?.getD 0) / 2).unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.nat_div.comp hy (.const 2)))
  have hbranch : Primrec fun q : P × List (ℕ × List ℕ) =>
      if (q.1.2.1.head?.getD 0) % 2 = 0 ∧
          (q.1.1 / 2).unpair.1 = ((q.1.2.1.head?.getD 0) / 2).unpair.1 then
        some (((q.1.1 / 2).unpair.1, [q.1.1, q.1.2.1.head?.getD 0]) :: q.2)
      else none :=
    Primrec.ite
      (PrimrecPred.and
        (Primrec.eq.comp (Primrec.nat_mod.comp (hy.comp Primrec.fst) (.const 2)) (.const 0))
        (Primrec.eq.comp (hx1.comp Primrec.fst) (hy1.comp Primrec.fst)))
      (Primrec.option_some.comp (Primrec.list_cons.comp
        (Primrec.pair (hx1.comp Primrec.fst)
          (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst)
            (Primrec.list_cons.comp (hy.comp Primrec.fst) (.const []))))
        Primrec.snd))
      (.const none)
  have hacc : Primrec fun p : P => (p.2.2[1]?).getD none :=
    Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.snd) (.const 1)) (.const none)
  exact (Primrec.list_casesOn (Primrec.fst.comp Primrec.snd) (.const none)
    (Primrec.option_casesOn (hacc.comp Primrec.fst) (.const none)
      (hbranch.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂).to₂).of_eq
    fun ⟨x, rest, acc⟩ => by
      cases rest with
      | nil => rfl
      | cons y tail =>
        cases h : acc[1]? with
        | none => simp [parseEqualStep, h]
        | some o =>
          cases o with
          | none => simp [parseEqualStep, h]
          | some st =>
            simp only [parseEqualStep, h, List.head?_cons, Option.getD_some]
            by_cases hc : y % 2 = 0 ∧ (x / 2).unpair.1 = (y / 2).unpair.1 <;> simp [hc]

private theorem primrec_parseNumImp :
    Primrec fun r : (ℕ × List (Option (List (ℕ × List ℕ)))) × List (ℕ × List ℕ) =>
      match r.2 with
      | (n₁, l₁) :: (n₂, l₂) :: st =>
        if n₁ = n₂ then some ((n₁, r.1.1 :: (l₁ ++ l₂)) :: st) else none
      | _ => none :=
  (Primrec.list_casesOn Primrec.snd (.const none)
    (Primrec.list_casesOn (Primrec.snd.comp Primrec.snd) (.const none)
      (Primrec.ite
        (Primrec.eq.comp
          (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.option_some.comp (Primrec.list_cons.comp
          (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
            (Primrec.list_cons.comp
              (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
              (Primrec.list_append.comp
                (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
                (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))))
          (Primrec.snd.comp Primrec.snd)))
        (.const none)).to₂).to₂).of_eq fun ⟨⟨_, _⟩, l⟩ => by
    rcases l with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩ <;> rfl

private theorem primrec_parseNumAll :
    Primrec fun r : (ℕ × List (Option (List (ℕ × List ℕ)))) × List (ℕ × List ℕ) =>
      match r.2 with
      | (n, l) :: st => if 0 < n then some ((n - 1, r.1.1 :: l) :: st) else none
      | _ => none :=
  (Primrec.list_casesOn Primrec.snd (.const none)
    (Primrec.ite (Primrec.nat_lt.comp (.const 0) (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.option_some.comp (Primrec.list_cons.comp
        (Primrec.pair
          (Primrec.nat_sub.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (.const 1))
          (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
        (Primrec.snd.comp Primrec.snd)))
      (.const none)).to₂).of_eq fun ⟨⟨_, _⟩, l⟩ => by
    rcases l with _ | ⟨⟨_, _⟩, _⟩ <;> rfl

private theorem primrec_parseNumStep :
    Primrec fun p : ℕ × List (Option (List (ℕ × List ℕ))) => parseNumStep p.1 p.2 := by
  let Q := ℕ × List (Option (List (ℕ × List ℕ)))
  let R := Q × List (ℕ × List ℕ)
  have hst0 : Primrec fun q : Q => q.2.head?.getD none :=
    Primrec.option_getD.comp (Primrec.list_head?.comp Primrec.snd) (.const none)
  have h2 : Primrec fun q : (R × ℕ) × ℕ => some ((q.2, [q.1.1.1.1]) :: q.1.1.2) :=
    Primrec.option_some.comp (Primrec.list_cons.comp
      (Primrec.pair Primrec.snd
        (Primrec.list_cons.comp
          (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) (.const [])))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  exact (Primrec.option_casesOn hst0 (.const none)
    (Primrec.nat_casesOn (Primrec.nat_div.comp (Primrec.fst.comp Primrec.fst) (.const 4))
      primrec_parseNumImp
      (Primrec.nat_casesOn Primrec.snd
        (primrec_parseNumAll.comp Primrec.fst) h2.to₂).to₂).to₂).of_eq
    fun ⟨x, acc⟩ => by
      cases h : acc.head?.getD none with
      | none => simp only [parseNumStep, h]; rcases x / 4 with _ | _ | _ <;> rfl
      | some st =>
        simp only [parseNumStep, h]
        rcases x / 4 with _ | _ | j
        · rcases st with _ | ⟨⟨n₁, l₁⟩, _ | ⟨⟨n₂, l₂⟩, st⟩⟩ <;> rfl
        · rcases st with _ | ⟨⟨n, l⟩, st⟩ <;> rfl
        · rfl

private theorem primrec_parseRelCond :
    Primrec fun q : (ℕ × ℕ) × List ℕ => parseRelCond q.1.1 q.1.2 q.2 := by
  have har : Primrec fun q : (ℕ × ℕ) × List ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have hy : Primrec fun q : (ℕ × ℕ) × List ℕ => q.1.2 := Primrec.snd.comp Primrec.fst
  have htake : Primrec fun q : (ℕ × ℕ) × List ℕ => q.2.take q.1.1 :=
    Primrec.list_take.comp har Primrec.snd
  have c1 : Primrec fun q : (ℕ × ℕ) × List ℕ => q.1.2 % 4 == 3 :=
    (Primrec.eq.decide.comp (Primrec.nat_mod.comp hy (.const 4)) (.const 3)).of_eq fun q => by
      by_cases h : q.1.2 % 4 = 3 <;> simp [h]
  have c2 : Primrec fun q : (ℕ × ℕ) × List ℕ => decide (q.1.1 ≤ q.2.length) :=
    Primrec.nat_le.decide.comp har (Primrec.list_length.comp Primrec.snd)
  have c3 : Primrec fun q : (ℕ × ℕ) × List ℕ =>
      (q.2.take q.1.1).all fun z => decide (z % 2 = 0 ∧ (z / 2).unpair.1 = q.1.2 / 4) :=
    (Primrec.list_all htake
      (Primrec.and.comp
        (Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.snd (.const 2)) (.const 0))
        (Primrec.eq.decide.comp
          (Primrec.fst.comp (Primrec.unpair.comp (Primrec.nat_div.comp Primrec.snd (.const 2))))
          (Primrec.nat_div.comp (hy.comp Primrec.fst) (.const 4)))).to₂).of_eq fun _ => by
      simp
  exact (Primrec.and.comp (Primrec.and.comp c1 c2) c3).of_eq fun _ => rfl

private theorem primrec_parseRelArity :
    Primrec fun q : (ℕ × List ℕ × List (Option (List (ℕ × List ℕ)))) × Option ℕ =>
      parseRelArity q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  let P := ℕ × List ℕ × List (Option (List (ℕ × List ℕ)))
  let Q := (P × ℕ) × (ℕ × List ℕ)
  have hx : Primrec fun q : Q => q.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have har : Primrec fun q : Q => q.1.2 := Primrec.snd.comp Primrec.fst
  have hy : Primrec fun q : Q => q.2.1 := Primrec.fst.comp Primrec.snd
  have htail : Primrec fun q : Q => q.2.2 := Primrec.snd.comp Primrec.snd
  have hacc : Primrec fun q : Q => (q.1.1.2.2[1 + q.1.2]?).getD none :=
    Primrec.option_getD.comp
      (Primrec.list_getElem?.comp
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.nat_add.comp (.const 1) har))
      (.const none)
  have htake : Primrec fun q : Q => q.2.2.take q.1.2 := Primrec.list_take.comp har htail
  have hcond : Primrec fun q : Q => parseRelCond q.1.2 q.2.1 q.2.2 :=
    primrec_parseRelCond.comp (Primrec.pair (Primrec.pair har hy) htail)
  have hsome : Primrec fun r : Q × List (ℕ × List ℕ) =>
      some ((r.1.2.1 / 4, r.1.1.1.1 :: r.1.2.1 :: r.1.2.2.take r.1.1.2) :: r.2) :=
    Primrec.option_some.comp (Primrec.list_cons.comp
      (Primrec.pair (Primrec.nat_div.comp (hy.comp Primrec.fst) (.const 4))
        (Primrec.list_cons.comp (hx.comp Primrec.fst)
          (Primrec.list_cons.comp (hy.comp Primrec.fst) (htake.comp Primrec.fst))))
      Primrec.snd)
  have hbody : Primrec fun q : Q =>
      if parseRelCond q.1.2 q.2.1 q.2.2 then
        match q.1.1.2.2[1 + q.1.2]? with
        | some (some st) => some ((q.2.1 / 4, q.1.1.1 :: q.2.1 :: q.2.2.take q.1.2) :: st)
        | _ => none
      else none :=
    (Primrec.cond hcond (Primrec.option_casesOn hacc (.const none) hsome.to₂)
      (.const none)).of_eq fun q => by
        cases hc : parseRelCond q.1.2 q.2.1 q.2.2
        · simp
        · cases ha : q.1.1.2.2[1 + q.1.2]? with
          | none => simp
          | some o => cases o <;> simp
  exact (Primrec.option_casesOn Primrec.snd (.const none)
    (Primrec.list_casesOn (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      (.const none)
      (hbody.comp (Primrec.pair
        (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.fst))
        Primrec.snd)).to₂).to₂).of_eq fun ⟨⟨x, rest, acc⟩, arOpt⟩ => by
    cases arOpt <;> cases rest <;> rfl

variable {L : Language.{u, v}} [Primcodable (Σ l, L.Relations l)]

private theorem computable_parseRelStep
    (hrel : Computable (Sigma.fst : (Σ l, L.Relations l) → ℕ)) :
    Computable fun p : ℕ × List ℕ × List (Option (List (ℕ × List ℕ))) =>
      parseRelStep L p.1 p.2.1 p.2.2 :=
  primrec_parseRelArity.to_comp.comp <| Computable.pair Computable.id <|
    Computable.option_map
      (Computable.decode.comp
        (Primrec.nat_div.to_comp.comp Computable.fst (Computable.const 4)))
      (hrel.comp Computable.snd).to₂

private theorem computable_parseList
    (hrel : Computable (Sigma.fst : (Σ l, L.Relations l) → ℕ)) :
    Computable (parseList L) := by
  have hstep : Computable fun p : ℕ × List ℕ × List (Option (List (ℕ × List ℕ))) =>
      parseStep L p.1 p.2.1 p.2.2 :=
    Computable.ite
      (Primrec.eq.comp (Primrec.nat_mod.comp .fst (.const 2)) (.const 0)).computablePred
      primrec_parseEqualStep.to_comp
      (Computable.ite
        (Primrec.eq.comp (Primrec.nat_mod.comp .fst (.const 4)) (.const 1)).computablePred
        (computable_parseRelStep hrel)
        (primrec_parseNumStep.to_comp.comp
          (Computable.pair Computable.fst (Computable.snd.comp Computable.snd))))
  have htable : Computable (parseTable L) :=
    Computable.snd.comp (Computable.list_foldl Computable.list_reverse
      (Computable.const (([], [some (List.nil : List (ℕ × List ℕ))]) :
        List ℕ × List (Option (List (ℕ × List ℕ)))))
      (Computable.pair
        (Computable.list_cons.comp (Computable.snd.comp Computable.snd)
          (Computable.fst.comp (Computable.fst.comp Computable.snd)))
        (Computable.list_cons.comp
          (hstep.comp (Computable.pair (Computable.snd.comp Computable.snd)
            (Computable.fst.comp Computable.snd)))
          (Computable.snd.comp (Computable.fst.comp Computable.snd)))).to₂)
  exact Primrec.option_getD.to_comp.comp (Primrec.list_head?.to_comp.comp htable)
    (Computable.const none)

private theorem computable_parseSubformula
    (hrel : Computable (Sigma.fst : (Σ l, L.Relations l) → ℕ)) (i : ℕ) :
    Computable fun c : ℕ => parseSubformula L i (ofNat (List ℕ) c) :=
  Computable.encode.comp <| Computable.snd.comp <|
    (Primrec.list_getD (0, [])).to_comp.comp
      (Computable.option_getD
        ((computable_parseList hrel).comp
          (Primrec.list_tail.to_comp.comp (Primrec.ofNat (List ℕ)).to_comp))
        (Computable.const []))
      (Computable.const i)

/-- `BoundedFormulaCode.left` is computable when relation-symbol arity is computable. -/
theorem computable_left (hrel : Computable (Sigma.fst : (Σ l, L.Relations l) → ℕ)) :
    Computable (BoundedFormulaCode.left L) := by
  have hh : Primrec fun c : ℕ => (ofNat (List ℕ) c).head?.getD 0 :=
    Primrec.option_getD.comp (Primrec.list_head?.comp (Primrec.ofNat (List ℕ))) (.const 0)
  exact Computable.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp hh (.const 4)) (.const 1)).computablePred
    (Primrec.nat_div.comp hh (.const 4)).to_comp
    (Computable.ite (Primrec.eq.comp hh (.const 3)).computablePred
      (computable_parseSubformula hrel 0)
      (Computable.ite (Primrec.eq.comp hh (.const 7)).computablePred
        (Computable.encode.comp (Primrec.list_tail.to_comp.comp (Primrec.ofNat (List ℕ)).to_comp))
        (Computable.const 0)))

/-- `BoundedFormulaCode.right` is computable when relation-symbol arity is computable. -/
theorem computable_right (hrel : Computable (Sigma.fst : (Σ l, L.Relations l) → ℕ)) :
    Computable (BoundedFormulaCode.right L) := by
  have hh : Primrec fun c : ℕ => (ofNat (List ℕ) c).head?.getD 0 :=
    Primrec.option_getD.comp (Primrec.list_head?.comp (Primrec.ofNat (List ℕ))) (.const 0)
  exact Computable.ite (Primrec.eq.comp hh (.const 3)).computablePred
    (computable_parseSubformula hrel 1) (Computable.const 0)

variable [Primcodable (Σ l, L.Functions l)]

private theorem computable₂_isValidLetter
    (hfun : Computable (Sigma.fst : (Σ l, L.Functions l) → ℕ)) :
    Computable₂ (isValidLetter L) := by
  have hx4 : Computable fun q : ℕ × ℕ => q.2 / 4 :=
    Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 4)
  have hterm : Computable fun q : ℕ × ℕ =>
      TermCode.isValid L q.1 (q.2 / 2).unpair.1 (q.2 / 2).unpair.2 :=
    (TermCode.computable_isValid hfun).comp (Computable.pair Computable.fst
      (Computable.unpair.comp (Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 2))))
  have hrel_ok : Computable fun q : ℕ × ℕ =>
      (decode₂ (Σ l, L.Relations l) (q.2 / 4)).isSome :=
    (Primrec.option_isSome.comp Primrec.decode₂).to_comp.comp hx4
  exact Computable.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp .snd (.const 2)) (.const 0)).computablePred
    hterm
    (Computable.ite
      (Primrec.eq.comp (Primrec.nat_mod.comp .snd (.const 4)) (.const 1)).computablePred
      hrel_ok (Computable.const true))

/-- `BoundedFormulaCode.isValid` is computable uniformly in `m`, `n`, and `c`. -/
theorem computable_isValid
    (hfun : Computable (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hrel : Computable (Sigma.fst : (Σ l, L.Relations l) → ℕ)) :
    Computable fun p : ℕ × ℕ × ℕ => BoundedFormulaCode.isValid L p.1 p.2.1 p.2.2 := by
  have hls : Computable fun p : ℕ × ℕ × ℕ => ofNat (List ℕ) p.2.2 :=
    (Primrec.ofNat (List ℕ)).to_comp.comp (Computable.snd.comp Computable.snd)
  have hall : Computable fun p : ℕ × ℕ × ℕ =>
      (ofNat (List ℕ) p.2.2).all (isValidLetter L p.1) :=
    Computable.list_all hls
      ((computable₂_isValidLetter hfun).comp
        (Computable.fst.comp Computable.fst) Computable.snd).to₂
  have htarget : Computable fun p : ℕ × ℕ × ℕ =>
      (some [(p.2.1, ofNat (List ℕ) p.2.2)] : Option (List (ℕ × List ℕ))) :=
    Computable.option_some.comp (Computable.list_cons.comp
      (Computable.pair (Computable.fst.comp Computable.snd) hls) (Computable.const []))
  have hparse : Computable fun p : ℕ × ℕ × ℕ =>
      decide (parseList L (ofNat (List ℕ) p.2.2) = some [(p.2.1, ofNat (List ℕ) p.2.2)]) :=
    Primrec.eq.decide.to_comp.comp ((computable_parseList hrel).comp hls) htarget
  exact Primrec.and.to_comp.comp hall hparse

/-- The validity predicate for bounded formula codes is computable uniformly in `(m, n, c)`. -/
theorem computablePred_exists_boundedCode_uncurry
    (hfun : Computable (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hrel : Computable (Sigma.fst : (Σ l, L.Relations l) → ℕ)) :
    ComputablePred fun p : ℕ × ℕ × ℕ =>
      ∃ φ : L.BoundedFormula (Fin p.1) p.2.1, φ.boundedCode = p.2.2 :=
  ComputablePred.computable_iff.2
    ⟨fun p => BoundedFormulaCode.isValid L p.1 p.2.1 p.2.2,
      computable_isValid hfun hrel,
      funext fun p => propext (isValid_eq_true_iff p.1 p.2.1 p.2.2).symm⟩

/-- For fixed `m` and `n`, the set of codes of formulas in `L.BoundedFormula (Fin m) n` is
computable. -/
theorem computablePred_exists_boundedCode
    (hfun : Computable (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hrel : Computable (Sigma.fst : (Σ l, L.Relations l) → ℕ)) (m n : ℕ) :
    ComputablePred fun c => ∃ φ : L.BoundedFormula (Fin m) n, φ.boundedCode = c := by
  obtain ⟨inst, h⟩ := computablePred_exists_boundedCode_uncurry hfun hrel
  exact ⟨fun c => inst (m, n, c),
    h.comp (Computable.pair (Computable.const m) (Computable.pair (Computable.const n) .id))⟩

/-- The exact decoder `L.boundedDecode`, composed with `boundedCode`, is computable uniformly in
`(m, n, c)`. -/
theorem computable_map_boundedCode_boundedDecode_uncurry
    (hfun : Computable (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hrel : Computable (Sigma.fst : (Σ l, L.Relations l) → ℕ)) :
    Computable fun p : ℕ × ℕ × ℕ =>
      (L.boundedDecode (Fin p.1) p.2.1 p.2.2).map BoundedFormula.boundedCode :=
  (Computable.cond (computable_isValid hfun hrel)
    (Computable.option_some.comp (Computable.snd.comp Computable.snd))
    (Computable.const none)).of_eq fun p => by
      simp [map_boundedCode_boundedDecode]

/-- For fixed `m` and `n`, the exact decoder `L.boundedDecode (Fin m) n`, composed with
`boundedCode`, is computable. -/
theorem computable_map_boundedCode_boundedDecode
    (hfun : Computable (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hrel : Computable (Sigma.fst : (Σ l, L.Relations l) → ℕ)) (m n : ℕ) :
    Computable fun c => (L.boundedDecode (Fin m) n c).map BoundedFormula.boundedCode :=
  (computable_map_boundedCode_boundedDecode_uncurry hfun hrel).comp
    (Computable.pair (Computable.const m) (Computable.pair (Computable.const n) Computable.id))

end Computability

end TauCeti.BoundedFormulaCode

/-! ### Existential summary for effectively presented languages -/

namespace FirstOrder.Language

open TauCeti BoundedFormula

variable {L : Language.{u, v}} [Encodable (Σ l, L.Functions l)]
variable [Primcodable (Σ l, L.Relations l)]

/-- **Effective syntax of formulas.** For a language whose relation symbols are `Primcodable` with
computable arity, the codes of bounded formulas over any encodable free-variable type `α` and any
number `n` of bound positions are built and taken apart computably and uniformly: `⊥` from `n`, an
equality from `n` and the codes of its two terms, a relation application from `n`, the code of its
symbol and the codes of its arguments, an implication from the codes of its two parts, and a
universal quantification from the code of its body. Conversely the outermost constructor (tagged `0`
to `4` in that order), the codes of the immediate subformulas, the code of the relation symbol and
the codes of the terms of an atom are computable from the code. -/
theorem computable_boundedCode
    (hrel : Computable (Sigma.fst : (Σ l, L.Relations l) → ℕ)) :
    ∃ (mkBot : ℕ → ℕ) (mkEq : ℕ × ℕ × ℕ → ℕ) (mkRel : ℕ × ℕ × List ℕ → ℕ)
      (mkImp : ℕ → ℕ → ℕ) (mkAll : ℕ → ℕ) (tag left right : ℕ → ℕ) (args : ℕ → List ℕ),
      Computable mkBot ∧ Computable mkEq ∧ Computable mkRel ∧ Computable₂ mkImp ∧
      Computable mkAll ∧
      Computable tag ∧ Computable left ∧ Computable right ∧ Computable args ∧
      ∀ {α : Type w} [Encodable α] {n : ℕ} (φ : L.BoundedFormula α n),
        match φ with
        | falsum => mkBot n = φ.boundedCode ∧ tag φ.boundedCode = 0
        | equal t₁ t₂ => mkEq (n, encode t₁, encode t₂) = φ.boundedCode ∧
            tag φ.boundedCode = 1 ∧ args φ.boundedCode = [encode t₁, encode t₂]
        | @rel _ _ _ l R ts =>
            mkRel (n, encode (⟨l, R⟩ : Σ l, L.Relations l), List.ofFn fun i => encode (ts i)) =
                φ.boundedCode ∧
              tag φ.boundedCode = 2 ∧
              left φ.boundedCode = encode (⟨l, R⟩ : Σ l, L.Relations l) ∧
              args φ.boundedCode = List.ofFn fun i => encode (ts i)
        | imp φ₁ φ₂ => mkImp φ₁.boundedCode φ₂.boundedCode = φ.boundedCode ∧
            tag φ.boundedCode = 3 ∧ left φ.boundedCode = φ₁.boundedCode ∧
            right φ.boundedCode = φ₂.boundedCode
        | all ψ => mkAll ψ.boundedCode = φ.boundedCode ∧ tag φ.boundedCode = 4 ∧
            left φ.boundedCode = ψ.boundedCode :=
  ⟨BoundedFormulaCode.mkBot, BoundedFormulaCode.mkEq, BoundedFormulaCode.mkRel,
    BoundedFormulaCode.mkImp, BoundedFormulaCode.mkAll, BoundedFormulaCode.tag,
    BoundedFormulaCode.left L, BoundedFormulaCode.right L, BoundedFormulaCode.args,
    BoundedFormulaCode.primrec_mkBot.to_comp, BoundedFormulaCode.primrec_mkEq.to_comp,
    BoundedFormulaCode.primrec_mkRel.to_comp, BoundedFormulaCode.primrec₂_mkImp.to_comp,
    BoundedFormulaCode.primrec_mkAll.to_comp, BoundedFormulaCode.primrec_tag.to_comp,
    BoundedFormulaCode.computable_left hrel, BoundedFormulaCode.computable_right hrel,
    BoundedFormulaCode.primrec_args.to_comp, fun φ => by
      cases φ with
      | falsum =>
        exact ⟨BoundedFormulaCode.mkBot_eq_boundedCode _,
          BoundedFormulaCode.tag_boundedCode_bot _⟩
      | equal t₁ t₂ =>
        exact ⟨BoundedFormulaCode.mkEq_eq_boundedCode t₁ t₂,
          BoundedFormulaCode.tag_boundedCode_bdEqual t₁ t₂,
          BoundedFormulaCode.args_boundedCode_bdEqual t₁ t₂⟩
      | rel R ts =>
        exact ⟨BoundedFormulaCode.mkRel_eq_boundedCode R ts,
          BoundedFormulaCode.tag_boundedCode_rel R ts,
          BoundedFormulaCode.left_boundedCode_rel R ts,
          BoundedFormulaCode.args_boundedCode_rel R ts⟩
      | imp φ₁ φ₂ =>
        exact ⟨BoundedFormulaCode.mkImp_eq_boundedCode φ₁ φ₂,
          BoundedFormulaCode.tag_boundedCode_imp φ₁ φ₂,
          BoundedFormulaCode.left_boundedCode_imp φ₁ φ₂,
          BoundedFormulaCode.right_boundedCode_imp φ₁ φ₂⟩
      | all ψ =>
        exact ⟨BoundedFormulaCode.mkAll_eq_boundedCode ψ,
          BoundedFormulaCode.tag_boundedCode_all ψ,
          BoundedFormulaCode.left_boundedCode_all ψ⟩⟩

end FirstOrder.Language

/-! ### Checks -/

section Checks

open FirstOrder Language TauCeti

/-- A language with a single unary function symbol `s` and no relations. -/
private inductive UnaryFunc : ℕ → Type
  | s : UnaryFunc 1

private abbrev unaryLang : Language.{0, 0} :=
  ⟨UnaryFunc, fun _ => Empty⟩

private local instance : Primcodable (Σ l, UnaryFunc l) :=
  Primcodable.ofEquiv Unit
    { toFun := fun _ => ()
      invFun := fun _ => ⟨1, UnaryFunc.s⟩
      left_inv := by rintro ⟨_, f⟩; cases f; rfl
      right_inv := fun _ => rfl }

private local instance : Primcodable (Σ _ : ℕ, Empty) :=
  Primcodable.ofEquiv Empty
    { toFun := fun ⟨_, r⟩ => r.elim
      invFun := Empty.elim
      left_inv := fun ⟨_, r⟩ => r.elim
      right_inv := fun e => e.elim }

/-- In a language with one unary function symbol `s`, `s(x₀) = x₀` over `Fin 1` decodes to itself,
and `TermCode` recognizes and decomposes `s(x₀)`. -/
example :
    let x0 : unaryLang.Term (Fin 1 ⊕ Fin 0) := Term.var (Sum.inl 0)
    let sx0 : unaryLang.Term (Fin 1 ⊕ Fin 0) := Term.func UnaryFunc.s ![x0]
    let φ : unaryLang.Formula (Fin 1) :=
      (Term.func UnaryFunc.s ![Term.var 0]).equal (Term.var 0)
    unaryLang.boundedDecode (Fin 1) 0 φ.boundedCode = some φ ∧
      TermCode.isValid unaryLang 1 0 (encode sx0) = true ∧
      TermCode.tag (encode sx0) = 1 ∧
      TermCode.head (encode sx0) = encode (⟨1, UnaryFunc.s⟩ : Σ l, unaryLang.Functions l) ∧
      TermCode.args unaryLang (encode sx0) = [encode x0] := by
  refine ⟨boundedDecode_boundedCode _, TermCode.isValid_encode _, TermCode.tag_encode_func _ _,
    TermCode.head_encode_func _ _, ?_⟩
  simp

end Checks
