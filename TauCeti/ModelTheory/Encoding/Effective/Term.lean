/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.RE
public import Mathlib.ModelTheory.Encoding
public import TauCeti.ModelTheory.Encoding.Term
import Mathlib.Data.Nat.Bitwise
import TauCeti.Computability.Partrec.List
import TauCeti.Logic.Encodable.Basic
import TauCeti.Logic.Equiv.List

/-!
# Effective syntax and validity of first-order term codes

Mathlib's list encoding `FirstOrder.Language.Term.listEncode` spells a term as a Polish list of
variables and function symbols, and `Encodable.encode` codes a term as the natural-number code of
this list. When the function symbols carry a `Primcodable` structure whose arity map `Sigma.fst`
is computable, this file constructs explicit computable operations on term codes:

* `TauCeti.TermCode.mkVar` and `TauCeti.TermCode.mkFunc`: build variable and application codes;
* `TauCeti.TermCode.tag`, `TauCeti.TermCode.head`, and `TauCeti.TermCode.args`: inspect the
  constructor (`0` for a variable, `1` for an application), the variable or function-symbol code,
  and the list of argument term codes;
* `TauCeti.TermCode.isValid`: exact computable validity test recognizing the codes of terms in
  `L.Term (Fin m ⊕ Fin n)`, uniformly in `m`, `n`, and the code.

These results are summarized in `FirstOrder.Language.computable_termCode`. Contexts `Fin m ⊕ Fin n`
are coded uniformly by value via `Encodable.encode_fin`.

## References

The underlying list encoding of terms is that of `Mathlib.ModelTheory.Encoding` (Aaron Anderson).
-/

public section

universe u v w

open Encodable Denumerable

namespace TauCeti.TermCode

open FirstOrder Language

section Definitions

/-- Builds the code of a variable term from the code of the variable. -/
protected def mkVar (v : ℕ) : ℕ :=
  encode [2 * v]

/-- Builds the code of a function application from the code of the function symbol and the list
of codes of its arguments. -/
protected def mkFunc (f : ℕ) (args : List ℕ) : ℕ :=
  encode ((2 * f + 1) :: args.flatMap (ofNat (List ℕ)))

/-- The constructor tag of a coded term: `0` for a variable, `1` for a function application. -/
protected def tag (c : ℕ) : ℕ :=
  ((ofNat (List ℕ) c).head?.getD 0) % 2

/-- The payload of the head symbol of a coded term: the variable code or function-symbol code. -/
protected def head (c : ℕ) : ℕ :=
  ((ofNat (List ℕ) c).head?.getD 0) / 2

theorem mkVar_def (v : ℕ) : TermCode.mkVar v = encode [2 * v] := (rfl)

theorem mkFunc_def (f : ℕ) (args : List ℕ) :
    TermCode.mkFunc f args = encode ((2 * f + 1) :: args.flatMap (ofNat (List ℕ))) := (rfl)

theorem tag_def (c : ℕ) : TermCode.tag c = ((ofNat (List ℕ) c).head?.getD 0) % 2 := (rfl)

theorem head_def (c : ℕ) : TermCode.head c = ((ofNat (List ℕ) c).head?.getD 0) / 2 := (rfl)

variable (L : Language.{u, v}) [Encodable (Σ l, L.Functions l)]

/-- One right-to-left stack step parsing coded term symbols into coded term lists. -/
private def parseStep (x : ℕ) (st : List (List ℕ)) : List (List ℕ) :=
  if x % 2 = 0 then [x] :: st
  else match decode (α := Σ l, L.Functions l) (x / 2) with
    | some F => if F.1 ≤ st.length then (x :: (st.take F.1).flatten) :: st.drop F.1 else []
    | none => []

/-- Right-to-left stack parser on lists of coded term symbols. -/
private def parseList (ls : List ℕ) : List (List ℕ) :=
  ls.foldr (parseStep L) []

/-- The codes of the argument terms of a coded function application. -/
protected def args (c : ℕ) : List ℕ :=
  (parseList L (ofNat (List ℕ) c).tail).map encode

/-- Tests whether `x` is the canonical code of a letter in
`(Fin m ⊕ Fin n) ⊕ Σ l, L.Functions l`. -/
private def isValidLetter (m n x : ℕ) : Bool :=
  if x % 2 = 0 then
    if (x / 2) % 2 = 0 then decide ((x / 2) / 2 < m) else decide ((x / 2) / 2 < n)
  else
    ((decode (α := Σ l, L.Functions l) (x / 2)).map encode) == some (x / 2)

/-- Tests whether `c` is the code of a term in `L.Term (Fin m ⊕ Fin n)`. -/
protected def isValid (m n c : ℕ) : Bool :=
  let ls := ofNat (List ℕ) c
  ls.all (isValidLetter L m n) && decide (parseList L ls = [ls])

end Definitions

section Correctness

variable {L : Language.{u, v}} [Encodable (Σ l, L.Functions l)]

private theorem flatMap_finRange_map_encode_getElem {α : Type*} [Encodable α]
    (l : List (L.Term α)) {n : ℕ} (hn : n ≤ l.length) :
    ((List.finRange n).flatMap fun i : Fin n =>
      (l[i.val]'(i.isLt.trans_le hn)).listEncode.map encode) =
      ((l.map fun t => t.listEncode.map encode).take n).flatten := by
  rw [List.flatMap_def]
  congr 1
  exact List.ext_getElem (by simp [hn]) (by simp)

/-- On valid lists of term letters, `parseList` produces the coded spellings of
`Term.listDecode`. -/
private theorem parseList_map_encode {α : Type*} [Encodable α]
    (l : List (α ⊕ Σ i, L.Functions i)) :
    parseList L (l.map encode) =
      (Term.listDecode l).map fun t => t.listEncode.map encode := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [parseList, List.map_cons, List.foldr_cons]
    change parseStep L (encode x) (parseList L (l.map encode)) = _
    rw [ih]
    rcases x with a | ⟨n, f⟩
    · simp [parseStep, Term.listDecode, Term.listEncode]
    · have hmod : encode (Sum.inr (⟨n, f⟩ : Σ i, L.Functions i) :
          α ⊕ Σ i, L.Functions i) % 2 ≠ 0 := by rw [encode_inr]; omega
      have hdiv : encode (Sum.inr (⟨n, f⟩ : Σ i, L.Functions i) :
          α ⊕ Σ i, L.Functions i) / 2 = encode (⟨n, f⟩ : Σ i, L.Functions i) := by
        rw [encode_inr]; omega
      simp only [parseStep, hmod, ↓reduceIte, hdiv, encodek, List.length_map, Term.listDecode]
      by_cases hn : n ≤ (Term.listDecode l).length
      · simp only [hn, ↓reduceDIte, ↓reduceIte, List.map_cons, Term.listEncode, List.map_flatMap,
          List.map_drop]
        have harg := flatMap_finRange_map_encode_getElem (Term.listDecode l) hn
        simpa [List.flatMap_def] using congrArg
          (fun s => (encode (Sum.inr (⟨n, f⟩ : Σ i, L.Functions i) :
              α ⊕ Σ i, L.Functions i) :: s) ::
            ((Term.listDecode l).drop n).map fun t => t.listEncode.map encode) harg.symm
      · simp [hn]

private theorem isValidLetter_eq_true_iff (m n x : ℕ) :
    isValidLetter L m n x = true ↔
      (decode (α := (Fin m ⊕ Fin n) ⊕ Σ l, L.Functions l) x).map encode = some x := by
  unfold isValidLetter
  cases x using Nat.bitCasesOn with
  | bit b₁ y =>
    cases b₁
    · rw [decode_sum_val, decodeSum, Nat.bodd_bit, Nat.div2_bit, Nat.bit_false]
      simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
      cases y using Nat.bitCasesOn with
      | bit b₂ z =>
        cases b₂
        · rw [decode_sum_val, decodeSum, Nat.bodd_bit, Nat.div2_bit, Nat.bit_false]
          simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left _ (by omega : 0 < 2),
            decide_eq_true_eq, Option.map_map, Function.comp_def]
          have hmap : (decode (α := Fin m) z).map (fun a =>
              encode (Sum.inl (Sum.inl a) : (Fin m ⊕ Fin n) ⊕ Σ l, L.Functions l)) =
              ((decode (α := Fin m) z).map Fin.val).map fun i => 2 * (2 * i) := by
            rw [Option.map_map]; congr 1
          rw [hmap, map_val_decode_fin, decode_nat]
          by_cases hlt : z < m <;> simp [Option.filter, hlt]
        · rw [decode_sum_val, decodeSum, Nat.bodd_bit, Nat.div2_bit, Nat.bit_true]
          simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < 2),
            one_ne_zero, ↓reduceIte, decide_eq_true_eq, Option.map_map, Function.comp_def,
            show (2 * z + 1) / 2 = z by omega]
          have hmap : (decode (α := Fin n) z).map (fun a =>
              encode (Sum.inl (Sum.inr a) : (Fin m ⊕ Fin n) ⊕ Σ l, L.Functions l)) =
              ((decode (α := Fin n) z).map Fin.val).map fun i => 2 * (2 * i + 1) := by
            rw [Option.map_map]; congr 1
          rw [hmap, map_val_decode_fin, decode_nat]
          by_cases hlt : z < n <;> simp [Option.filter, hlt]
    · rw [decode_sum_val, decodeSum, Nat.bodd_bit, Nat.div2_bit, Nat.bit_true]
      simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < 2), one_ne_zero,
        ↓reduceIte, beq_iff_eq, show (2 * y + 1) / 2 = y by omega, Option.map_map,
        Function.comp_def]
      cases h : decode (α := Σ l, L.Functions l) y with
      | none => simp
      | some F => simp [encode_inr]

/-- `mkVar` builds the code of a variable term. -/
theorem mkVar_encode {α : Type*} [Encodable α] (a : α) :
    TermCode.mkVar (encode a) = encode (Term.var a : L.Term α) := by
  rw [mkVar_def, Term.encode_var, ← encode_list_map_encode]
  simp

/-- `mkFunc` builds the code of a function application from the symbol code and argument codes. -/
theorem mkFunc_encode {α : Type*} [Encodable α] {l : ℕ} (f : L.Functions l)
    (ts : Fin l → L.Term α) :
    TermCode.mkFunc (encode (⟨l, f⟩ : Σ l, L.Functions l)) (List.ofFn fun i => encode (ts i)) =
      encode (Term.func f ts) := by
  rw [mkFunc_def, Term.encode_eq_encode_listEncode,
    ← encode_list_map_encode (Term.func f ts).listEncode]
  congr 1
  simp [Term.listEncode, List.ofFn_eq_map, List.flatMap_map, Term.encode_eq_encode_listEncode,
    ofNat_encode_list, List.map_flatMap]

/-- `tag` returns `0` on a coded variable term. -/
theorem tag_encode_var {α : Type*} [Encodable α] (a : α) :
    TermCode.tag (encode (Term.var a : L.Term α)) = 0 := by
  simp [tag_def, Term.encode_var]

/-- `head` recovers the variable code of a coded variable term. -/
theorem head_encode_var {α : Type*} [Encodable α] (a : α) :
    TermCode.head (encode (Term.var a : L.Term α)) = encode a := by
  simp [head_def, Term.encode_var]

/-- `tag` returns `1` on a coded function application. -/
theorem tag_encode_func {α : Type*} [Encodable α] {l : ℕ} (f : L.Functions l)
    (ts : Fin l → L.Term α) :
    TermCode.tag (encode (Term.func f ts)) = 1 := by
  simp only [tag_def, Term.encode_eq_encode_listEncode, ofNat_encode_list, Term.listEncode,
    List.map_cons, List.head?_cons, Option.getD_some, encode_inr]
  omega

/-- `head` recovers the function-symbol code of a coded function application. -/
theorem head_encode_func {α : Type*} [Encodable α] {l : ℕ} (f : L.Functions l)
    (ts : Fin l → L.Term α) :
    TermCode.head (encode (Term.func f ts)) = encode (⟨l, f⟩ : Σ l, L.Functions l) := by
  simp only [head_def, Term.encode_eq_encode_listEncode, ofNat_encode_list, Term.listEncode,
    List.map_cons, List.head?_cons, Option.getD_some, encode_inr]
  omega

/-- `args` recovers the codes of the argument terms of a coded function application. -/
theorem args_encode_func {α : Type*} [Encodable α] {l : ℕ} (f : L.Functions l)
    (ts : Fin l → L.Term α) :
    TermCode.args L (encode (Term.func f ts)) = List.ofFn fun i => encode (ts i) := by
  have hdec : Term.listDecode ((List.finRange l).flatMap fun i => (ts i).listEncode) =
      (List.finRange l).map ts := by
    simpa [List.flatMap_map, Function.comp_def] using
      Term.listDecode_encode_list ((List.finRange l).map ts)
  rw [TermCode.args, Term.encode_eq_encode_listEncode, ofNat_encode_list, Term.listEncode,
    List.map_cons, List.tail_cons, parseList_map_encode, hdec, List.map_map, List.map_map,
    List.ofFn_eq_map]
  congr 1
  funext i
  simp [Term.encode_eq_encode_listEncode]

/-- `TermCode.isValid L m n c` holds exactly when `c` codes a term in `L.Term (Fin m ⊕ Fin n)`. -/
theorem isValid_eq_true_iff (m n c : ℕ) :
    TermCode.isValid L m n c = true ↔ ∃ t : L.Term (Fin m ⊕ Fin n), encode t = c := by
  simp only [TermCode.isValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    isValidLetter_eq_true_iff]
  constructor
  · rintro ⟨hlet, hparse⟩
    obtain ⟨l, hl⟩ := (exists_map_encode_eq_iff
      (α := (Fin m ⊕ Fin n) ⊕ Σ i, L.Functions i) _).2 hlet
    rw [← hl, parseList_map_encode] at hparse
    have hdec : (Term.listDecode l).map Term.listEncode = [l] := by
      rcases hd : Term.listDecode l with _ | ⟨t, ts⟩
      · simp [hd] at hparse
      · rcases ts with _ | ⟨t', ts⟩
        · simp only [hd, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hparse
          simp [List.map_injective_iff.2 encode_injective hparse]
        · simp [hd] at hparse
    obtain ⟨t, rfl⟩ := Term.exists_listEncode_eq_iff.2 hdec
    exact ⟨t, by rw [Term.encode_eq_encode_listEncode, ← encode_list_map_encode, hl, encode_ofNat]⟩
  · rintro ⟨t, rfl⟩
    rw [Term.encode_eq_encode_listEncode, ofNat_encode_list]
    refine ⟨(exists_map_encode_eq_iff (α := (Fin m ⊕ Fin n) ⊕ Σ i, L.Functions i) _).1
      ⟨t.listEncode, rfl⟩, ?_⟩
    rw [parseList_map_encode, Term.listDecode_listEncode]
    simp

end Correctness

section Computability

/-- `TermCode.mkVar` is primitive recursive. -/
theorem primrec_mkVar : Primrec TermCode.mkVar :=
  Primrec.encode.comp (Primrec.list_cons.comp (Primrec.nat_mul.comp (.const 2) .id) (.const []))

/-- `TermCode.mkFunc` is primitive recursive. -/
theorem primrec₂_mkFunc : Primrec₂ TermCode.mkFunc :=
  Primrec.encode.comp (Primrec.list_cons.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .fst) (.const 1))
    (Primrec.list_flatMap .snd ((Primrec.ofNat (List ℕ)).comp .snd).to₂))

/-- `TermCode.tag` is primitive recursive. -/
theorem primrec_tag : Primrec TermCode.tag :=
  Primrec.nat_mod.comp
    (Primrec.option_getD.comp (Primrec.list_head?.comp (Primrec.ofNat (List ℕ))) (.const 0))
    (.const 2)

/-- `TermCode.head` is primitive recursive. -/
theorem primrec_head : Primrec TermCode.head :=
  Primrec.nat_div.comp
    (Primrec.option_getD.comp (Primrec.list_head?.comp (Primrec.ofNat (List ℕ))) (.const 0))
    (.const 2)

variable {L : Language.{u, v}} [Primcodable (Σ l, L.Functions l)]

private theorem computable₂_parseStep
    (hfun : Computable (Sigma.fst : (Σ l, L.Functions l) → ℕ)) :
    Computable₂ (parseStep L) := by
  let S := (ℕ × List (List ℕ)) × (Σ l, L.Functions l)
  have hx : Computable fun p : S => p.1.1 := Computable.fst.comp Computable.fst
  have hst : Computable fun p : S => p.1.2 := Computable.snd.comp Computable.fst
  have har : Computable fun p : S => p.2.1 := hfun.comp Computable.snd
  have hsome : Computable fun p : S =>
      if p.2.1 ≤ p.1.2.length then
        (p.1.1 :: (p.1.2.take p.2.1).flatten) :: p.1.2.drop p.2.1
      else [] :=
    (Computable.cond
      (Primrec.nat_le.decide.to_comp.comp har (Computable.list_length.comp hst))
      (Computable.list_cons.comp
        (Computable.list_cons.comp hx
          (Primrec.list_flatten.to_comp.comp (Primrec.list_take.to_comp.comp har hst)))
        (Primrec.list_drop.to_comp.comp har hst))
      (Computable.const [])).of_eq fun p => by by_cases h : p.2.1 ≤ p.1.2.length <;> simp [h]
  have hodd : Computable fun p : ℕ × List (List ℕ) =>
      match decode (α := Σ l, L.Functions l) (p.1 / 2) with
      | some F => if F.1 ≤ p.2.length then (p.1 :: (p.2.take F.1).flatten) :: p.2.drop F.1 else []
      | none => [] :=
    (Computable.option_casesOn
      (Computable.decode.comp (Primrec.nat_div.to_comp.comp Computable.fst (Computable.const 2)))
      (Computable.const []) hsome.to₂).of_eq fun p => by
        cases decode (α := Σ l, L.Functions l) (p.1 / 2) <;> rfl
  exact (Computable.cond
    (Primrec.eq.decide.to_comp.comp
      (Primrec.nat_mod.to_comp.comp Computable.fst (Computable.const 2)) (Computable.const 0))
    (Computable.list_cons.comp
      (Computable.list_cons.comp Computable.fst (Computable.const [])) Computable.snd)
    hodd).of_eq fun p => by simp [parseStep]

private theorem computable_parseList
    (hfun : Computable (Sigma.fst : (Σ l, L.Functions l) → ℕ)) :
    Computable (parseList L) :=
  Computable.list_foldr Computable.id (Computable.const [])
    ((computable₂_parseStep hfun).comp
      (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)).to₂

/-- `TermCode.args` is computable when function-symbol arity is computable. -/
theorem computable_args (hfun : Computable (Sigma.fst : (Σ l, L.Functions l) → ℕ)) :
    Computable (TermCode.args L) :=
  Computable.list_map
    ((computable_parseList hfun).comp
      (Primrec.list_tail.to_comp.comp (Primrec.ofNat (List ℕ)).to_comp))
    (Computable.encode.comp Computable.snd).to₂

private theorem primrec_isValidLetter :
    Primrec fun p : (ℕ × ℕ) × ℕ => isValidLetter L p.1.1 p.1.2 p.2 := by
  have hx : Primrec fun p : (ℕ × ℕ) × ℕ => p.2 := Primrec.snd
  have hx2 : Primrec fun p : (ℕ × ℕ) × ℕ => p.2 / 2 := Primrec.nat_div.comp hx (.const 2)
  have heven : Primrec fun p : (ℕ × ℕ) × ℕ =>
      if (p.2 / 2) % 2 = 0 then decide ((p.2 / 2) / 2 < p.1.1)
      else decide ((p.2 / 2) / 2 < p.1.2) :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hx2 (.const 2)) (.const 0))
      (Primrec.nat_lt.decide.comp (Primrec.nat_div.comp hx2 (.const 2))
        (Primrec.fst.comp Primrec.fst))
      (Primrec.nat_lt.decide.comp (Primrec.nat_div.comp hx2 (.const 2))
        (Primrec.snd.comp Primrec.fst))
  have hodd : Primrec fun p : (ℕ × ℕ) × ℕ =>
      ((decode (α := Σ l, L.Functions l) (p.2 / 2)).map encode) == some (p.2 / 2) :=
    (Primrec.eq.decide.comp
      (Primrec.option_map (Primrec.decode.comp hx2) (Primrec.encode.comp Primrec.snd).to₂)
      (Primrec.option_some.comp hx2)).of_eq fun p => by
        cases decode (α := Σ l, L.Functions l) (p.2 / 2) with
        | none => rfl
        | some F => by_cases h : encode F = p.2 / 2 <;> simp [h]
  exact Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hx (.const 2)) (.const 0)) heven hodd

/-- `TermCode.isValid` is computable uniformly in `m`, `n`, and `c`. -/
theorem computable_isValid (hfun : Computable (Sigma.fst : (Σ l, L.Functions l) → ℕ)) :
    Computable fun p : ℕ × ℕ × ℕ => TermCode.isValid L p.1 p.2.1 p.2.2 := by
  have hls : Computable fun p : ℕ × ℕ × ℕ => ofNat (List ℕ) p.2.2 :=
    (Primrec.ofNat (List ℕ)).to_comp.comp (Computable.snd.comp Computable.snd)
  have hlet : Computable₂ fun (p : ℕ × ℕ × ℕ) (x : ℕ) => isValidLetter L p.1 p.2.1 x :=
    (primrec_isValidLetter.to_comp.comp
      (Computable.pair
        (Computable.pair (Computable.fst.comp Computable.fst)
          (Computable.fst.comp (Computable.snd.comp Computable.fst)))
        Computable.snd)).to₂
  have hall : Computable fun p : ℕ × ℕ × ℕ =>
      (ofNat (List ℕ) p.2.2).all (isValidLetter L p.1 p.2.1) :=
    Computable.list_all hls hlet
  have hparse : Computable fun p : ℕ × ℕ × ℕ =>
      decide (parseList L (ofNat (List ℕ) p.2.2) = [ofNat (List ℕ) p.2.2]) :=
    Primrec.eq.decide.to_comp.comp ((computable_parseList hfun).comp hls)
      (Computable.list_cons.comp hls (Computable.const []))
  exact (Primrec.and.to_comp.comp hall hparse).of_eq fun _ => rfl

/-- The set of codes of terms in `L.Term (Fin m ⊕ Fin n)` is computable. -/
theorem computablePred_exists_encode_term
    (hfun : Computable (Sigma.fst : (Σ l, L.Functions l) → ℕ)) (m n : ℕ) :
    ComputablePred fun c => ∃ t : L.Term (Fin m ⊕ Fin n), encode t = c :=
  ComputablePred.computable_iff.2
    ⟨fun c => TermCode.isValid L m n c,
      (computable_isValid hfun).comp
        (Computable.pair (Computable.const m) (Computable.pair (Computable.const n) Computable.id)),
      funext fun c => propext (isValid_eq_true_iff m n c).symm⟩

end Computability

end TauCeti.TermCode

namespace FirstOrder.Language

open TauCeti

variable {L : Language.{u, v}} [Primcodable (Σ l, L.Functions l)]

/-- **Effective syntax of terms.** For a language whose function symbols are `Primcodable` with
computable arity, the codes of terms over any encodable variable type `α` are built and taken
apart computably and uniformly: a variable from the code of the variable, an application from the
code of its function symbol and the list of codes of its arguments; conversely the kind of a term
(`0` for a variable, `1` for an application), the code of its variable or symbol, and the codes of
its arguments. -/
theorem computable_termCode
    (hfun : Computable (Sigma.fst : (Σ l, L.Functions l) → ℕ)) :
    ∃ (mkVar : ℕ → ℕ) (mkFunc : ℕ → List ℕ → ℕ) (tag head : ℕ → ℕ) (args : ℕ → List ℕ),
      Computable mkVar ∧ Computable₂ mkFunc ∧ Computable tag ∧ Computable head ∧ Computable args ∧
      ∀ {α : Type w} [Encodable α] (t : L.Term α),
        match t with
        | .var x => mkVar (encode x) = encode t ∧ tag (encode t) = 0 ∧ head (encode t) = encode x
        | @Term.func _ _ l f ts =>
            mkFunc (encode (⟨l, f⟩ : Σ l, L.Functions l)) (List.ofFn fun i => encode (ts i)) =
                encode t ∧
              tag (encode t) = 1 ∧ head (encode t) = encode (⟨l, f⟩ : Σ l, L.Functions l) ∧
              args (encode t) = List.ofFn fun i => encode (ts i) :=
  ⟨TermCode.mkVar, TermCode.mkFunc, TermCode.tag, TermCode.head, TermCode.args L,
    TermCode.primrec_mkVar.to_comp, TermCode.primrec₂_mkFunc.to_comp,
    TermCode.primrec_tag.to_comp, TermCode.primrec_head.to_comp,
    TermCode.computable_args hfun, fun t => by
      cases t with
      | var x =>
        exact ⟨TermCode.mkVar_encode x, TermCode.tag_encode_var x, TermCode.head_encode_var x⟩
      | func f ts =>
        exact ⟨TermCode.mkFunc_encode f ts, TermCode.tag_encode_func f ts,
          TermCode.head_encode_func f ts, TermCode.args_encode_func f ts⟩⟩

end FirstOrder.Language
