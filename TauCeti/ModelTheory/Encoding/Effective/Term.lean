/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.RE
public import Mathlib.ModelTheory.Encoding
public import TauCeti.ModelTheory.Encoding.Term
import Mathlib.Data.Set.List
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

The constructors and destructors (`mkVar`, `mkFunc`, `tag`, `head`, `args`) are summarized in
`FirstOrder.Language.computable_termCode`. Computability of term validity is given separately by
`TauCeti.TermCode.computable_isValid`, `TauCeti.TermCode.computablePred_exists_encode_term_uncurry`,
and `TauCeti.TermCode.computablePred_exists_encode_term`. Contexts `Fin m ⊕ Fin n` are coded
uniformly by value via `Encodable.encode_fin`.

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

/-- The codes of the argument terms of a coded term: the arguments of a function application, and
`[]` for a variable. On numbers that do not code a term the value is junk. -/
protected def args (c : ℕ) : List ℕ :=
  (((decode (α := List (ℕ ⊕ Σ l, L.Functions l)) c).getD []).tail.foldr
    Term.decodeStep []).map encode

theorem args_def (c : ℕ) :
    TermCode.args L c =
      (((decode (α := List (ℕ ⊕ Σ l, L.Functions l)) c).getD []).tail.foldr
        Term.decodeStep []).map encode := (rfl)

/-- Tests whether a letter in `ℕ ⊕ Σ l, L.Functions l` is the image of a letter in
`(Fin m ⊕ Fin n) ⊕ Σ l, L.Functions l` under `Sum.map encode id`. -/
private def isValidLetter (m n : ℕ) (x : ℕ ⊕ Σ l, L.Functions l) : Bool :=
  match x with
  | Sum.inl v => if v % 2 = 0 then decide (v / 2 < m) else decide (v / 2 < n)
  | Sum.inr _ => true

/-- Tests whether `c` is the code of a term in `L.Term (Fin m ⊕ Fin n)`. -/
protected def isValid (m n c : ℕ) : Bool :=
  match decode₂ (List (ℕ ⊕ Σ l, L.Functions l)) c with
  | some l =>
    l.all (isValidLetter L m n) && decide (encode (l.foldr Term.decodeStep []) = encode [l])
  | none => false

end Definitions

section Correctness

variable {L : Language.{u, v}} [Encodable (Σ l, L.Functions l)]

omit [Encodable (Σ l, L.Functions l)] in
private theorem isValidLetter_eq_true_iff (m n : ℕ) (x : ℕ ⊕ Σ l, L.Functions l) :
    isValidLetter L m n x = true ↔
      x ∈ Set.range (Sum.map (encode : Fin m ⊕ Fin n → ℕ) (id : (Σ l, L.Functions l) → _)) := by
  cases x with
  | inr F =>
    simp only [isValidLetter, Set.mem_range, true_iff]
    exact ⟨Sum.inr F, rfl⟩
  | inl v =>
    simp only [isValidLetter, Set.mem_range, Sum.exists, Sum.map_inl, Sum.map_inr,
      Sum.inl.injEq, reduceCtorEq, exists_false, or_false, encode_inl, encode_inr, encode_fin]
    by_cases h : v % 2 = 0
    · rw [ite_eq_left h, decide_eq_true_eq]
      exact ⟨fun hlt => Or.inl ⟨⟨v / 2, hlt⟩, by dsimp; omega⟩, by
        rintro (⟨i, hi⟩ | ⟨j, hj⟩) <;> omega⟩
    · rw [ite_eq_right h, decide_eq_true_eq]
      exact ⟨fun hlt => Or.inr ⟨⟨v / 2, hlt⟩, by dsimp; omega⟩, by
        rintro (⟨i, hi⟩ | ⟨j, hj⟩) <;> omega⟩

/-- Relabelling a term along `encode : α → ℕ` preserves the code of its list encoding. -/
private theorem encode_listEncode_relabel_encode {α : Type*} [Encodable α] (t : L.Term α) :
    encode (t.relabel (encode : α → ℕ)).listEncode = encode t := by
  rw [← Term.encode_eq_encode_listEncode,
    Term.encode_relabel (g := (encode : α → ℕ)) (fun b => encode_nat (encode b))]

/-- `mkVar` builds the code of a variable term. -/
theorem mkVar_encode {α : Type*} [Encodable α] (a : α) :
    TermCode.mkVar (encode a) = encode (Term.var a : L.Term α) := by
  rw [mkVar_def, Term.encode_var, ← encode_list_map_encode]
  simp

/-- `mkFunc` builds the code of a function application from the symbol code and argument codes. -/
@[simp]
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
@[simp]
theorem tag_encode_var {α : Type*} [Encodable α] (a : α) :
    TermCode.tag (encode (Term.var a : L.Term α)) = 0 := by
  simp [tag_def, Term.encode_var]

/-- `head` recovers the variable code of a coded variable term. -/
@[simp]
theorem head_encode_var {α : Type*} [Encodable α] (a : α) :
    TermCode.head (encode (Term.var a : L.Term α)) = encode a := by
  simp [head_def, Term.encode_var]

/-- `args` returns `[]` on a coded variable term. -/
@[simp]
theorem args_encode_var {α : Type*} [Encodable α] (a : α) :
    TermCode.args L (encode (Term.var a : L.Term α)) = [] := by
  have henc : encode (Term.var a : L.Term α) =
      encode ([Sum.inl (encode a)] : List (ℕ ⊕ Σ l, L.Functions l)) := by
    simpa [Term.relabel, Term.listEncode] using
      (encode_listEncode_relabel_encode (Term.var a : L.Term α)).symm
  rw [args_def, henc, encodek]
  simp

/-- `tag` returns `1` on a coded function application. -/
@[simp]
theorem tag_encode_func {α : Type*} [Encodable α] {l : ℕ} (f : L.Functions l)
    (ts : Fin l → L.Term α) :
    TermCode.tag (encode (Term.func f ts)) = 1 := by
  simp only [tag_def, Term.encode_eq_encode_listEncode, ofNat_encode_list, Term.listEncode,
    List.map_cons, List.head?_cons, Option.getD_some, encode_inr]
  omega

/-- `head` recovers the function-symbol code of a coded function application. -/
@[simp]
theorem head_encode_func {α : Type*} [Encodable α] {l : ℕ} (f : L.Functions l)
    (ts : Fin l → L.Term α) :
    TermCode.head (encode (Term.func f ts)) = encode (⟨l, f⟩ : Σ l, L.Functions l) := by
  simp only [head_def, Term.encode_eq_encode_listEncode, ofNat_encode_list, Term.listEncode,
    List.map_cons, List.head?_cons, Option.getD_some, encode_inr]
  omega

/-- `args` recovers the codes of the argument terms of a coded function application. -/
@[simp]
theorem args_encode_func {α : Type*} [Encodable α] {l : ℕ} (f : L.Functions l)
    (ts : Fin l → L.Term α) :
    TermCode.args L (encode (Term.func f ts)) = List.ofFn fun i => encode (ts i) := by
  let ts' : Fin l → L.Term ℕ := fun i => (ts i).relabel encode
  have henc : encode (Term.func f ts) = encode (Term.func f ts').listEncode := by
    simpa [Term.relabel, ts'] using (encode_listEncode_relabel_encode (Term.func f ts)).symm
  have hdec : Term.listDecode ((List.finRange l).flatMap fun i => (ts' i).listEncode) =
      (List.finRange l).map ts' := by
    simpa [List.flatMap_map, Function.comp_def] using
      Term.listDecode_encode_list ((List.finRange l).map ts')
  rw [args_def, henc, encodek, Option.getD_some, Term.listEncode, List.tail_cons,
    ← Term.map_listEncode_listDecode, hdec, List.map_map, List.map_map, List.ofFn_eq_map]
  congr 1; funext i
  simp only [Function.comp_apply, ts', encode_listEncode_relabel_encode (ts i)]

/-- `TermCode.isValid L m n c` holds exactly when `c` codes a term in `L.Term (Fin m ⊕ Fin n)`. -/
theorem isValid_eq_true_iff (m n c : ℕ) :
    TermCode.isValid L m n c = true ↔ ∃ t : L.Term (Fin m ⊕ Fin n), encode t = c := by
  constructor
  · intro h
    cases hd : decode₂ (List (ℕ ⊕ Σ l, L.Functions l)) c with
    | none => simp [TermCode.isValid, hd] at h
    | some l =>
      have hc : encode l = c := decode₂_eq_some.1 hd
      simp only [TermCode.isValid, hd, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
        isValidLetter_eq_true_iff] at h
      have hmem : l ∈ Set.range (List.map (Sum.map (encode : Fin m ⊕ Fin n → ℕ)
          (id : (Σ l, L.Functions l) → _))) := by
        rw [Set.range_list_map]; exact h.1
      obtain ⟨l₀, rfl⟩ := hmem
      have hparse : (Term.listDecode (l₀.map (Sum.map (encode : Fin m ⊕ Fin n → ℕ) id))).map
          Term.listEncode = [l₀.map (Sum.map encode id)] := by
        rw [Term.map_listEncode_listDecode, encode_injective h.2]
      rw [Term.listDecode_map_sumMap, List.map_map] at hparse
      obtain ⟨t, -, ht⟩ := List.map_eq_singleton_iff.mp hparse
      dsimp only [Function.comp_apply] at ht
      exact ⟨t, by rw [← encode_listEncode_relabel_encode t, ht, hc]⟩
  · rintro ⟨t, rfl⟩
    let l := (t.relabel (encode : Fin m ⊕ Fin n → ℕ)).listEncode
    have hd : decode₂ (List (ℕ ⊕ Σ l, L.Functions l)) (encode t) = some l :=
      decode₂_eq_some.2 (encode_listEncode_relabel_encode t)
    simp only [TermCode.isValid, hd, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      isValidLetter_eq_true_iff]
    refine ⟨?_, by rw [← Term.map_listEncode_listDecode, Term.listDecode_listEncode]; simp [l]⟩
    have hmem : l ∈ Set.range (List.map (Sum.map (encode : Fin m ⊕ Fin n → ℕ)
        (id : (Σ l, L.Functions l) → _))) := ⟨t.listEncode, (Term.listEncode_relabel _ _).symm⟩
    rw [Set.range_list_map] at hmem
    exact hmem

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

private theorem computable₂_decodeStep {α : Type*} [Primcodable α]
    (hfun : Computable (Sigma.fst : (Σ l, L.Functions l) → ℕ)) :
    Computable₂ (Term.decodeStep :
      (α ⊕ Σ i, L.Functions i) → _ → List (List (α ⊕ Σ i, L.Functions i))) := by
  let P := (α ⊕ Σ i, L.Functions i) × List (List (α ⊕ Σ i, L.Functions i))
  have har : Computable fun p : P × (Σ i, L.Functions i) => p.2.1 := hfun.comp Computable.snd
  have hst : Computable fun p : P × (Σ i, L.Functions i) => p.1.2 :=
    Computable.snd.comp Computable.fst
  have hfunc : Computable₂ fun (p : P) (F : Σ i, L.Functions i) =>
      if F.1 ≤ p.2.length then (Sum.inr F :: (p.2.take F.1).flatten) :: p.2.drop F.1 else [] :=
    (Computable.cond
      (Primrec.nat_le.decide.to_comp.comp har (Computable.list_length.comp hst))
      (Computable.list_cons.comp
        (Computable.list_cons.comp (Computable.sumInr.comp Computable.snd)
          (Primrec.list_flatten.to_comp.comp (Primrec.list_take.to_comp.comp har hst)))
        (Primrec.list_drop.to_comp.comp har hst))
      (Computable.const [])).of_eq fun p => by by_cases h : p.2.1 ≤ p.1.2.length <;> simp [h]
  exact (Computable.sumCasesOn Computable.fst
    (Computable.list_cons.comp
      (Computable.list_cons.comp (Computable.sumInl.comp Computable.snd) (Computable.const []))
      (Computable.snd.comp Computable.fst)).to₂
    hfunc).of_eq fun p => by rcases p with ⟨_ | _, _⟩ <;> simp [Term.decodeStep_def]

private theorem computable_foldr_decodeStep {α : Type*} [Primcodable α]
    (hfun : Computable (Sigma.fst : (Σ l, L.Functions l) → ℕ)) :
    Computable fun l : List (α ⊕ Σ i, L.Functions i) => l.foldr Term.decodeStep [] :=
  Computable.list_foldr Computable.id (Computable.const [])
    ((computable₂_decodeStep hfun).comp
      (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)).to₂

/-- `TermCode.args` is computable when function-symbol arity is computable. -/
theorem computable_args (hfun : Computable (Sigma.fst : (Σ l, L.Functions l) → ℕ)) :
    Computable (TermCode.args L) :=
  Computable.list_map
    ((computable_foldr_decodeStep hfun).comp
      (Primrec.list_tail.to_comp.comp
        (Primrec.option_getD.to_comp.comp Primrec.decode.to_comp (Computable.const []))))
    (Computable.encode.comp Computable.snd).to₂

private theorem primrec_isValidLetter :
    Primrec fun p : (ℕ × ℕ) × (ℕ ⊕ Σ l, L.Functions l) => isValidLetter L p.1.1 p.1.2 p.2 := by
  have hv : Primrec fun q : ((ℕ × ℕ) × (ℕ ⊕ Σ l, L.Functions l)) × ℕ => q.2 := Primrec.snd
  have hinl : Primrec fun q : ((ℕ × ℕ) × (ℕ ⊕ Σ l, L.Functions l)) × ℕ =>
      if q.2 % 2 = 0 then decide (q.2 / 2 < q.1.1.1) else decide (q.2 / 2 < q.1.1.2) :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hv (.const 2)) (.const 0))
      (Primrec.nat_lt.decide.comp (Primrec.nat_div.comp hv (.const 2))
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.nat_lt.decide.comp (Primrec.nat_div.comp hv (.const 2))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  exact (Primrec.sumCasesOn Primrec.snd hinl.to₂ (.const true)).of_eq fun ⟨⟨_, _⟩, x⟩ => by
    cases x <;> rfl

/-- `TermCode.isValid` is computable uniformly in `m`, `n`, and `c`. -/
theorem computable_isValid (hfun : Computable (Sigma.fst : (Σ l, L.Functions l) → ℕ)) :
    Computable fun p : ℕ × ℕ × ℕ => TermCode.isValid L p.1 p.2.1 p.2.2 := by
  let P := ℕ × ℕ × ℕ
  let L0 := List (ℕ ⊕ Σ l, L.Functions l)
  have hlet : Computable₂ fun (q : P × L0) (x : ℕ ⊕ Σ l, L.Functions l) =>
      isValidLetter L q.1.1 q.1.2.1 x :=
    (primrec_isValidLetter.to_comp.comp
      (Computable.pair
        (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst))
          (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))))
        Computable.snd)).to₂
  have hall : Computable fun q : P × L0 => q.2.all (isValidLetter L q.1.1 q.1.2.1) :=
    Computable.list_all Computable.snd hlet
  have hparse : Computable fun q : P × L0 =>
      decide (encode (q.2.foldr Term.decodeStep []) = encode [q.2]) :=
    Primrec.eq.decide.to_comp.comp
      (Computable.encode.comp ((computable_foldr_decodeStep hfun).comp Computable.snd))
      (Computable.encode.comp (Computable.list_cons.comp Computable.snd (Computable.const [])))
  have hdec : Computable fun p : P => decode₂ L0 p.2.2 :=
    Primrec.decode₂.to_comp.comp (Computable.snd.comp Computable.snd)
  exact (Computable.option_casesOn hdec (Computable.const false)
    (Primrec.and.to_comp.comp hall hparse).to₂).of_eq fun p => by
    rw [TermCode.isValid]; cases decode₂ L0 p.2.2 <;> rfl

/-- The validity predicate for term codes is computable uniformly in `(m, n, c)`. -/
theorem computablePred_exists_encode_term_uncurry
    (hfun : Computable (Sigma.fst : (Σ l, L.Functions l) → ℕ)) :
    ComputablePred fun p : ℕ × ℕ × ℕ => ∃ t : L.Term (Fin p.1 ⊕ Fin p.2.1), encode t = p.2.2 :=
  ComputablePred.computable_iff.2
    ⟨fun p => TermCode.isValid L p.1 p.2.1 p.2.2,
      computable_isValid hfun,
      funext fun p => propext (isValid_eq_true_iff p.1 p.2.1 p.2.2).symm⟩

/-- The set of codes of terms in `L.Term (Fin m ⊕ Fin n)` is computable. -/
theorem computablePred_exists_encode_term
    (hfun : Computable (Sigma.fst : (Σ l, L.Functions l) → ℕ)) (m n : ℕ) :
    ComputablePred fun c => ∃ t : L.Term (Fin m ⊕ Fin n), encode t = c := by
  obtain ⟨inst, h⟩ := computablePred_exists_encode_term_uncurry hfun
  exact ⟨fun c => inst (m, n, c),
    h.comp (Computable.pair (Computable.const m) (Computable.pair (Computable.const n) .id))⟩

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
        | .var x => mkVar (encode x) = encode t ∧ tag (encode t) = 0 ∧ head (encode t) = encode x ∧
            args (encode t) = []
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
        exact ⟨TermCode.mkVar_encode x, TermCode.tag_encode_var x, TermCode.head_encode_var x,
          TermCode.args_encode_var x⟩
      | func f ts =>
        exact ⟨TermCode.mkFunc_encode f ts, TermCode.tag_encode_func f ts,
          TermCode.head_encode_func f ts, TermCode.args_encode_func f ts⟩⟩

end FirstOrder.Language
