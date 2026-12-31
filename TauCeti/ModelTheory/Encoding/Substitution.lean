/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Encoding.BoundedFormula
public import TauCeti.ModelTheory.Encoding.BoundedTerm
import TauCeti.Computability.Partrec.List
import TauCeti.Data.List.Modify

/-!
# Substitution, relabelling and bound-variable shifting on codes of formulas

Substituting terms for the free variables of a bounded formula (`BoundedFormula.subst`), relabelling
its free variables into free variables and new bound variables (`BoundedFormula.relabel`) and
raising its bound variables (`BoundedFormula.liftAt`) are maps of terms along Mathlib's
`BoundedFormula.mapTermRel`, which keep the relation symbols and raise the number of bound
variables by a constant `d` (`0`, `n` and `n'` respectively). This file shows that such maps act on
codes of formulas (`FirstOrder.Language.BoundedFormula.code`) by explicit functions on natural
numbers, which are primitive recursive, respectively computable, when the map of terms is.

## The action on list encodings

Mathlib's list encoding (`BoundedFormula.listEncode`) spells a formula with `k` bound variables
as letters of three kinds: terms `⟨k', t⟩` with `k'` bound-variable slots, relation symbols, and
natural numbers. A number letter is the number of bound variables of an atomic formula when it
directly follows a relation letter; otherwise `0` marks an implication, `1` a universal
quantifier, and `k' + 2` falsum with `k'` bound variables. A map of terms `ft` raising the number
of bound variables by `d`, from `k'` to `g k' = k' + d`, therefore acts letter by letter: it
replaces each term letter `⟨k', t⟩` by `⟨g k', ft k' t⟩`, keeps the relation letters, the marker
`0` and the marker `1`, and adds `d` to the other number letters. That a number letter directly
follows a relation letter is the only context this action depends on.

## Main definitions

* `TauCeti.FormulaCode.mapTerms`: the letter-by-letter action of a map of term letters raising
  the number of bound variables by `d`, as an operation on codes of formulas.
* `TauCeti.FormulaCode.subst`, `TauCeti.FormulaCode.liftAt`, `TauCeti.FormulaCode.relabel`:
  substitution, raising bound variables and relabelling on codes.

## Main results

* `FirstOrder.Language.BoundedFormula.code_mapTermRel`: the code of a formula mapped along a map of
  terms raising the number of bound variables by `d` is `TauCeti.FormulaCode.mapTerms` applied to
  its code.
* `FirstOrder.Language.BoundedFormula.boundedCode_mapTermRel_of_encode_eq`: a zero-shift map of
  terms preserving term codes preserves `boundedCode`.
* `FirstOrder.Language.BoundedFormula.code_subst`, `code_liftAt`, `code_relabel`, and
  `FirstOrder.Language.Formula.code_relabel`: the codes of substituted, lifted and relabelled
  formulas.
* `TauCeti.FormulaCode.primrec₂_mapTerms`, `TauCeti.FormulaCode.computable₂_mapTerms`: the
  operation on codes is primitive recursive, respectively computable, when the map of term letters
  and the shift are, uniformly in a parameter.
* `TauCeti.FormulaCode.primrec₂_subst`, `TauCeti.FormulaCode.computable₂_subst` (and
  `primrec_subst`, `computable_subst` without parameter): substitution of primitive-recursively,
  respectively computably, given terms is primitive recursive, respectively computable, on codes;
  `TauCeti.FormulaCode.primrec₂_subst_fin` substitutes a finite table of terms, jointly in the
  table and the code.
* `TauCeti.FormulaCode.primrec₂_liftAt`, `TauCeti.FormulaCode.primrec_liftAt`: raising bound
  variables is primitive recursive on codes, jointly in the shift, the threshold and the code.
* `TauCeti.FormulaCode.primrec₂_relabel`, `TauCeti.FormulaCode.computable₂_relabel` (and
  `primrec_relabel`, `computable_relabel` without parameter): relabelling along a
  primitive-recursive, respectively computable, map is primitive recursive, respectively
  computable, on codes.

Other maps of terms along `BoundedFormula.mapTermRel` that keep the language and the relation
symbols and raise the number of bound variables by a constant are handled by
`FirstOrder.Language.BoundedFormula.code_mapTermRel` in the same way; maps that change the
language or the relation symbols, such as `LHom.onBoundedFormula`, are not covered. Mathlib's
`BoundedFormula.realize_subst`, `BoundedFormula.realize_relabel` and
`BoundedFormula.realize_liftAt` give the semantics of the formulas these codes denote.

## Implementation notes

The operations on codes decode the list of letters of a code, act on it and encode the result;
on numbers that do not decode to a list of letters they act on the empty list. They are meaningful
on codes of formulas, where `code_mapTermRel` describes them. The letter-by-letter action is
computed by first flagging each letter that directly follows a relation letter, by a right fold
that does not depend on the map of terms, and then mapping over the flagged letters; so a map of
terms that is only computable gives a computable operation on codes.

## References

The list encoding of formulas is that of `Mathlib.ModelTheory.Encoding`; the operations on bounded
formulas are those of `Mathlib.ModelTheory.Syntax`. The language of groups with coefficients,
whose formulas these codes are meant for, is that of Kharlampovich and Myasnikov,
*Implicit function theorem over free groups*, §2.3.
-/

public section

universe u v w w' w''

open Encodable

namespace FirstOrder.Language.BoundedFormula

variable {L : Language.{u, v}} {α : Type w} {β : Type w'}

/-- Whether a letter of a list encoding of formulas is a relation symbol. -/
private def isRel : (Σ k, L.Term (α ⊕ Fin k)) ⊕ ((Σ n, L.Relations n) ⊕ ℕ) → Bool :=
  Sum.elim (fun _ => false) (Sum.elim (fun _ => true) fun _ => false)

/-- Flags each letter of a list encoding of formulas by whether it directly follows a relation
letter. -/
private def flagAfterRel (l : List ((Σ k, L.Term (α ⊕ Fin k)) ⊕ ((Σ n, L.Relations n) ⊕ ℕ))) :
    List (((Σ k, L.Term (α ⊕ Fin k)) ⊕ ((Σ n, L.Relations n) ⊕ ℕ)) × Bool) :=
  l.foldr (fun x s => (x, false) :: cond (isRel x) (s.modifyHead fun p => (p.1, true)) s) []

/-- The action of a map `T` of term letters raising the number of bound variables by `d` on a
flagged letter: term letters are mapped by `T`, relation letters kept, and a number letter is
raised by `d` when it follows a relation letter or is at least `2`. -/
private def mapLetter (T : (Σ k, L.Term (α ⊕ Fin k)) → Σ k, L.Term (β ⊕ Fin k)) (d : ℕ)
    (p : ((Σ k, L.Term (α ⊕ Fin k)) ⊕ ((Σ n, L.Relations n) ⊕ ℕ)) × Bool) :
    (Σ k, L.Term (β ⊕ Fin k)) ⊕ ((Σ n, L.Relations n) ⊕ ℕ) :=
  Sum.map T (Sum.map id fun k => if p.2 = true ∨ 2 ≤ k then k + d else k) p.1

/-- The action on list encodings of formulas of a map `T` of term letters raising the number of
bound variables by `d`: term letters are mapped by `T`, relation letters and the markers `0` of
implication and `1` of universal quantification are kept, and the other number letters (the
numbers of bound variables of atomic formulas, which directly follow their relation letters, and
the letters `k + 2` of falsum) are raised by `d`. On the list encoding of a formula it is the
action of `BoundedFormula.mapTermRel` (`listEncode_mapTermRel`). -/
private def mapListEncode (T : (Σ k, L.Term (α ⊕ Fin k)) → Σ k, L.Term (β ⊕ Fin k)) (d : ℕ)
    (l : List ((Σ k, L.Term (α ⊕ Fin k)) ⊕ ((Σ n, L.Relations n) ⊕ ℕ))) :
    List ((Σ k, L.Term (β ⊕ Fin k)) ⊕ ((Σ n, L.Relations n) ⊕ ℕ)) :=
  (flagAfterRel l).map (mapLetter T d)

/-! ### The action on list encodings -/

private theorem flagAfterRel_cons
    (x : (Σ k, L.Term (α ⊕ Fin k)) ⊕ ((Σ n, L.Relations n) ⊕ ℕ)) (l) :
    flagAfterRel (x :: l) = (x, false) ::
      cond (isRel x) ((flagAfterRel l).modifyHead fun p => (p.1, true)) (flagAfterRel l) :=
  List.foldr_cons

private theorem length_flagAfterRel
    (l : List ((Σ k, L.Term (α ⊕ Fin k)) ⊕ ((Σ n, L.Relations n) ⊕ ℕ))) :
    (flagAfterRel l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [flagAfterRel_cons]
    cases isRel x <;> simp [ih]

/-- Flagging commutes with concatenation when the first list does not end with a relation
letter. -/
private theorem flagAfterRel_append
    {l₁ : List ((Σ k, L.Term (α ⊕ Fin k)) ⊕ ((Σ n, L.Relations n) ⊕ ℕ))}
    (h : ∀ x ∈ l₁.getLast?, isRel x = false) (l₂) :
    flagAfterRel (l₁ ++ l₂) = flagAfterRel l₁ ++ flagAfterRel l₂ := by
  induction l₁ with
  | nil => rfl
  | cons x l₁ ih =>
    rw [List.cons_append, flagAfterRel_cons, flagAfterRel_cons]
    rcases l₁ with _ | ⟨y, l₁⟩
    · simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq, forall_eq'] at h
      simp [h, flagAfterRel]
    · rw [ih fun z hz => h z (by simpa [List.getLast?_cons_cons] using hz)]
      have hne : flagAfterRel (y :: l₁) ≠ [] := by
        rw [← List.length_pos_iff, length_flagAfterRel]; simp
      cases isRel x
      · rfl
      · simp [List.modifyHead_append_of_ne_nil _ hne]

/-- The action on a letter that is neither a relation letter nor preceded by one. -/
private theorem mapListEncode_cons (T : (Σ k, L.Term (α ⊕ Fin k)) → Σ k, L.Term (β ⊕ Fin k))
    (d : ℕ) {x : (Σ k, L.Term (α ⊕ Fin k)) ⊕ ((Σ n, L.Relations n) ⊕ ℕ)} (hx : isRel x = false)
    (l) : mapListEncode T d (x :: l) = mapLetter T d (x, false) :: mapListEncode T d l := by
  simp [mapListEncode, flagAfterRel_cons, hx]

/-- The action on a relation letter followed by a number letter. -/
private theorem mapListEncode_rel (T : (Σ k, L.Term (α ⊕ Fin k)) → Σ k, L.Term (β ⊕ Fin k))
    (d : ℕ) (R : Σ n, L.Relations n) (k : ℕ) (l) :
    mapListEncode T d (Sum.inr (Sum.inl R) :: Sum.inr (Sum.inr k) :: l) =
      Sum.inr (Sum.inl R) :: Sum.inr (Sum.inr (k + d)) :: mapListEncode T d l := by
  simp [mapListEncode, flagAfterRel_cons, isRel, mapLetter]

private theorem mapListEncode_append (T : (Σ k, L.Term (α ⊕ Fin k)) → Σ k, L.Term (β ⊕ Fin k))
    (d : ℕ) {l₁ : List ((Σ k, L.Term (α ⊕ Fin k)) ⊕ ((Σ n, L.Relations n) ⊕ ℕ))}
    (h : ∀ x ∈ l₁.getLast?, isRel x = false) (l₂) :
    mapListEncode T d (l₁ ++ l₂) = mapListEncode T d l₁ ++ mapListEncode T d l₂ := by
  simp [mapListEncode, flagAfterRel_append h]

/-- The action on a list of term letters. -/
private theorem mapListEncode_map_inl (T : (Σ k, L.Term (α ⊕ Fin k)) → Σ k, L.Term (β ⊕ Fin k))
    (d : ℕ) {γ : Type*} (f : γ → Σ k, L.Term (α ⊕ Fin k)) (l : List γ) :
    mapListEncode (L := L) T d (l.map fun i => Sum.inl (f i)) =
      l.map fun i => Sum.inl (T (f i)) := by
  induction l with
  | nil => rfl
  | cons t l ih => rw [List.map_cons, mapListEncode_cons T d rfl, ih]; rfl

/-- The list encoding of a formula does not end with a relation letter. -/
private theorem isRel_getLast?_listEncode {n : ℕ} (φ : L.BoundedFormula α n) :
    ∀ x ∈ φ.listEncode.getLast?, isRel x = false := by
  induction φ with
  | falsum => simp [listEncode, isRel]
  | equal => simp [listEncode, isRel]
  | @rel _ l R ts =>
    intro x hx
    cases l with
    | zero =>
      simp only [listEncode, List.finRange_zero, List.map_nil, List.append_nil,
        List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
      subst hx
      rfl
    | succ l =>
      rw [listEncode, List.getLast?_append_of_ne_nil _ (by simp)] at hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_of_getLast? hx)
      rfl
  | imp _ φ₂ _ ih₂ =>
    rw [listEncode, List.getLast?_append_of_ne_nil _ (listEncode_ne_nil φ₂)]
    exact ih₂
  | all φ ih =>
    rw [listEncode, ← List.singleton_append,
      List.getLast?_append_of_ne_nil _ (listEncode_ne_nil φ)]
    exact ih

/-- A map of terms `ft` raising the number of bound variables by `d` and keeping the relation
symbols acts on list encodings letter by letter, by `mapListEncode` with the map
`⟨k, t⟩ ↦ ⟨g k, ft k t⟩` of term letters. -/
private theorem listEncode_mapTermRel {g : ℕ → ℕ} (d : ℕ) (hg : ∀ k, g k = k + d)
    (ft : ∀ k, L.Term (α ⊕ Fin k) → L.Term (β ⊕ Fin (g k)))
    (h : ∀ k, L.BoundedFormula β (g (k + 1)) → L.BoundedFormula β (g k + 1))
    (hh : ∀ k ψ, (h k ψ).listEncode = ψ.listEncode) {n : ℕ} (φ : L.BoundedFormula α n) :
    (φ.mapTermRel ft (fun _ => id) h).listEncode =
      mapListEncode (fun t => ⟨g t.1, ft t.1 t.2⟩) d φ.listEncode := by
  induction φ with
  | falsum =>
    simp [mapTermRel, listEncode, mapListEncode, flagAfterRel, mapLetter, isRel, hg]
    omega
  | equal t₁ t₂ =>
    simp [mapTermRel, listEncode, mapListEncode, flagAfterRel, mapLetter, isRel]
  | rel R ts =>
    simp only [mapTermRel, listEncode, id, List.cons_append, List.nil_append]
    rw [mapListEncode_rel, mapListEncode_map_inl, ← hg]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [mapTermRel, listEncode, List.cons_append]
    rw [mapListEncode_cons _ _ (x := Sum.inr (Sum.inr 0)) rfl,
      mapListEncode_append _ _ (isRel_getLast?_listEncode φ₁), ih₁, ih₂]
    simp [mapLetter]
  | all φ ih =>
    simp only [mapTermRel, listEncode]
    rw [hh, ih, mapListEncode_cons _ _ (x := Sum.inr (Sum.inr 1)) rfl]
    simp [mapLetter]

end FirstOrder.Language.BoundedFormula

namespace TauCeti.FormulaCode

open FirstOrder Language BoundedFormula

variable {L : Language.{u, v}} {α : Type w} {β : Type w'}

section Encodable

variable [Encodable α] [Encodable β] [Encodable (Σ i, L.Functions i)]
  [Encodable (Σ i, L.Relations i)]

/-- The operation on codes of formulas of a map `T` of term letters raising the number of bound
variables by `d`. It raises the number of bound variables recorded in the code by `d`, and acts on
the decoded list of letters (empty when the number codes no list of letters) letter by letter:
term letters are mapped by `T`, relation letters and the markers `0` and `1` are kept, and the
other number letters are raised by `d`. On the code of a formula it is the action of
`BoundedFormula.mapTermRel` (`BoundedFormula.code_mapTermRel`). -/
def mapTerms (T : (Σ k, L.Term (α ⊕ Fin k)) → Σ k, L.Term (β ⊕ Fin k)) (d c : ℕ) : ℕ :=
  Nat.pair (c.unpair.1 + d) (encode (mapListEncode T d
    ((decode (α := List ((Σ k, L.Term (α ⊕ Fin k)) ⊕ ((Σ n, L.Relations n) ⊕ ℕ)))
      c.unpair.2).getD [])))

private theorem mapTerms_def (T : (Σ k, L.Term (α ⊕ Fin k)) → Σ k, L.Term (β ⊕ Fin k)) (d c : ℕ) :
    mapTerms T d c = Nat.pair (c.unpair.1 + d) (encode (mapListEncode T d
      ((decode (α := List ((Σ k, L.Term (α ⊕ Fin k)) ⊕ ((Σ n, L.Relations n) ⊕ ℕ)))
        c.unpair.2).getD []))) :=
  (rfl)

/-- Substitution on codes of formulas: from the code of `φ`, the code of `φ.subst f`. -/
protected def subst (f : α → L.Term β) : ℕ → ℕ :=
  mapTerms (fun t => ⟨t.1, t.2.subst (Sum.elim (Term.relabel Sum.inl ∘ f) (var ∘ Sum.inr))⟩) 0

theorem subst_def (f : α → L.Term β) :
    FormulaCode.subst f = mapTerms
      (fun t => ⟨t.1, t.2.subst (Sum.elim (Term.relabel Sum.inl ∘ f) (var ∘ Sum.inr))⟩) 0 :=
  (rfl)

variable (L α) in
/-- Raising bound variables on codes of formulas over `L` with free variables `α`: from the code
of `φ`, the code of `φ.liftAt n' m`, whose bound variables `≥ m` are raised by `n'`. -/
protected def liftAt (n' m : ℕ) : ℕ → ℕ :=
  mapTerms (fun t : Σ k, L.Term (α ⊕ Fin k) => ⟨t.1 + n', t.2.liftAt n' m⟩) n'

theorem liftAt_def (n' m : ℕ) :
    FormulaCode.liftAt L α n' m =
      mapTerms (fun t : Σ k, L.Term (α ⊕ Fin k) => ⟨t.1 + n', t.2.liftAt n' m⟩) n' :=
  (rfl)

variable (L) in
/-- Relabelling on codes of formulas over `L`: from the code of `φ`, the code of `φ.relabel g`,
whose free variables are relabelled along `g` into free variables and `n` new bound variables. -/
protected def relabel {n : ℕ} (g : α → β ⊕ Fin n) : ℕ → ℕ :=
  mapTerms (fun t : Σ k, L.Term (α ⊕ Fin k) => ⟨n + t.1, t.2.relabel (relabelAux g t.1)⟩) n

theorem relabel_def {n : ℕ} (g : α → β ⊕ Fin n) :
    FormulaCode.relabel L g = mapTerms
      (fun t : Σ k, L.Term (α ⊕ Fin k) => ⟨n + t.1, t.2.relabel (relabelAux g t.1)⟩) n :=
  (rfl)

@[simp]
theorem unpair_mapTerms_fst (T : (Σ k, L.Term (α ⊕ Fin k)) → Σ k, L.Term (β ⊕ Fin k)) (d c : ℕ) :
    (mapTerms T d c).unpair.1 = c.unpair.1 + d := by
  simp [mapTerms_def]

@[simp]
theorem unpair_subst_fst (f : α → L.Term β) (c : ℕ) :
    (FormulaCode.subst f c).unpair.1 = c.unpair.1 := by
  simp [subst_def]

@[simp]
theorem unpair_liftAt_fst (n' m c : ℕ) :
    (FormulaCode.liftAt L α n' m c).unpair.1 = c.unpair.1 + n' := by
  simp [liftAt_def]

@[simp]
theorem unpair_relabel_fst {n : ℕ} (g : α → β ⊕ Fin n) (c : ℕ) :
    (FormulaCode.relabel L g c).unpair.1 = c.unpair.1 + n := by
  simp [relabel_def]

end Encodable

/-! ### Primitive recursive and computable operations on codes -/

section Primcodable

variable [Primcodable α] [Primcodable β] [Primcodable (Σ i, L.Functions i)]
  [Primcodable (Σ i, L.Relations i)] [L.PrimrecFunctionArity]

private theorem primrec_isRel :
    Primrec (isRel : (Σ k, L.Term (α ⊕ Fin k)) ⊕ ((Σ n, L.Relations n) ⊕ ℕ) → Bool) :=
  Primrec.sumCasesOn .id (.const false)
    (Primrec.sumCasesOn .snd (.const true) (.const false)).to₂

private theorem primrec_flagAfterRel :
    Primrec (flagAfterRel :
      List ((Σ k, L.Term (α ⊕ Fin k)) ⊕ ((Σ n, L.Relations n) ⊕ ℕ)) → List _) :=
  Primrec.list_foldr .id (.const [])
    (Primrec.list_cons.comp (Primrec.pair (Primrec.fst.comp .snd) (.const false))
      (Primrec.cond (primrec_isRel.comp (Primrec.fst.comp .snd))
        ((Primrec.list_modifyHead (Primrec.pair .fst (.const true))).comp
          (Primrec.snd.comp .snd)) (Primrec.snd.comp .snd))).to₂

/-- The number letters of a flagged letter, raised by `d` when flagged or at least `2`. -/
private theorem primrec₂_raise :
    Primrec₂ fun (p : ℕ × Bool) (k : ℕ) => if p.2 = true ∨ 2 ≤ k then k + p.1 else k :=
  Primrec.ite (PrimrecPred.or (Primrec.eq.comp (Primrec.snd.comp .fst) (.const true))
      (Primrec.nat_le.comp (.const 2) .snd))
    (Primrec.nat_add.comp .snd (Primrec.fst.comp .fst)) .snd

/-- Decoding the list of letters of a code, with the empty list on numbers that are not codes of
lists of letters. -/
private theorem primrec_decode_letters :
    Primrec fun c : ℕ => (decode
      (α := List ((Σ k, L.Term (α ⊕ Fin k)) ⊕ ((Σ n, L.Relations n) ⊕ ℕ))) c.unpair.2).getD [] :=
  Primrec.option_getD.comp (Primrec.decode.comp (Primrec.snd.comp Primrec.unpair)) (.const [])

/-- The operation of a map of term letters on codes of formulas is primitive recursive when the
map and the shift are, uniformly in a parameter. -/
theorem primrec₂_mapTerms {γ : Type w''} [Primcodable γ]
    {T : γ → (Σ k, L.Term (α ⊕ Fin k)) → Σ k, L.Term (β ⊕ Fin k)} {d : γ → ℕ}
    (hT : Primrec₂ T) (hd : Primrec d) :
    Primrec₂ fun c => mapTerms (T c) (d c) := by
  have hletter : Primrec fun q : γ ×
      (((Σ k, L.Term (α ⊕ Fin k)) ⊕ ((Σ n, L.Relations n) ⊕ ℕ)) × Bool) =>
      mapLetter (T q.1) (d q.1) q.2 :=
    (Primrec.sumCasesOn (Primrec.fst.comp .snd)
      (Primrec.sumInl.comp (hT.comp (Primrec.fst.comp .fst) .snd)).to₂
      (Primrec.sumInr.comp (Primrec.sumCasesOn .snd (Primrec.sumInl.comp .snd).to₂
        (Primrec.sumInr.comp (primrec₂_raise.comp
          (Primrec.pair (hd.comp (Primrec.fst.comp (Primrec.fst.comp .fst)))
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp .fst)))) .snd)).to₂)).to₂).of_eq
      fun q => by rcases q with ⟨c, x | x | k, b⟩ <;> rfl
  exact (Primrec₂.natPair.comp
    (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.unpair.comp .snd)) (hd.comp .fst))
    (Primrec.encode.comp (Primrec.list_map (primrec_flagAfterRel.comp
      (primrec_decode_letters.comp .snd))
      (hletter.comp (Primrec.pair (Primrec.fst.comp .fst) .snd)).to₂))).of_eq
    fun _ => rfl

/-- The operation of a map of term letters on codes of formulas is computable when the map and the
shift are, uniformly in a parameter. -/
theorem computable₂_mapTerms {γ : Type w''} [Primcodable γ]
    {T : γ → (Σ k, L.Term (α ⊕ Fin k)) → Σ k, L.Term (β ⊕ Fin k)} {d : γ → ℕ}
    (hT : Computable₂ T) (hd : Computable d) :
    Computable₂ fun c => mapTerms (T c) (d c) := by
  have hletter : Computable fun q : γ ×
      (((Σ k, L.Term (α ⊕ Fin k)) ⊕ ((Σ n, L.Relations n) ⊕ ℕ)) × Bool) =>
      mapLetter (T q.1) (d q.1) q.2 :=
    (Computable.sumCasesOn (Computable.fst.comp .snd)
      (Computable.sumInl.comp (hT.comp (Computable.fst.comp .fst) .snd)).to₂
      (Computable.sumInr.comp (Computable.sumCasesOn .snd (Computable.sumInl.comp .snd).to₂
        (Computable.sumInr.comp (primrec₂_raise.to_comp.comp
          (Computable.pair (hd.comp (Computable.fst.comp (Computable.fst.comp .fst)))
            (Computable.snd.comp (Computable.snd.comp (Computable.fst.comp .fst))))
          .snd)).to₂)).to₂).of_eq
      fun q => by rcases q with ⟨c, x | x | k, b⟩ <;> rfl
  exact (Primrec₂.natPair.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Computable.fst.comp (Computable.unpair.comp .snd))
      (hd.comp .fst))
    (Computable.encode.comp (Computable.list_map (primrec_flagAfterRel.to_comp.comp
      (primrec_decode_letters.to_comp.comp .snd))
      (hletter.comp (Computable.pair (Computable.fst.comp .fst) .snd)).to₂))).of_eq
    fun _ => rfl

/-- Substitution on codes of formulas is primitive recursive, uniformly in a parameter on which
the substituted terms depend primitive recursively. -/
theorem primrec₂_subst {γ : Type w''} [Primcodable γ] {f : γ → α → L.Term β} (hf : Primrec₂ f) :
    Primrec₂ fun c => FormulaCode.subst (f c) :=
  primrec₂_mapTerms (Term.primrec₂_subst_sigma hf) (.const 0)

/-- Substitution on codes of formulas is computable, uniformly in a parameter on which the
substituted terms depend computably. -/
theorem computable₂_subst {γ : Type w''} [Primcodable γ] {f : γ → α → L.Term β}
    (hf : Computable₂ f) : Computable₂ fun c => FormulaCode.subst (f c) :=
  computable₂_mapTerms (Term.computable₂_subst_sigma hf) (.const 0)

/-- Substitution of primitive-recursively given terms is primitive recursive on codes of
formulas. -/
theorem primrec_subst {f : α → L.Term β} (hf : Primrec f) : Primrec (FormulaCode.subst f) :=
  (primrec₂_subst (f := fun _ : Unit => f) (hf.comp .snd).to₂).comp (.const ()) .id

/-- Substitution of computably given terms is computable on codes of formulas. -/
theorem computable_subst {f : α → L.Term β} (hf : Computable f) :
    Computable (FormulaCode.subst f) :=
  (computable₂_subst (f := fun _ : Unit => f) (hf.comp .snd).to₂).comp (.const ()) .id

/-- Substitution of a finite table of terms for the free variables `Fin n` is primitive recursive
on codes of formulas, jointly in the table and the code. -/
theorem primrec₂_subst_fin {n : ℕ} :
    Primrec₂ fun (f : Fin n → L.Term β) => FormulaCode.subst f :=
  primrec₂_subst (f := fun f : Fin n → L.Term β => f) Primrec.fin_app

variable (L α) in
/-- Raising bound variables is primitive recursive on codes of formulas, jointly in the shift
`n'`, the threshold `m` and the code. -/
theorem primrec₂_liftAt :
    Primrec₂ fun (p : ℕ × ℕ) => FormulaCode.liftAt L α p.1 p.2 :=
  primrec₂_mapTerms Term.primrec₂_liftAt_sigma .fst

variable (L α) in
/-- Raising bound variables `≥ m` by `n'` is primitive recursive on codes of formulas. -/
theorem primrec_liftAt (n' m : ℕ) : Primrec (FormulaCode.liftAt L α n' m) :=
  (primrec₂_liftAt L α).comp (.const (n', m)) .id

/-- Relabelling on codes of formulas is primitive recursive, uniformly in a parameter on which the
relabelling depends primitive recursively. -/
theorem primrec₂_relabel {γ : Type w''} [Primcodable γ] {n : ℕ} {g : γ → α → β ⊕ Fin n}
    (hg : Primrec₂ g) : Primrec₂ fun c => FormulaCode.relabel L (g c) :=
  primrec₂_mapTerms (Term.primrec₂_relabel_relabelAux_sigma hg) (.const n)

/-- Relabelling on codes of formulas is computable, uniformly in a parameter on which the
relabelling depends computably. -/
theorem computable₂_relabel {γ : Type w''} [Primcodable γ] {n : ℕ} {g : γ → α → β ⊕ Fin n}
    (hg : Computable₂ g) : Computable₂ fun c => FormulaCode.relabel L (g c) :=
  computable₂_mapTerms (Term.computable₂_relabel_relabelAux_sigma hg) (.const n)

/-- Relabelling along a primitive recursive map is primitive recursive on codes of formulas. -/
theorem primrec_relabel {n : ℕ} {g : α → β ⊕ Fin n} (hg : Primrec g) :
    Primrec (FormulaCode.relabel L g) :=
  (primrec₂_relabel (g := fun _ : Unit => g) (hg.comp .snd).to₂).comp (.const ()) .id

/-- Relabelling along a computable map is computable on codes of formulas. -/
theorem computable_relabel {n : ℕ} {g : α → β ⊕ Fin n} (hg : Computable g) :
    Computable (FormulaCode.relabel L g) :=
  (computable₂_relabel (g := fun _ : Unit => g) (hg.comp .snd).to₂).comp (.const ()) .id

end Primcodable

end TauCeti.FormulaCode

namespace FirstOrder.Language.BoundedFormula

open TauCeti

variable {L : Language.{u, v}} {α : Type w} {β : Type w'}
variable [Encodable α] [Encodable β] [Encodable (Σ i, L.Functions i)]
  [Encodable (Σ i, L.Relations i)]

/-- The code of a formula mapped along a map of terms `ft` raising the number of bound variables by
`d` and keeping the relation symbols is the operation `FormulaCode.mapTerms` of the map of term
letters `⟨k, t⟩ ↦ ⟨g k, ft k t⟩` applied to the code of the formula. -/
theorem code_mapTermRel {g : ℕ → ℕ} (d : ℕ) (hg : ∀ k, g k = k + d)
    (ft : ∀ k, L.Term (α ⊕ Fin k) → L.Term (β ⊕ Fin (g k)))
    (h : ∀ k, L.BoundedFormula β (g (k + 1)) → L.BoundedFormula β (g k + 1))
    (hh : ∀ k ψ, (h k ψ).listEncode = ψ.listEncode) {n : ℕ} (φ : L.BoundedFormula α n) :
    (φ.mapTermRel ft (fun _ => id) h).code =
      FormulaCode.mapTerms (fun t => ⟨g t.1, ft t.1 t.2⟩) d φ.code := by
  simp [FormulaCode.mapTerms_def, listEncode_mapTermRel d hg ft h hh, code_def, hg]

/-- Mapping the terms of a bounded formula along a zero-shift map that preserves the codes of
terms and keeps relation symbols and list encodings under `h` preserves `boundedCode`. -/
theorem boundedCode_mapTermRel_of_encode_eq {g : ℕ → ℕ} (hg : ∀ k, g k = k)
    (ft : ∀ k, L.Term (α ⊕ Fin k) → L.Term (β ⊕ Fin (g k)))
    (h : ∀ k, L.BoundedFormula β (g (k + 1)) → L.BoundedFormula β (g k + 1))
    (hh : ∀ k ψ, (h k ψ).listEncode = ψ.listEncode)
    (hft : ∀ k (t : L.Term (α ⊕ Fin k)), encode (ft k t) = encode t)
    {n : ℕ} (φ : L.BoundedFormula α n) :
    (φ.mapTermRel ft (fun _ => id) h).boundedCode = φ.boundedCode := by
  have h1 := listEncode_mapTermRel 0 (fun k => by rw [hg k, Nat.add_zero]) ft h hh φ
  have h2 : φ.listEncode = mapListEncode (fun t => ⟨t.1, t.2⟩) 0 φ.listEncode := by
    simpa [mapTermRel_id_id_id] using
      listEncode_mapTermRel (g := id) 0 (fun _ => rfl) (fun _ => id) (fun _ => id)
        (fun _ _ => rfl) φ
  rw [boundedCode_def, boundedCode_def, h1]
  conv_rhs => rw [h2]
  rw [mapListEncode, mapListEncode,
    ← encode_list_map_encode ((flagAfterRel φ.listEncode).map
      (mapLetter (fun t => ⟨g t.1, ft t.1 t.2⟩) 0)),
    ← encode_list_map_encode ((flagAfterRel φ.listEncode).map
      (mapLetter (fun t => ⟨t.1, t.2⟩) 0)),
    List.map_map, List.map_map]
  refine congrArg encode (List.map_congr_left fun p _ => ?_)
  rcases p with ⟨⟨k, t⟩ | R | k, b⟩
  · simp [mapLetter, hg k, hft k t]
  · simp [mapLetter]
  · simp [mapLetter]

/-- The code of a substituted formula. -/
theorem code_subst {n : ℕ} (φ : L.BoundedFormula α n) (f : α → L.Term β) :
    (φ.subst f).code = FormulaCode.subst f φ.code :=
  code_mapTermRel (g := id) 0 (fun _ => rfl) _ (fun _ => id) (fun _ _ => rfl) φ

/-- The code of a formula whose bound variables `≥ m` are raised by `n'`. -/
theorem code_liftAt {n : ℕ} (n' m : ℕ) (φ : L.BoundedFormula α n) :
    (φ.liftAt n' m).code = FormulaCode.liftAt L α n' m φ.code :=
  code_mapTermRel (g := (· + n')) n' (fun _ => rfl) _ _
    (fun _ ψ => listEncode_castLE_of_eq (by omega) ψ) φ

/-- The code of a formula whose free variables are relabelled along `g` into free variables and
`n` new bound variables. -/
theorem code_relabel {n k : ℕ} (g : α → β ⊕ Fin n) (φ : L.BoundedFormula α k) :
    (φ.relabel g).code = FormulaCode.relabel L g φ.code :=
  code_mapTermRel (g := (n + ·)) n (fun _ => Nat.add_comm _ _) _ _
    (fun _ ψ => listEncode_castLE_of_eq (by omega) ψ) φ

end FirstOrder.Language.BoundedFormula

namespace FirstOrder.Language.Formula

open TauCeti

variable {L : Language.{u, v}} {α : Type w} {β : Type w'}
variable [Encodable α] [Encodable β] [Encodable (Σ i, L.Functions i)]
  [Encodable (Σ i, L.Relations i)]

/-- The code of a formula whose free variables are renamed along `g`. -/
theorem code_relabel (g : α → β) (φ : L.Formula α) :
    (φ.relabel g).code = FormulaCode.relabel L (Sum.inl ∘ g : α → β ⊕ Fin 0) φ.code :=
  BoundedFormula.code_relabel _ φ

end FirstOrder.Language.Formula
