/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Primrec.Basic
public import TauCeti.Logic.Encodable.Basic
public import TauCeti.ModelTheory.Encoding.Term

/-!
# Primitive-recursive codes of terms with bound-variable slots

Mathlib's list encoding of bounded formulas (`FirstOrder.Language.BoundedFormula.listEncode`)
spells the terms of a formula as letters `⟨k, t⟩` of the dependent-pair type
`Σ k, L.Term (α ⊕ Fin k)`: a number `k` of bound-variable slots together with a term over the
free variables `α` and the slots `Fin k`. These letters are coded by Mathlib's `Encodable`
instances for dependent pairs and for terms. This file shows that this encoding is primitive
recursive, uniformly in the number of slots, and that the operations which substitution,
relabelling and shifting of bound variables perform on the terms of a formula are primitive
recursive on these letters.

## Main results

* `FirstOrder.Language.Term.encode_sigma`: the code of `⟨k, t⟩` is the code of the pair of `k`
  and the term `t` with its slots read as natural numbers.
* `FirstOrder.Language.Term.instPrimcodableSigma`: the `Primcodable` structure on
  `Σ k, L.Term (α ⊕ Fin k)`; its encoding and decoding functions are those of Mathlib's
  `Encodable` instance for dependent pairs, only the proof that they are primitive recursive is
  new.
* `FirstOrder.Language.Term.primrec_sigma_iff`, `FirstOrder.Language.Term.computable_sigma_iff`:
  a function into terms with slots is primitive recursive, respectively computable, exactly when
  its number of slots and its term with slots read as numbers are. Forming `⟨k, t⟩`
  (`FirstOrder.Language.Term.primrec_sigma_mk`) and its two projections
  (`FirstOrder.Language.Term.primrec_sigma_fst`,
  `FirstOrder.Language.Term.primrec_relabel_sigma_val`) are primitive recursive.
* `FirstOrder.Language.Term.primrec₂_liftAt_sigma`,
  `FirstOrder.Language.Term.primrec₂_relabel_castLE_sigma`,
  `FirstOrder.Language.Term.primrec₂_relabel_relabelAux_sigma`,
  `FirstOrder.Language.Term.primrec₂_subst_sigma`: shifting slots (`Term.liftAt`), enlarging the
  number of slots (as in `BoundedFormula.castLE`), relabelling free variables into free variables
  and new slots (as in `BoundedFormula.relabel`) and substituting terms for free variables (as in
  `BoundedFormula.subst`) are primitive recursive.
* `FirstOrder.Language.Term.computable₂_relabel_relabelAux_sigma`,
  `FirstOrder.Language.Term.computable₂_subst_sigma`: relabelling free variables into free
  variables and new slots along a computable map, and substituting computably given terms for free
  variables, are computable.

## Implementation notes

A slot `i : Fin k` has the same code as the number `i`, so reading slots as numbers
(`Term.relabel (Sum.map id Fin.val)`) embeds `Σ k, L.Term (α ⊕ Fin k)` into
`ℕ × L.Term (α ⊕ ℕ)` without changing codes; its image consists of the pairs `(k, s)` all of
whose slot letters are below `k`. Primitive recursiveness is reduced along this embedding to
`FirstOrder.Language.Term.instPrimcodable` with variables `α ⊕ ℕ`; the identities
`FirstOrder.Language.Term.relabel_val_liftAt`, `FirstOrder.Language.Term.relabel_val_relabelAux`
and `FirstOrder.Language.Term.relabel_sumMap_subst` describe the operations on the image.

## References

The encoding of terms and formulas is that of `Mathlib.ModelTheory.Encoding`; the operations on
bounded formulas are those of `Mathlib.ModelTheory.Syntax`. The language of groups with
coefficients, whose formulas these letters are meant to code, is that of Kharlampovich and
Myasnikov, *Implicit function theorem over free groups*, §2.3.
-/

public section

universe u v w

namespace FirstOrder.Language.Term

open Encodable

variable {L : Language.{u, v}} {α : Type w}

/-! ### Codes of terms with bound-variable slots -/

section Encodable

variable [Encodable α] [Encodable (Σ i, L.Functions i)]

/-- The code of a term with bound-variable slots is the code of the pair of its number of slots
and of the term with its slots read as natural numbers. -/
theorem encode_sigma (t : Σ k, L.Term (α ⊕ Fin k)) :
    encode t = encode (t.1, t.2.relabel (Sum.map id Fin.val)) := by
  obtain ⟨k, t⟩ := t
  -- A slot `i : Fin k` is coded by its value, so reading slots as numbers keeps all codes.
  rw [encode_sigma_val, encode_prod_val, encode_relabel fun x => by rcases x with a | i <;> simp]

/-- The test that every slot letter of a letter of a term over `α ⊕ ℕ` is below `k`. -/
private def slotLT (k : ℕ) : (α ⊕ ℕ) ⊕ (Σ i, L.Functions i) → Bool :=
  Sum.elim (Sum.elim (fun _ => true) fun i => decide (i < k)) fun _ => true

/-- Decoding a list of letters of terms with `k` slots and reading the slots as numbers is
decoding a list of letters of terms over `α ⊕ ℕ` and keeping it when its slot letters are below
`k`. -/
private theorem map_decode_list_letters (k n : ℕ) :
    (decode (α := List ((α ⊕ Fin k) ⊕ Σ i, L.Functions i)) n).map
        (List.map (Sum.map (Sum.map id Fin.val) id)) =
      (decode (α := List ((α ⊕ ℕ) ⊕ Σ i, L.Functions i)) n).filter
        fun l => l.all (slotLT k) :=
  map_listMap_decode (map_sumMap_decode (map_sumMap_decode
    (fun n => by cases decode (α := α) n <;> rfl) (map_val_decode_fin k))
    (fun n => by cases decode (α := Σ i, L.Functions i) n <;> rfl)) n

/-- Decoding a term with `k` slots and reading its slots as numbers is reading the first term
from the decoded list of letters over `α ⊕ ℕ`, when its slot letters are below `k`. -/
private theorem map_relabel_decode (k n : ℕ) :
    (decode (α := L.Term (α ⊕ Fin k)) n).map (relabel (Sum.map id Fin.val)) =
      ((decode (α := List ((α ⊕ ℕ) ⊕ Σ i, L.Functions i)) n).filter
        fun l => l.all (slotLT k)).bind fun l => (listDecode l).head? := by
  rw [decode_eq_decode_bind_listDecode, Option.map_bind, ← map_decode_list_letters,
    Option.bind_map]
  congr 1
  funext l
  simp only [Function.comp_apply, listDecode_map_sumMap, List.head?_map]

/-- The code of the decoded term with bound-variable slots, computed from terms over
`α ⊕ ℕ`. -/
private theorem encode_decode_sigma (c : ℕ) :
    encode (decode (α := Σ k, L.Term (α ⊕ Fin k)) c) =
      encode ((((decode (α := List ((α ⊕ ℕ) ⊕ Σ i, L.Functions i)) c.unpair.2).filter
        fun l => l.all (slotLT c.unpair.1)).bind fun l => (listDecode l).head?).map
          (Prod.mk c.unpair.1)) := by
  rw [← map_relabel_decode, decode_sigma_val, decode_nat, Option.bind_some]
  cases decode (α := L.Term (α ⊕ Fin c.unpair.1)) c.unpair.2 with
  | none => simp
  | some t => simpa using encode_sigma ⟨_, t⟩

end Encodable

/-! ### Primitive recursive and computable maps of terms with slots -/

section Primcodable

variable [Primcodable α] [Primcodable (Σ i, L.Functions i)]

private theorem primrec₂_slotLT :
    Primrec₂ (slotLT : ℕ → (α ⊕ ℕ) ⊕ (Σ i, L.Functions i) → Bool) :=
  .sumElim (.sumElim (.const true) Primrec.nat_lt.decide.swap) (.const true)

variable [L.PrimrecFunctionArity]

private theorem primrec_encode_decode_sigma :
    Primrec fun c : ℕ => encode (decode (α := Σ k, L.Term (α ⊕ Fin k)) c) := by
  have hR : PrimrecRel fun (x : (α ⊕ ℕ) ⊕ Σ i, L.Functions i) (k : ℕ) => slotLT k x = true :=
    Primrec.eq.comp (primrec₂_slotLT.comp .snd .fst) (.const true)
  have hall : Primrec₂ fun (k : ℕ) (l : List ((α ⊕ ℕ) ⊕ Σ i, L.Functions i)) =>
      l.all (slotLT k) :=
    (hR.forall_mem_list.decide.comp .snd .fst).of_eq fun _ => List.all_eq.symm
  have hfilter : Primrec fun c : ℕ =>
      (decode (α := List ((α ⊕ ℕ) ⊕ Σ i, L.Functions i)) c.unpair.2).filter
        fun l => l.all (slotLT c.unpair.1) :=
    (Primrec.option_bind (Primrec.decode.comp (Primrec.snd.comp Primrec.unpair))
      (Primrec.cond (hall.comp (Primrec.fst.comp (Primrec.unpair.comp .fst)) .snd)
        (Primrec.option_some.comp .snd) (.const none)).to₂).of_eq fun c => by
      cases decode (α := List ((α ⊕ ℕ) ⊕ Σ i, L.Functions i)) c.unpair.2 with
      | none => rfl
      | some l => simp only [Option.bind_some, Option.filter, Bool.cond_eq_ite]
  exact (Primrec.encode.comp (Primrec.option_map (Primrec.option_bind hfilter
    (Primrec.list_head?.comp (primrec_listDecode.comp .snd)).to₂)
    (Primrec.pair (Primrec.fst.comp (Primrec.unpair.comp .fst)) .snd).to₂)).of_eq
    fun c => (encode_decode_sigma c).symm

/-- Mathlib's encoding of terms with a varying number of bound-variable slots is primitive
recursive: the encoding and decoding functions of Mathlib's `Encodable` instance for dependent
pairs of terms form a `Primcodable` structure. -/
instance instPrimcodableSigma : Primcodable (Σ k, L.Term (α ⊕ Fin k)) :=
  { (inferInstance : Encodable (Σ k, L.Term (α ⊕ Fin k))) with
    prim := by exact Primrec.nat_iff.1 primrec_encode_decode_sigma }

/-- The primitive encoding of terms with bound-variable slots is Mathlib's encoding of dependent
pairs of terms. -/
theorem toEncodable_instPrimcodableSigma :
    (Primcodable.toEncodable : Encodable (Σ k, L.Term (α ⊕ Fin k))) = Sigma.encodable :=
  (rfl)

/-- A function into terms with bound-variable slots is primitive recursive exactly when its
number of slots and its term with slots read as natural numbers are. -/
theorem primrec_sigma_iff {β : Type*} [Primcodable β] {f : β → Σ k, L.Term (α ⊕ Fin k)} :
    Primrec f ↔ Primrec fun b => ((f b).1, (f b).2.relabel (Sum.map id Fin.val)) :=
  ⟨fun h => Primrec.encode_iff.1 <| (Primrec.encode.comp h).of_eq fun b => encode_sigma (f b),
    fun h => Primrec.encode_iff.1 <|
      (Primrec.encode.comp h).of_eq fun b => (encode_sigma (f b)).symm⟩

/-- A function into terms with bound-variable slots is computable exactly when its number of
slots and its term with slots read as natural numbers are. -/
theorem computable_sigma_iff {β : Type*} [Primcodable β] {f : β → Σ k, L.Term (α ⊕ Fin k)} :
    Computable f ↔ Computable fun b => ((f b).1, (f b).2.relabel (Sum.map id Fin.val)) :=
  ⟨fun h => Computable.encode_iff.1 <| (Computable.encode.comp h).of_eq fun b => encode_sigma (f b),
    fun h => Computable.encode_iff.1 <|
      (Computable.encode.comp h).of_eq fun b => (encode_sigma (f b)).symm⟩

/-- Forming the term with `k` bound-variable slots from a term over `α ⊕ Fin k` is primitive
recursive. -/
theorem primrec_sigma_mk (k : ℕ) :
    Primrec fun t : L.Term (α ⊕ Fin k) => (⟨k, t⟩ : Σ n, L.Term (α ⊕ Fin n)) :=
  primrec_sigma_iff.2 <| (Primrec.const k).pair (primrec_relabel (.sumMap .id .fin_val))

/-- The number of bound-variable slots is primitive recursive. -/
theorem primrec_sigma_fst : Primrec (Sigma.fst : (Σ k, L.Term (α ⊕ Fin k)) → ℕ) :=
  Primrec.fst.comp (primrec_sigma_iff.1 .id)

/-- Reading the bound-variable slots of a term as natural numbers is primitive recursive. -/
theorem primrec_relabel_sigma_val :
    Primrec fun t : Σ k, L.Term (α ⊕ Fin k) => t.2.relabel (Sum.map id Fin.val) :=
  Primrec.snd.comp (primrec_sigma_iff.1 .id)

/-- Raising the bound-variable slots `≥ m` by `n'` (`Term.liftAt n' m`) is primitive recursive,
jointly in `(n', m)` and the term. -/
theorem primrec₂_liftAt_sigma :
    Primrec₂ fun (p : ℕ × ℕ) (t : Σ k, L.Term (α ⊕ Fin k)) =>
      (⟨t.1 + p.1, t.2.liftAt p.1 p.2⟩ : Σ k, L.Term (α ⊕ Fin k)) := by
  have hlift : Primrec₂ fun (p : ℕ × ℕ) (x : α ⊕ ℕ) =>
      Sum.map id (fun i => if i < p.2 then i else i + p.1) x :=
    (Primrec₂.sumElim (Primrec.sumInl.comp .snd).to₂ (Primrec.sumInr.comp (Primrec.ite
      (Primrec.nat_lt.comp .snd (Primrec.snd.comp .fst)) .snd
      (Primrec.nat_add.comp .snd (Primrec.fst.comp .fst)))).to₂).of_eq
      fun _ x => by rcases x with a | i <;> simp
  refine primrec_sigma_iff.2 <| (Primrec.pair
    (Primrec.nat_add.comp (primrec_sigma_fst.comp .snd) (Primrec.fst.comp .fst))
    ((primrec₂_relabel hlift).comp .fst (primrec_relabel_sigma_val.comp .snd))).of_eq
    fun p => ?_
  rw [relabel_val_liftAt]

/-- Enlarging the number of bound-variable slots of a term to `n` along `Fin.castLE` is primitive
recursive, jointly in `n` and the term; terms with more than `n` slots are left unchanged. This is
what `BoundedFormula.castLE` does to the terms of a formula, with `n + r` in place of `n` for a
term under `r` quantifiers. -/
theorem primrec₂_relabel_castLE_sigma :
    Primrec₂ fun (n : ℕ) (t : Σ k, L.Term (α ⊕ Fin k)) =>
      (if h : t.1 ≤ n then ⟨n, t.2.relabel (Sum.map id (Fin.castLE h))⟩ else t :
        Σ k, L.Term (α ⊕ Fin k)) := by
  -- Enlarging the number of slots keeps the term with slots read as numbers.
  refine primrec_sigma_iff.2 <| (Primrec.pair
    (Primrec.nat_max.comp .fst (primrec_sigma_fst.comp .snd))
    (primrec_relabel_sigma_val.comp .snd)).of_eq fun p => ?_
  obtain ⟨n, k, t⟩ := p
  dsimp only
  by_cases h : k ≤ n
  · rw [dite_eq_left h]
    simp [h, show Fin.val ∘ Fin.castLE h = Fin.val from funext (Fin.val_castLE h)]
  · rw [dite_eq_right h]
    simp [Nat.le_of_not_le h]

/-- Relabelling the free variables of a term into free variables and `n` new bound-variable
slots, as `BoundedFormula.relabel` does on the terms of a formula, is primitive recursive,
uniformly in a parameter on which the relabelling depends primitive recursively. -/
theorem primrec₂_relabel_relabelAux_sigma {γ β : Type*} [Primcodable γ] [Primcodable β] {n : ℕ}
    {g : γ → α → β ⊕ Fin n} (hg : Primrec₂ g) :
    Primrec₂ fun c (t : Σ k, L.Term (α ⊕ Fin k)) =>
      (⟨n + t.1, t.2.relabel (BoundedFormula.relabelAux (g c) t.1)⟩ :
        Σ k, L.Term (β ⊕ Fin k)) := by
  have hmap : Primrec₂ fun (c : γ) (x : α ⊕ ℕ) =>
      Sum.elim (Sum.map id Fin.val ∘ g c) (fun j => Sum.inr (n + j)) x :=
    .sumElim ((Primrec.sumMap .id .fin_val).comp₂ hg)
      (Primrec.sumInr.comp (Primrec.nat_add.comp (.const n) .snd)).to₂
  refine primrec_sigma_iff.2 <| (Primrec.pair
    (Primrec.nat_add.comp (.const n) (primrec_sigma_fst.comp .snd))
    ((primrec₂_relabel hmap).comp .fst (primrec_relabel_sigma_val.comp .snd))).of_eq
    fun p => ?_
  rw [relabel_val_relabelAux]

/-- Relabelling the free variables of a term into free variables and `n` new bound-variable
slots, as `BoundedFormula.relabel` does on the terms of a formula, is computable, uniformly in a
parameter on which the relabelling depends computably. -/
theorem computable₂_relabel_relabelAux_sigma {γ β : Type*} [Primcodable γ] [Primcodable β]
    {n : ℕ} {g : γ → α → β ⊕ Fin n} (hg : Computable₂ g) :
    Computable₂ fun c (t : Σ k, L.Term (α ⊕ Fin k)) =>
      (⟨n + t.1, t.2.relabel (BoundedFormula.relabelAux (g c) t.1)⟩ :
        Σ k, L.Term (β ⊕ Fin k)) := by
  have hmap : Computable₂ fun (c : γ) (x : α ⊕ ℕ) =>
      Sum.elim (Sum.map id Fin.val ∘ g c) (fun j => Sum.inr (n + j)) x :=
    Computable.sumCasesOn .snd
      ((Primrec.sumMap .id .fin_val).to_comp.comp (hg.comp (Computable.fst.comp .fst) .snd)).to₂
      (Primrec.sumInr.comp (Primrec.nat_add.comp (.const n) .snd)).to_comp.to₂
  refine computable_sigma_iff.2 <| (Computable.pair
    (Primrec.nat_add.comp (.const n) (primrec_sigma_fst.comp .snd)).to_comp
    ((computable₂_relabel hmap).comp .fst (primrec_relabel_sigma_val.to_comp.comp .snd))).of_eq
    fun p => ?_
  rw [relabel_val_relabelAux]

/-- Substituting terms for the free variables of a term with bound-variable slots, as
`BoundedFormula.subst` does on the terms of a formula, is primitive recursive, uniformly in a
parameter on which the substituted terms depend primitive recursively. -/
theorem primrec₂_subst_sigma {γ β : Type*} [Primcodable γ] [Primcodable β]
    {f : γ → α → L.Term β} (hf : Primrec₂ f) :
    Primrec₂ fun c (t : Σ k, L.Term (α ⊕ Fin k)) =>
      (⟨t.1, t.2.subst (Sum.elim (Term.relabel Sum.inl ∘ f c) (var ∘ Sum.inr))⟩ :
        Σ k, L.Term (β ⊕ Fin k)) := by
  have hσ : Primrec₂ fun (c : γ) (x : α ⊕ ℕ) =>
      Sum.elim (Term.relabel Sum.inl ∘ f c) (var ∘ Sum.inr) x :=
    .sumElim ((primrec_relabel (β := β ⊕ ℕ) .sumInl).comp₂ hf)
      (primrec_var.comp (Primrec.sumInr.comp .snd)).to₂
  refine primrec_sigma_iff.2 <| (Primrec.pair (primrec_sigma_fst.comp .snd)
    ((primrec₂_subst hσ).comp .fst (primrec_relabel_sigma_val.comp .snd))).of_eq fun p => ?_
  rw [relabel_sumMap_subst]

/-- Substituting terms for the free variables of a term with bound-variable slots, as
`BoundedFormula.subst` does on the terms of a formula, is computable, uniformly in a parameter on
which the substituted terms depend computably. -/
theorem computable₂_subst_sigma {γ β : Type*} [Primcodable γ] [Primcodable β]
    {f : γ → α → L.Term β} (hf : Computable₂ f) :
    Computable₂ fun c (t : Σ k, L.Term (α ⊕ Fin k)) =>
      (⟨t.1, t.2.subst (Sum.elim (Term.relabel Sum.inl ∘ f c) (var ∘ Sum.inr))⟩ :
        Σ k, L.Term (β ⊕ Fin k)) := by
  have hσ : Computable₂ fun (c : γ) (x : α ⊕ ℕ) =>
      Sum.elim (Term.relabel Sum.inl ∘ f c) (var ∘ Sum.inr) x :=
    Computable.sumCasesOn .snd
      ((primrec_relabel (β := β ⊕ ℕ) .sumInl).to_comp.comp
        (hf.comp (Computable.fst.comp .fst) .snd)).to₂
      (primrec_var.to_comp.comp (Computable.sumInr.comp .snd)).to₂
  refine computable_sigma_iff.2 <| (Computable.pair (primrec_sigma_fst.to_comp.comp .snd)
    ((computable₂_subst hσ).comp .fst (primrec_relabel_sigma_val.to_comp.comp .snd))).of_eq
    fun p => ?_
  rw [relabel_sumMap_subst]

end Primcodable

end FirstOrder.Language.Term
