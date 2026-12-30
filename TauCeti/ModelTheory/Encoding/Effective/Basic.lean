/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.Primrec.List
public import Mathlib.ModelTheory.Encoding
public import TauCeti.ModelTheory.Encoding.BoundedFormula
import Mathlib.ModelTheory.Graph
import TauCeti.Logic.Encodable.Basic
import TauCeti.Logic.Equiv.List
import TauCeti.ModelTheory.Encoding.Term
import TauCeti.ModelTheory.Syntax

/-!
# Formula alphabet, `boundedCode`, `boundedDecode`, and formula constructors

Mathlib's list encoding `FirstOrder.Language.BoundedFormula.listEncode` spells bounded formulas
as Polish lists over the alphabet `FirstOrder.Language.FormulaAlphabet`. The natural-number code
`FirstOrder.Language.BoundedFormula.boundedCode` is the code of that list; unlike
`FirstOrder.Language.BoundedFormula.code`, it does not pair the list with the number of bound
positions (the two are related by `code_eq_pair_boundedCode`). Because Mathlib's list decoder
ignores trailing symbols, the exact decoder `FirstOrder.Language.boundedDecode` keeps a decoded
formula only when re-encoding it reproduces the input code.

This file also defines the primitive recursive formula constructors and shallow destructors on
codes (`TauCeti.BoundedFormulaCode.mkEq`, `mkRel`, `tag`, and `args`) that do not depend on the
Polish suffix parser, together with the correctness theorems for `mkBot`, `mkImp`, and `mkAll`
(defined in `TauCeti.ModelTheory.Encoding.BoundedFormula`).

## References

The underlying list encoding of bounded formulas is that of `Mathlib.ModelTheory.Encoding`
(Aaron Anderson).
-/

public section

universe u v w w'

open Encodable Denumerable

namespace FirstOrder.Language

/-- The symbol alphabet of Mathlib's list encoding of `L`-formulas with free variables in `α`: a
term over `α ⊕ Fin k` for some `k`, a relation symbol, or a natural-number tag. -/
abbrev FormulaAlphabet (L : Language.{u, v}) (α : Type w) :=
  (Σ k, L.Term (α ⊕ Fin k)) ⊕ ((Σ l, L.Relations l) ⊕ ℕ)

namespace BoundedFormula

variable {L : Language.{u, v}} {α : Type w} {β : Type w'} {n : ℕ}
variable [Encodable α] [Encodable (Σ l, L.Functions l)] [Encodable (Σ l, L.Relations l)]

/-- The code of an `L`-formula with free variables in `α` and `n` bound positions: the
natural-number code of Mathlib's list encoding `φ.listEncode`. -/
def boundedCode (φ : L.BoundedFormula α n) : ℕ :=
  encode (φ.listEncode : List (L.FormulaAlphabet α))

theorem boundedCode_def (φ : L.BoundedFormula α n) :
    φ.boundedCode = encode (φ.listEncode : List (L.FormulaAlphabet α)) := (rfl)

/-- `φ.code` pairs the number of bound positions with `φ.boundedCode`. -/
theorem code_eq_pair_boundedCode (φ : L.BoundedFormula α n) :
    φ.code = Nat.pair n φ.boundedCode := by
  rw [code_def, encode_prod_val, encode_nat, boundedCode_def]

/-- Bounded formulas, with any number of bound positions, are determined by `boundedCode`. -/
theorem boundedCode_sigma_injective :
    Function.Injective fun φ : Σ n, L.BoundedFormula α n => φ.2.boundedCode :=
  fun _ _ h => listEncode_sigma_injective (encode_injective h)

/-- Bounded formulas with `n` bound positions are determined by `boundedCode`. -/
theorem boundedCode_injective : Function.Injective (boundedCode : L.BoundedFormula α n → ℕ) :=
  fun φ ψ h => by simpa using boundedCode_sigma_injective (a₁ := ⟨n, φ⟩) (a₂ := ⟨n, ψ⟩) h

@[simp]
theorem boundedCode_inj {φ ψ : L.BoundedFormula α n} :
    φ.boundedCode = ψ.boundedCode ↔ φ = ψ :=
  boundedCode_injective.eq_iff

/-- The codes of `⊥` differ for different numbers of bound positions. -/
@[simp]
theorem boundedCode_bot_inj {m n : ℕ} :
    (⊥ : L.BoundedFormula α m).boundedCode = (⊥ : L.BoundedFormula α n).boundedCode ↔ m = n :=
  ⟨fun h => congrArg Sigma.fst (boundedCode_sigma_injective (a₁ := ⟨m, ⊥⟩) (a₂ := ⟨n, ⊥⟩) h),
    fun h => h ▸ rfl⟩

/-- Relabelling free variables of a bounded formula along a map that preserves codes preserves
`boundedCode`. -/
theorem boundedCode_relabel [Encodable β] {g : α → β}
    (hg : ∀ a, encode (g a) = encode a) {k : ℕ} (φ : L.BoundedFormula α k) :
    (φ.relabel (Sum.inl ∘ g : α → β ⊕ Fin 0)).boundedCode = φ.boundedCode := by
  let g' : α → β ⊕ Fin 0 := Sum.inl ∘ g
  have hterm : ∀ {k' : ℕ} (t : L.Term (α ⊕ Fin k')),
      encode (t.relabel (relabelAux g' k')) = encode t :=
    fun t => Term.encode_relabel (fun y => by rcases y with a | i <;> simp [g', relabelAux, hg]) t
  have hcode : ∀ {k' : ℕ} (ψ : L.BoundedFormula α k'),
      (ψ.relabel g').listEncode.map encode = ψ.listEncode.map encode := by
    intro k' ψ
    induction ψ with
    | falsum => simp [BoundedFormula.relabel, mapTermRel, listEncode]
    | equal t₁ t₂ =>
      simp only [BoundedFormula.relabel, mapTermRel, listEncode, List.map_cons, List.map_nil,
        TauCeti.FormulaCode.encode_inl_letter, Nat.zero_add, hterm]
    | rel R ts =>
      simp only [BoundedFormula.relabel, mapTermRel, listEncode, List.cons_append, List.nil_append,
        List.map_cons, List.map_map, Function.comp_def, id_eq,
        TauCeti.FormulaCode.encode_inr_inl_letter, TauCeti.FormulaCode.encode_inr_inr_letter,
        TauCeti.FormulaCode.encode_inl_letter, Nat.zero_add, hterm]
    | imp ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [BoundedFormula.relabel, mapTermRel, listEncode, List.cons_append, List.map_cons,
        List.map_append, TauCeti.FormulaCode.encode_inr_inr_letter]
      simp only [BoundedFormula.relabel] at ih₁ ih₂
      rw [ih₁, ih₂]
    | all ψ ih =>
      simp only [BoundedFormula.relabel, mapTermRel, listEncode, List.map_cons,
        TauCeti.FormulaCode.encode_inr_inr_letter]
      simp only [BoundedFormula.relabel] at ih
      rw [castLE_rfl, ih]
  rw [boundedCode_def, boundedCode_def,
    ← encode_list_map_encode (φ.relabel g').listEncode,
    ← encode_list_map_encode φ.listEncode]
  exact congrArg encode (hcode φ)

end BoundedFormula

namespace Formula

variable {L : Language.{u, v}} {α : Type w} {β : Type w'}
variable [Encodable α] [Encodable β]
variable [Encodable (Σ l, L.Functions l)] [Encodable (Σ l, L.Relations l)]

/-- Relabelling free variables of a formula along a map that preserves codes preserves
`boundedCode`. -/
theorem boundedCode_relabel {g : α → β} (hg : ∀ a, encode (g a) = encode a) (φ : L.Formula α) :
    (Formula.relabel g φ).boundedCode = φ.boundedCode := by
  rw [Formula.relabel]
  exact BoundedFormula.boundedCode_relabel hg φ

end Formula

section BoundedDecode

variable (L : Language.{u, v}) [Encodable (Σ l, L.Functions l)] [Encodable (Σ l, L.Relations l)]

/-- Decoding a natural number as a bounded `L`-formula over `α` with `n` bound positions.
Mathlib's list decoder ignores trailing symbols, so the candidate is kept only if re-encoding it
reproduces `c`; every other number decodes to `none`. -/
def boundedDecode (α : Type w) [Encodable α] (n c : ℕ) : Option (L.BoundedFormula α n) :=
  ((decode c : Option (List (L.FormulaAlphabet α))).bind fun l =>
    (BoundedFormula.encoding.decode l).bind fun φ =>
      if h : φ.1 = n then some (h ▸ φ.2) else none).filter fun φ => φ.boundedCode == c

variable {L} {α : Type w} [Encodable α] {n c : ℕ}

theorem boundedDecode_def (α : Type w) [Encodable α] (n c : ℕ) :
    L.boundedDecode α n c =
      ((decode c : Option (List (L.FormulaAlphabet α))).bind fun l =>
        (BoundedFormula.encoding.decode l).bind fun φ =>
          if h : φ.1 = n then some (h ▸ φ.2) else none).filter fun φ => φ.boundedCode == c :=
  (rfl)

/-- Decoding the code of a formula returns that formula. -/
@[simp]
theorem boundedDecode_boundedCode (φ : L.BoundedFormula α n) :
    L.boundedDecode α n φ.boundedCode = some φ := by
  have h := BoundedFormula.encoding.decode_encode (⟨n, φ⟩ : Σ n, L.BoundedFormula α n)
  simp only [BoundedFormula.encoding_encode, BoundedFormula.encoding_decode] at h
  simp [BoundedFormula.boundedCode_def, boundedDecode_def, h]

/-- `L.boundedDecode α n c` returns `φ` exactly when `c` is the code of `φ`. -/
theorem boundedDecode_eq_some_iff {φ : L.BoundedFormula α n} :
    L.boundedDecode α n c = some φ ↔ φ.boundedCode = c := by
  refine ⟨fun h => ?_, fun h => h ▸ boundedDecode_boundedCode φ⟩
  simp only [boundedDecode_def, Option.filter_eq_some_iff, beq_iff_eq] at h
  exact h.2

/-- `boundedDecode` returns `some _` exactly when `c` is the code of a formula. -/
theorem isSome_boundedDecode_iff :
    (L.boundedDecode α n c).isSome ↔ ∃ φ : L.BoundedFormula α n, φ.boundedCode = c := by
  rw [Option.isSome_iff_exists]
  exact exists_congr fun _ => boundedDecode_eq_some_iff

/-- `boundedDecode` returns `none` exactly when `c` codes no formula. -/
theorem boundedDecode_eq_none_iff :
    L.boundedDecode α n c = none ↔ ∀ φ : L.BoundedFormula α n, φ.boundedCode ≠ c := by
  rw [← Option.not_isSome_iff_eq_none, isSome_boundedDecode_iff, not_exists]

end BoundedDecode

end FirstOrder.Language

/-! ### Primitive recursive formula constructors and shallow destructors -/

namespace TauCeti.BoundedFormulaCode

open FirstOrder Language BoundedFormula

/-- Builds the code of `t₁ = t₂` with `n` bound positions from `(n, encode t₁, encode t₂)`. -/
protected def mkEq (p : ℕ × ℕ × ℕ) : ℕ :=
  encode [2 * Nat.pair p.1 p.2.1, 2 * Nat.pair p.1 p.2.2]

/-- Builds the code of `R(ts)` with `n` bound positions from `(n, encode ⟨l, R⟩, ts.map encode)`. -/
protected def mkRel (p : ℕ × ℕ × List ℕ) : ℕ :=
  encode ((4 * p.2.1 + 1) :: (4 * p.1 + 3) :: p.2.2.map fun t => 2 * Nat.pair p.1 t)

/-- The outermost constructor tag of a coded formula: `0` for `⊥`, `1` for equality, `2` for a
relation atom, `3` for implication, and `4` for universal quantification. -/
protected def tag (c : ℕ) : ℕ :=
  let h := (ofNat (List ℕ) c).head?.getD 0
  if h % 2 = 0 then 1
  else if h % 4 = 1 then 2
  else if h = 3 then 3
  else if h = 7 then 4
  else 0

/-- The term codes of a coded formula: the two sides of an equality, the arguments of a relation
atom, and `[]` for `⊥`, implications, and universal quantifications. On numbers that do not code
a formula the value is junk. -/
protected def args (c : ℕ) : List ℕ :=
  let ls := ofNat (List ℕ) c
  let h := ls.head?.getD 0
  if h % 2 = 0 then [(h / 2).unpair.2, (((ls[1]?).getD 0) / 2).unpair.2]
  else if h % 4 = 1 then ls.tail.tail.map fun z => (z / 2).unpair.2
  else []

theorem mkEq_def (p : ℕ × ℕ × ℕ) :
    BoundedFormulaCode.mkEq p = encode [2 * Nat.pair p.1 p.2.1, 2 * Nat.pair p.1 p.2.2] := (rfl)

theorem mkRel_def (p : ℕ × ℕ × List ℕ) :
    BoundedFormulaCode.mkRel p =
      encode ((4 * p.2.1 + 1) :: (4 * p.1 + 3) :: p.2.2.map fun t => 2 * Nat.pair p.1 t) := (rfl)

theorem tag_def (c : ℕ) :
    BoundedFormulaCode.tag c =
      let h := (ofNat (List ℕ) c).head?.getD 0
      if h % 2 = 0 then 1
      else if h % 4 = 1 then 2
      else if h = 3 then 3
      else if h = 7 then 4
      else 0 := (rfl)

theorem args_def (c : ℕ) :
    BoundedFormulaCode.args c =
      let ls := ofNat (List ℕ) c
      let h := ls.head?.getD 0
      if h % 2 = 0 then [(h / 2).unpair.2, (((ls[1]?).getD 0) / 2).unpair.2]
      else if h % 4 = 1 then ls.tail.tail.map fun z => (z / 2).unpair.2
      else [] := (rfl)

section Correctness

variable {L : Language.{u, v}} [Encodable (Σ l, L.Relations l)]

/-- `mkBot` builds the code of `⊥`. -/
theorem mkBot_eq_boundedCode {α : Type*} [Encodable α] [Encodable (Σ l, L.Functions l)] (n : ℕ) :
    BoundedFormulaCode.mkBot n = (⊥ : L.BoundedFormula α n).boundedCode := by
  have h := congrArg (fun k => k.unpair.2) (BoundedFormula.code_bot (L := L) (α := α) (n := n))
  simpa only [code_eq_pair_boundedCode, Nat.unpair_pair, FormulaCode.unpair_bot_snd] using h.symm

/-- `tag` returns `0` on `⊥`. -/
@[simp]
theorem tag_boundedCode_bot {α : Type*} [Encodable α] [Encodable (Σ l, L.Functions l)] (n : ℕ) :
    BoundedFormulaCode.tag (⊥ : L.BoundedFormula α n).boundedCode = 0 := by
  rw [tag_def, BoundedFormula.boundedCode_def, ofNat_encode_list]
  simp only [BoundedFormula.listEncode, List.map_cons, List.head?_cons, Option.getD_some,
    FormulaCode.encode_inr_inr_letter]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

/-- `args` returns `[]` on `⊥`. -/
@[simp]
theorem args_boundedCode_bot {α : Type*} [Encodable α] [Encodable (Σ l, L.Functions l)] (n : ℕ) :
    BoundedFormulaCode.args (⊥ : L.BoundedFormula α n).boundedCode = [] := by
  rw [args_def, BoundedFormula.boundedCode_def, ofNat_encode_list]
  simp only [BoundedFormula.listEncode, List.map_cons, List.head?_cons, Option.getD_some,
    FormulaCode.encode_inr_inr_letter]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- `mkEq` builds the code of an equality atom. -/
@[simp]
theorem mkEq_eq_boundedCode {α : Type*} [Encodable α] [Encodable (Σ l, L.Functions l)] {n : ℕ}
    (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    BoundedFormulaCode.mkEq (n, encode t₁, encode t₂) = (t₁.bdEqual t₂).boundedCode := by
  rw [mkEq_def, BoundedFormula.boundedCode_def,
    ← encode_list_map_encode (t₁.bdEqual t₂).listEncode]
  simp only [Term.bdEqual, BoundedFormula.listEncode, List.map_cons, List.map_nil,
    FormulaCode.encode_inl_letter]

/-- `tag` returns `1` on an equality atom. -/
@[simp]
theorem tag_boundedCode_bdEqual {α : Type*} [Encodable α] [Encodable (Σ l, L.Functions l)] {n : ℕ}
    (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    BoundedFormulaCode.tag (t₁.bdEqual t₂).boundedCode = 1 := by
  rw [tag_def, BoundedFormula.boundedCode_def, ofNat_encode_list]
  simp only [Term.bdEqual, BoundedFormula.listEncode, List.map_cons, List.head?_cons,
    Option.getD_some, FormulaCode.encode_inl_letter]
  rw [ite_eq_left (by omega)]

/-- `args` recovers the codes of the two terms of an equality atom. -/
@[simp]
theorem args_boundedCode_bdEqual {α : Type*} [Encodable α] [Encodable (Σ l, L.Functions l)] {n : ℕ}
    (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    BoundedFormulaCode.args (t₁.bdEqual t₂).boundedCode = [encode t₁, encode t₂] := by
  rw [args_def, BoundedFormula.boundedCode_def, ofNat_encode_list]
  simp only [Term.bdEqual, BoundedFormula.listEncode, List.map_cons, List.map_nil,
    List.head?_cons, Option.getD_some, List.getElem?_cons_succ, List.getElem?_cons_zero,
    FormulaCode.encode_inl_letter]
  rw [ite_eq_left (by omega)]
  simp only [Nat.mul_div_cancel_left _ (by omega : 0 < 2), Nat.unpair_pair]

/-- `mkRel` builds the code of a relation atom. -/
@[simp]
theorem mkRel_eq_boundedCode {α : Type*} [Encodable α] [Encodable (Σ l, L.Functions l)] {n l : ℕ}
    (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    BoundedFormulaCode.mkRel (n, encode (⟨l, R⟩ : Σ l, L.Relations l),
      List.ofFn fun i => encode (ts i)) = (rel R ts).boundedCode := by
  rw [mkRel_def, BoundedFormula.boundedCode_def, ← encode_list_map_encode (rel R ts).listEncode]
  simp only [BoundedFormula.listEncode, List.cons_append, List.nil_append, List.map_cons,
    List.ofFn_eq_map, List.map_map, Function.comp_def, FormulaCode.encode_inr_inl_letter,
    FormulaCode.encode_inr_inr_letter, FormulaCode.encode_inl_letter]

/-- `tag` returns `2` on a relation atom. -/
@[simp]
theorem tag_boundedCode_rel {α : Type*} [Encodable α] [Encodable (Σ l, L.Functions l)] {n l : ℕ}
    (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    BoundedFormulaCode.tag (rel R ts).boundedCode = 2 := by
  rw [tag_def, BoundedFormula.boundedCode_def, ofNat_encode_list]
  simp only [BoundedFormula.listEncode, List.cons_append, List.nil_append, List.map_cons,
    List.head?_cons, Option.getD_some, FormulaCode.encode_inr_inl_letter]
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]

/-- `args` recovers the term codes of a relation atom. -/
@[simp]
theorem args_boundedCode_rel {α : Type*} [Encodable α] [Encodable (Σ l, L.Functions l)] {n l : ℕ}
    (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    BoundedFormulaCode.args (rel R ts).boundedCode = List.ofFn fun i => encode (ts i) := by
  rw [args_def, BoundedFormula.boundedCode_def, ofNat_encode_list]
  simp only [BoundedFormula.listEncode, List.cons_append, List.nil_append, List.map_cons,
    List.head?_cons, Option.getD_some, List.tail_cons, FormulaCode.encode_inr_inl_letter,
    List.map_map, List.ofFn_eq_map]
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1; funext i
  simp only [Function.comp_apply, FormulaCode.encode_inl_letter,
    Nat.mul_div_cancel_left _ (by omega : 0 < 2), Nat.unpair_pair]

/-- `mkImp` builds the code of an implication. -/
@[simp]
theorem mkImp_eq_boundedCode {α : Type*} [Encodable α] [Encodable (Σ l, L.Functions l)] {n : ℕ}
    (φ₁ φ₂ : L.BoundedFormula α n) :
    BoundedFormulaCode.mkImp φ₁.boundedCode φ₂.boundedCode = (φ₁.imp φ₂).boundedCode := by
  have h := congrArg (fun k => k.unpair.2) (BoundedFormula.code_imp φ₁ φ₂)
  simpa only [code_eq_pair_boundedCode, Nat.unpair_pair, FormulaCode.unpair_imp_snd] using h.symm

/-- `tag` returns `3` on an implication. -/
@[simp]
theorem tag_boundedCode_imp {α : Type*} [Encodable α] [Encodable (Σ l, L.Functions l)] {n : ℕ}
    (φ₁ φ₂ : L.BoundedFormula α n) :
    BoundedFormulaCode.tag (φ₁.imp φ₂).boundedCode = 3 := by
  rw [tag_def, BoundedFormula.boundedCode_def, ofNat_encode_list]
  simp only [BoundedFormula.listEncode, List.cons_append, List.map_cons, List.head?_cons,
    Option.getD_some, FormulaCode.encode_inr_inr_letter]
  decide

/-- `args` returns `[]` on an implication. -/
@[simp]
theorem args_boundedCode_imp {α : Type*} [Encodable α] [Encodable (Σ l, L.Functions l)] {n : ℕ}
    (φ₁ φ₂ : L.BoundedFormula α n) :
    BoundedFormulaCode.args (φ₁.imp φ₂).boundedCode = [] := by
  rw [args_def, BoundedFormula.boundedCode_def, ofNat_encode_list]
  simp only [BoundedFormula.listEncode, List.cons_append, List.map_cons, List.head?_cons,
    Option.getD_some, FormulaCode.encode_inr_inr_letter]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- `mkAll` builds the code of a universally quantified formula. -/
@[simp]
theorem mkAll_eq_boundedCode {α : Type*} [Encodable α] [Encodable (Σ l, L.Functions l)] {n : ℕ}
    (ψ : L.BoundedFormula α (n + 1)) :
    BoundedFormulaCode.mkAll ψ.boundedCode = ψ.all.boundedCode := by
  have h := congrArg (fun k => k.unpair.2) (BoundedFormula.code_all ψ)
  simpa only [code_eq_pair_boundedCode, Nat.unpair_pair, FormulaCode.unpair_all_snd] using h.symm

/-- `tag` returns `4` on a universally quantified formula. -/
@[simp]
theorem tag_boundedCode_all {α : Type*} [Encodable α] [Encodable (Σ l, L.Functions l)] {n : ℕ}
    (ψ : L.BoundedFormula α (n + 1)) :
    BoundedFormulaCode.tag ψ.all.boundedCode = 4 := by
  rw [tag_def, BoundedFormula.boundedCode_def, ofNat_encode_list]
  simp only [BoundedFormula.listEncode, List.map_cons, List.head?_cons, Option.getD_some,
    FormulaCode.encode_inr_inr_letter]
  decide

/-- `args` returns `[]` on a universally quantified formula. -/
@[simp]
theorem args_boundedCode_all {α : Type*} [Encodable α] [Encodable (Σ l, L.Functions l)] {n : ℕ}
    (ψ : L.BoundedFormula α (n + 1)) :
    BoundedFormulaCode.args ψ.all.boundedCode = [] := by
  rw [args_def, BoundedFormula.boundedCode_def, ofNat_encode_list]
  simp only [BoundedFormula.listEncode, List.map_cons, List.head?_cons, Option.getD_some,
    FormulaCode.encode_inr_inr_letter]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

end Correctness

section Primrec

/-- `BoundedFormulaCode.mkEq` is primitive recursive. -/
theorem primrec_mkEq : Primrec BoundedFormulaCode.mkEq :=
  Primrec.encode.comp (Primrec.list_cons.comp
    (Primrec.nat_mul.comp (.const 2)
      (Primrec₂.natPair.comp Primrec.fst (Primrec.fst.comp Primrec.snd)))
    (Primrec.list_cons.comp
      (Primrec.nat_mul.comp (.const 2)
        (Primrec₂.natPair.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))
      (.const [])))

/-- `BoundedFormulaCode.mkRel` is primitive recursive. -/
theorem primrec_mkRel : Primrec BoundedFormulaCode.mkRel :=
  Primrec.encode.comp (Primrec.list_cons.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 4) (Primrec.fst.comp Primrec.snd))
      (.const 1))
    (Primrec.list_cons.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 4) Primrec.fst) (.const 3))
      (Primrec.list_map (Primrec.snd.comp Primrec.snd)
        (Primrec.nat_mul.comp (.const 2)
          (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂)))

/-- `BoundedFormulaCode.tag` is primitive recursive. -/
theorem primrec_tag : Primrec BoundedFormulaCode.tag := by
  have hh : Primrec fun c : ℕ => (ofNat (List ℕ) c).head?.getD 0 :=
    Primrec.option_getD.comp (Primrec.list_head?.comp (Primrec.ofNat (List ℕ))) (.const 0)
  exact Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hh (.const 2)) (.const 0)) (.const 1)
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hh (.const 4)) (.const 1)) (.const 2)
      (Primrec.ite (Primrec.eq.comp hh (.const 3)) (.const 3)
        (Primrec.ite (Primrec.eq.comp hh (.const 7)) (.const 4) (.const 0))))

/-- `BoundedFormulaCode.args` is primitive recursive. -/
theorem primrec_args : Primrec BoundedFormulaCode.args := by
  have hls : Primrec (ofNat (List ℕ)) := Primrec.ofNat (List ℕ)
  have hh : Primrec fun c : ℕ => (ofNat (List ℕ) c).head?.getD 0 :=
    Primrec.option_getD.comp (Primrec.list_head?.comp hls) (.const 0)
  have heq : Primrec fun c : ℕ =>
      [((ofNat (List ℕ) c).head?.getD 0 / 2).unpair.2,
        ((((ofNat (List ℕ) c)[1]?).getD 0) / 2).unpair.2] :=
    Primrec.list_cons.comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.nat_div.comp hh (.const 2))))
      (Primrec.list_cons.comp
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.nat_div.comp
          (Primrec.option_getD.comp (Primrec.list_getElem?.comp hls (.const 1)) (.const 0))
          (.const 2))))
        (.const []))
  have hrel : Primrec fun c : ℕ =>
      (ofNat (List ℕ) c).tail.tail.map fun z => (z / 2).unpair.2 :=
    Primrec.list_map (Primrec.list_tail.comp (Primrec.list_tail.comp hls))
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.nat_div.comp Primrec.snd (.const 2)))).to₂
  exact Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hh (.const 2)) (.const 0)) heq
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hh (.const 4)) (.const 1)) hrel
      (.const []))

end Primrec

end TauCeti.BoundedFormulaCode

/-! ### Checks -/

section Checks

open FirstOrder Language TauCeti

/-- Decoding `⊥` returns `⊥`. -/
example {L : Language.{u, v}} {α : Type w} [Encodable α]
    [Encodable (Σ l, L.Functions l)] [Encodable (Σ l, L.Relations l)] (n : ℕ) :
    L.boundedDecode α n (⊥ : L.BoundedFormula α n).boundedCode = some ⊥ :=
  boundedDecode_boundedCode _

/-- Decoding an implication returns the implication. -/
example {L : Language.{u, v}} {α : Type w} [Encodable α]
    [Encodable (Σ l, L.Functions l)] [Encodable (Σ l, L.Relations l)] {n : ℕ}
    (φ ψ : L.BoundedFormula α n) :
    L.boundedDecode α n (φ.imp ψ).boundedCode = some (φ.imp ψ) :=
  boundedDecode_boundedCode _

/-- Trailing symbols cause `boundedDecode` to return `none`, even though Mathlib's list decoder
reads back the prefix formula. -/
example {L : Language.{u, v}} {α : Type w} [Encodable α]
    [Encodable (Σ l, L.Functions l)] [Encodable (Σ l, L.Relations l)] (n : ℕ) :
    L.boundedDecode α n
      (encode ((⊥ : L.BoundedFormula α n).listEncode ++ [Sum.inr (Sum.inr 0)])) = none := by
  refine boundedDecode_eq_none_iff.2 fun φ hφ => ?_
  rw [BoundedFormula.boundedCode_def] at hφ
  have hlist : φ.listEncode = (⊥ : L.BoundedFormula α n).listEncode ++ [Sum.inr (Sum.inr 0)] :=
    encode_injective hφ
  have hdec := congrArg BoundedFormula.listDecode hlist
  have hrhs : BoundedFormula.listDecode
      ((⊥ : L.BoundedFormula α n).listEncode ++ [Sum.inr (Sum.inr 0)]) =
      [⟨n, (⊥ : L.BoundedFormula α n)⟩] := by
    -- `⊥` is definitionally `BoundedFormula.falsum`.
    change BoundedFormula.listDecode
        ((BoundedFormula.falsum : L.BoundedFormula α n).listEncode ++ [Sum.inr (Sum.inr 0)]) =
      [⟨n, (BoundedFormula.falsum : L.BoundedFormula α n)⟩]
    simp [BoundedFormula.listEncode, BoundedFormula.listDecode]
  rw [show BoundedFormula.listDecode φ.listEncode = [⟨n, φ⟩] from by
    simpa using BoundedFormula.listDecode_encode_list [⟨n, φ⟩], hrhs] at hdec
  have hφbot : φ = ⊥ := eq_of_heq (Sigma.mk.inj (List.singleton_injective hdec)).2
  rw [hφbot] at hlist
  have := congrArg List.length hlist
  simp at this

/-- `x₀ = x₀` has the same `boundedCode` over `Fin 1` and over `Fin 2`. -/
example {L : Language.{u, v}} [Encodable (Σ l, L.Functions l)] [Encodable (Σ l, L.Relations l)] :
    ((Term.var (0 : Fin 1)).equal (Term.var 0) : L.Formula (Fin 1)).boundedCode =
      ((Term.var (0 : Fin 2)).equal (Term.var 0) : L.Formula (Fin 2)).boundedCode := by
  have hrel : Formula.relabel (Fin.castLE (by omega : 1 ≤ 2))
      ((Term.var (0 : Fin 1)).equal (Term.var 0) : L.Formula (Fin 1)) =
      ((Term.var (0 : Fin 2)).equal (Term.var 0) : L.Formula (Fin 2)) := by
    simp [Formula.relabel, BoundedFormula.relabel, BoundedFormula.mapTermRel,
      BoundedFormula.relabelAux, Term.equal, Term.bdEqual, Term.relabel]
  rw [← hrel]
  exact (Formula.boundedCode_relabel (fun i => by simp) _).symm

/-- `⊥` has distinct codes for different numbers of bound positions. -/
example {L : Language.{u, v}} {α : Type w} [Encodable α]
    [Encodable (Σ l, L.Functions l)] [Encodable (Σ l, L.Relations l)] {m n : ℕ} (h : m ≠ n) :
    (⊥ : L.BoundedFormula α m).boundedCode ≠ (⊥ : L.BoundedFormula α n).boundedCode :=
  mt BoundedFormula.boundedCode_bot_inj.1 h

/-- In the graph language, every term in `FormulaAlphabet` is a variable. -/
example {α : Type w} (t : Σ k, Language.graph.Term (α ⊕ Fin k)) :
    ∃ x : α ⊕ Fin t.1, t.2 = Term.var x :=
  t.2.exists_eq_var_of_isRelational

end Checks
