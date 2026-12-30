/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.SetTheory.Descriptive.Tree.Operations
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One

/-!
# Computable tree codes

A **tree code** is a natural number `e` indexing a total `{0, 1}`-valued partial recursive function
`Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code e)` whose `1`-level set on encoded
lists of natural numbers forms a nonempty descriptive tree on `ℕ`. `Nat.treeOf e` is the coded
tree when `e` is a tree code and `⊥` otherwise.

## Main definitions

* `Nat.treeSet e`: the set of finite sequences of natural numbers accepted by program `e`.
* `Nat.IsTreeCode e`: `e` codes a total `{0, 1}`-valued characteristic function of a nonempty
  descriptive tree on `ℕ`.
* `Nat.treeOf e`: the coded descriptive tree on `ℕ` (and `⊥` off `IsTreeCode`).
* `Nat.subAtCode e s`: primitive-recursive code transformation computing the shifted program
  `t ↦ φ_e(s ++ t)`. When `e` is a tree code, `treeOf (subAtCode e s) = subAt (treeOf e) s`, and
  `subAtCode e s` is a tree code iff `s ∈ treeOf e`.
* `Nat.prodCode e₁ e₂`: primitive-recursive code transformation computing the synchronous product
  of two programs, transported from `ℕ × ℕ` to `ℕ` along `Nat.pairEquiv`. When `e₁` and `e₂` are
  tree codes, it produces a tree code of the paired synchronous product.
* `Nat.sumCode d`: primitive-recursive code transformation computing the countable sum of the trees
  whose codes are produced by program `d`. When `d` is total and outputs a tree code on every
  input, `sumCode d` is a tree code of that sum.

## Main results

* `Nat.IsTreeCode.computablePred_mem_treeOf`: every coded tree has computable membership.
* `Nat.isPi_two_isTreeCode`: `IsTreeCode` is `Π⁰₂`.
* `Nat.exists_isTreeCode_of_computablePred`: every nonempty computable descriptive tree on `ℕ`
  has a tree code.
* `Nat.isTreeCode_encode_const_one`, `Nat.treeOf_encode_const_one`,
  `Nat.not_isWellFounded_treeOf_encode_const_one`: the constant-`1` program is a tree code of
  the full tree, which is ill-founded.
* `Nat.isTreeCode_subAtCode_iff`, `Nat.treeOf_subAtCode`: for a tree code `e`,
  `subAtCode e s` is a tree code iff `s ∈ treeOf e`; after applying `treeOf`, it equals
  `subAt (treeOf e) s` for every `s` (defaulting to `⊥` when `s ∉ treeOf e`).
* `Nat.isTreeCode_prodCode`, `Nat.treeOf_prodCode`,
  `Nat.isWellFounded_treeOf_prodCode_iff`: for tree codes `e₁` and `e₂`, `prodCode e₁ e₂` is a
  tree code of the paired synchronous product.
* `Nat.isTreeCode_sumCode`, `Nat.treeOf_sumCode`,
  `Nat.isWellFounded_treeOf_sumCode_iff`: when `d` is total and outputs a tree code on every input,
  `sumCode d` is a tree code of the countable sum, which is well-founded iff every summand is.
-/

public section

open Encodable Denumerable TauCeti

namespace Nat

/-! ### Core definitions and basic API -/

/-- The set of finite sequences of natural numbers accepted (with output `1`) by the `e`-th
partial recursive function. -/
def treeSet (e : ℕ) : Set (List ℕ) :=
  {s | 1 ∈ (ofNat Partrec.Code e).eval (encode s)}

/-- Membership in `treeSet e`. -/
@[simp]
theorem mem_treeSet {e : ℕ} {s : List ℕ} :
    s ∈ e.treeSet ↔ 1 ∈ (ofNat Partrec.Code e).eval (encode s) :=
  Iff.rfl

/-- `e` is a tree code when the `e`-th partial recursive function is total and `{0, 1}`-valued,
accepts the empty sequence `[]`, and its accepted set is closed under taking prefixes. -/
def IsTreeCode (e : ℕ) : Prop :=
  (∀ n, ∃ v ∈ (ofNat Partrec.Code e).eval n, v ≤ 1) ∧
    [] ∈ e.treeSet ∧
    ∀ ⦃x : List ℕ⦄ ⦃a : ℕ⦄, x ++ [a] ∈ e.treeSet → x ∈ e.treeSet

/-- Unfolding lemma for `IsTreeCode`. -/
theorem isTreeCode_iff {e : ℕ} :
    e.IsTreeCode ↔
      (∀ n, ∃ v ∈ (ofNat Partrec.Code e).eval n, v ≤ 1) ∧
        [] ∈ e.treeSet ∧
        ∀ ⦃x : List ℕ⦄ ⦃a : ℕ⦄, x ++ [a] ∈ e.treeSet → x ∈ e.treeSet :=
  Iff.rfl

/-- A tree code denotes a total function. -/
theorem IsTreeCode.dom {e : ℕ} (he : e.IsTreeCode) (n : ℕ) :
    ((ofNat Partrec.Code e).eval n).Dom :=
  let ⟨v, hv, _⟩ := he.1 n
  Part.dom_iff_mem.2 ⟨v, hv⟩

/-- Every output of a tree code is at most `1`. -/
theorem IsTreeCode.le_one {e n v : ℕ} (he : e.IsTreeCode)
    (hv : v ∈ (ofNat Partrec.Code e).eval n) : v ≤ 1 := by
  obtain ⟨w, hw, hle⟩ := he.1 n
  rwa [Part.mem_unique hv hw]

/-- A tree code accepts the empty sequence. -/
theorem IsTreeCode.nil_mem_treeSet {e : ℕ} (he : e.IsTreeCode) : [] ∈ e.treeSet :=
  he.2.1

/-- The set accepted by a tree code is closed under removing the last entry. -/
theorem IsTreeCode.mem_treeSet_of_append_singleton {e : ℕ} (he : e.IsTreeCode)
    {x : List ℕ} {a : ℕ} (h : x ++ [a] ∈ e.treeSet) : x ∈ e.treeSet :=
  he.2.2 h

open scoped Classical in
/-- The descriptive tree on `ℕ` coded by `e`, defaulting to `⊥` when `e` is not a tree code. -/
noncomputable def treeOf (e : ℕ) : Descriptive.tree ℕ :=
  if h : e.IsTreeCode then ⟨e.treeSet, h.2.2⟩ else ⊥

/-- Off `IsTreeCode`, `treeOf` returns the empty tree `⊥`. -/
@[simp]
theorem treeOf_of_not_isTreeCode {e : ℕ} (he : ¬ e.IsTreeCode) : e.treeOf = ⊥ := by
  simp [treeOf, he]

/-- Membership in `treeOf e`. -/
theorem mem_treeOf_iff {e : ℕ} {s : List ℕ} :
    s ∈ e.treeOf ↔ e.IsTreeCode ∧ s ∈ e.treeSet := by
  by_cases he : e.IsTreeCode
  · rw [treeOf, dite_eq_left he]
    exact ⟨fun h => ⟨he, h⟩, fun h => h.2⟩
  · rw [treeOf, dite_eq_right he]
    simp [he]

/-- For a tree code `e`, membership in `treeOf e` coincides with membership in `treeSet e`. -/
theorem mem_treeOf_of_isTreeCode {e : ℕ} (he : e.IsTreeCode) {s : List ℕ} :
    s ∈ e.treeOf ↔ s ∈ e.treeSet := by
  rw [treeOf, dite_eq_left he]
  rfl

/-- The root `[]` lies in `treeOf e` iff `e` is a tree code. -/
@[simp]
theorem nil_mem_treeOf_iff {e : ℕ} : [] ∈ e.treeOf ↔ e.IsTreeCode := by
  rw [mem_treeOf_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, h.nil_mem_treeSet⟩⟩

/-- On a tree code, output `1` characterizes membership in `treeOf e`. -/
theorem IsTreeCode.eval_eq_one_iff {e : ℕ} (he : e.IsTreeCode) {s : List ℕ} :
    (ofNat Partrec.Code e).eval (encode s) = Part.some 1 ↔ s ∈ e.treeOf := by
  rw [mem_treeOf_of_isTreeCode he, mem_treeSet, Part.eq_some_iff]

/-- On a tree code, output `0` characterizes non-membership in `treeOf e`. -/
theorem IsTreeCode.eval_eq_zero_iff {e : ℕ} (he : e.IsTreeCode) {s : List ℕ} :
    (ofNat Partrec.Code e).eval (encode s) = Part.some 0 ↔ s ∉ e.treeOf := by
  rw [mem_treeOf_of_isTreeCode he, mem_treeSet, Part.eq_some_iff]
  constructor
  · intro h0 h1
    exact absurd (Part.mem_unique h0 h1) (by decide)
  · intro hnot
    obtain ⟨v, hv, hle⟩ := he.1 (encode s)
    match v, hle with
    | 0, _ => exact hv
    | 1, _ => exact absurd hv hnot

/-! ### Computable trees and the full-tree code -/

/-- The tree coded by a tree code has computable membership. -/
theorem IsTreeCode.computablePred_mem_treeOf {e : ℕ} (he : e.IsTreeCode) :
    ComputablePred (· ∈ e.treeOf) := by
  have heval : _root_.Partrec fun s : List ℕ => (ofNat Partrec.Code e).eval (encode s) :=
    Partrec.Code.eval_part.comp (Computable.const _) Computable.encode
  have hcomp : Computable fun s : List ℕ =>
      ((ofNat Partrec.Code e).eval (encode s)).get (he.dom (encode s)) :=
    heval.of_eq_tot fun s => Part.get_mem (he.dom (encode s))
  refine (_root_.Primrec.eq.decide.to_comp.comp hcomp (Computable.const 1)).computablePred.of_eq
    fun s => ?_
  simp only [Part.get_eq_iff_mem, ← mem_treeSet, ← mem_treeOf_of_isTreeCode he]

/-- Every nonempty computable descriptive tree on `ℕ` has a tree code. -/
theorem exists_isTreeCode_of_computablePred {T : Descriptive.tree ℕ} (hne : [] ∈ T)
    (hT : ComputablePred (· ∈ T)) : ∃ e : ℕ, e.IsTreeCode ∧ e.treeOf = T := by
  classical
  let f : ℕ → ℕ := fun n => if ofNat (List ℕ) n ∈ T then 1 else 0
  have hf : Computable f :=
    ComputablePred.ite (Computable.const 1) (Computable.const 0)
      (hT.decide.comp (Computable.ofNat (List ℕ))).computablePred
  obtain ⟨c, hc⟩ := Partrec.Code.exists_code.1 (_root_.Partrec.nat_iff.1 hf.partrec)
  have hmem (s : List ℕ) : s ∈ (encode c).treeSet ↔ s ∈ T := by
    have hev := congrFun hc (encode s)
    simp only [mem_treeSet, ofNat_encode, hev, PFun.coe_val, f, Part.mem_some_iff]
    by_cases h : s ∈ T <;> simp [h]
  have hcode : (encode c).IsTreeCode := by
    refine ⟨fun n => ⟨f n, ?_, ?_⟩, (hmem []).2 hne,
      fun x a hx => (hmem x).2 (T.prop ((hmem _).1 hx))⟩
    · have hev := congrFun hc n
      simp only [ofNat_encode, hev, PFun.coe_val, Part.mem_some_iff]
    · by_cases h : ofNat (List ℕ) n ∈ T <;> simp [f, h]
  refine ⟨encode c, hcode, ?_⟩
  ext s
  rw [mem_treeOf_of_isTreeCode hcode, hmem]

/-- The code of the constant function `1` is a tree code. -/
theorem isTreeCode_encode_const_one : IsTreeCode (encode (Partrec.Code.const 1)) := by
  refine ⟨fun n => ⟨1, by simp [Partrec.Code.eval_const], le_rfl⟩, ?_, fun _ _ _ => ?_⟩ <;>
    simp [Partrec.Code.eval_const]

/-- The constant-`1` program codes the full tree `⊤` on `ℕ`. -/
@[simp]
theorem treeOf_encode_const_one : treeOf (encode (Partrec.Code.const 1)) = ⊤ := by
  ext s
  rw [mem_treeOf_of_isTreeCode isTreeCode_encode_const_one]
  simp [Partrec.Code.eval_const]

/-- The tree coded by the constant-`1` program is ill-founded. -/
theorem not_isWellFounded_treeOf_encode_const_one :
    ¬ Descriptive.Tree.IsWellFounded (treeOf (encode (Partrec.Code.const 1))) := by
  simp

/-! ### Arithmetical complexity -/

/-- Membership in `treeSet e` is `Σ⁰₁` uniformly in `(e, s)`. -/
theorem isSigma_one_mem_treeSet :
    ArithmeticalHierarchy.IsSigma ∅ 1 fun p : ℕ × List ℕ => p.2 ∈ p.1.treeSet :=
  ArithmeticalHierarchy.isSigma_one_mem_eval.preimage <|
    (_root_.Primrec.fst.pair (_root_.Primrec.encode.comp _root_.Primrec.snd) |>.pair
      (_root_.Primrec.const 1)).computableIn

/-- The set of tree codes is `Π⁰₂`. -/
theorem isPi_two_isTreeCode : ArithmeticalHierarchy.IsPi ∅ 2 IsTreeCode := by
  have h0 : ArithmeticalHierarchy.IsSigma ∅ 1
      fun p : ℕ × ℕ => 0 ∈ (ofNat Partrec.Code p.1).eval p.2 :=
    ArithmeticalHierarchy.isSigma_one_mem_eval.preimage
      (_root_.Primrec.id.pair (_root_.Primrec.const 0)).computableIn
  have h1 : ArithmeticalHierarchy.IsSigma ∅ 1
      fun p : ℕ × ℕ => 1 ∈ (ofNat Partrec.Code p.1).eval p.2 :=
    ArithmeticalHierarchy.isSigma_one_mem_eval.preimage
      (_root_.Primrec.id.pair (_root_.Primrec.const 1)).computableIn
  have htot : ArithmeticalHierarchy.IsPi ∅ 2
      fun e : ℕ => ∀ n, ∃ v ∈ (ofNat Partrec.Code e).eval n, v ≤ 1 :=
    (ArithmeticalHierarchy.isPi_succ_iff.2 ⟨_, h0.or h1, fun e => forall_congr' fun n => by
      constructor
      · rintro ⟨v, hv, hle⟩
        match v, hle with
        | 0, _ => exact Or.inl hv
        | 1, _ => exact Or.inr hv
      · rintro (h | h)
        · exact ⟨0, h, by decide⟩
        · exact ⟨1, h, le_rfl⟩⟩)
  have hnil : ArithmeticalHierarchy.IsPi ∅ 2 fun e : ℕ => [] ∈ e.treeSet :=
    (isSigma_one_mem_treeSet.preimage
      (_root_.Primrec.id.pair (_root_.Primrec.const ([] : List ℕ))).computableIn).pi_succ
  have hpre_ante : ArithmeticalHierarchy.IsSigma ∅ 2
      fun p : ℕ × (List ℕ × ℕ) => p.2.1 ++ [p.2.2] ∈ p.1.treeSet :=
    (isSigma_one_mem_treeSet.preimage
      (_root_.Primrec.fst.pair (_root_.Primrec.list_concat.comp
        (_root_.Primrec.fst.comp _root_.Primrec.snd)
        (_root_.Primrec.snd.comp _root_.Primrec.snd))).computableIn).succ
  have hpre_cons : ArithmeticalHierarchy.IsPi ∅ 2
      fun p : ℕ × (List ℕ × ℕ) => p.2.1 ∈ p.1.treeSet :=
    (isSigma_one_mem_treeSet.preimage
      (_root_.Primrec.fst.pair (_root_.Primrec.fst.comp _root_.Primrec.snd)).computableIn).pi_succ
  have hclosed : ArithmeticalHierarchy.IsPi ∅ 2
      fun e : ℕ => ∀ ⦃x : List ℕ⦄ ⦃a : ℕ⦄, x ++ [a] ∈ e.treeSet → x ∈ e.treeSet :=
    (ArithmeticalHierarchy.IsPi.forall (ArithmeticalHierarchy.IsPi.imp hpre_ante hpre_cons)).of_eq
      fun _ => Prod.forall
  exact htot.and (hnil.and hclosed)

/-! ### Uniform program-specialization helper -/

section CompileList

variable {α : Type*} [Primcodable α] {f : α → List ℕ →. ℕ}

private theorem partrec_compileList (hf : _root_.Partrec₂ f) :
    _root_.Partrec fun n : ℕ =>
      (Part.ofOption (decode (α := α) n.unpair.1)).bind fun a =>
        f a (ofNat (List ℕ) n.unpair.2) := by
  have ha : _root_.Partrec fun n : ℕ => Part.ofOption (decode (α := α) n.unpair.1) :=
    Computable.ofOption (Computable.decode.comp (Computable.fst.comp Computable.unpair))
  have hl : Computable fun p : ℕ × α => ofNat (List ℕ) p.1.unpair.2 :=
    (_root_.Primrec.ofNat (List ℕ)).to_comp.comp
      (Computable.snd.comp (Computable.unpair.comp Computable.fst))
  exact ha.bind (hf.comp Computable.snd hl)

private noncomputable def compileListMaster (hf : _root_.Partrec₂ f) : Partrec.Code :=
  (Partrec.Code.exists_code.1 (_root_.Partrec.nat_iff.1 (partrec_compileList hf))).choose

private noncomputable def compileList (hf : _root_.Partrec₂ f) (a : α) : ℕ :=
  encode ((compileListMaster hf).curry (encode a))

private theorem primrec_compileList (hf : _root_.Partrec₂ f) :
    _root_.Primrec (compileList hf) :=
  _root_.Primrec.encode.comp <| Partrec.Code.primrec₂_curry.comp
    (_root_.Primrec.const (compileListMaster hf)) _root_.Primrec.encode

private theorem eval_compileList (hf : _root_.Partrec₂ f) (a : α) (l : List ℕ) :
    (ofNat Partrec.Code (compileList hf a)).eval (encode l) = f a l := by
  have h :=
    (Partrec.Code.exists_code.1
      (_root_.Partrec.nat_iff.1 (partrec_compileList hf))).choose_spec
  rw [compileList, ofNat_encode, Partrec.Code.eval_curry]
  simpa [compileListMaster, encodek] using congrFun h (pair (encode a) (encode l))

end CompileList

/-! ### Uniform subtree codes -/

private theorem partrec₂_subAtFn :
    _root_.Partrec₂ fun (p : ℕ × List ℕ) (t : List ℕ) =>
      (ofNat Partrec.Code p.1).eval (encode (p.2 ++ t)) := by
  have hc : Computable fun q : (ℕ × List ℕ) × List ℕ => ofNat Partrec.Code q.1.1 :=
    (_root_.Primrec.ofNat Partrec.Code).to_comp.comp (Computable.fst.comp Computable.fst)
  have hs : Computable fun q : (ℕ × List ℕ) × List ℕ => q.1.2 :=
    Computable.snd.comp Computable.fst
  exact Partrec.Code.eval_part.comp hc
    (Computable.encode.comp (Computable.list_append.comp hs Computable.snd))

/-- Given a program index `e` and a finite sequence `s`, compute an index for the shifted program
`t ↦ φ_e(s ++ t)`. When `e` is a tree code, this yields a tree code iff `s ∈ treeOf e`. -/
noncomputable def subAtCode (e : ℕ) (s : List ℕ) : ℕ :=
  compileList partrec₂_subAtFn (e, s)

/-- `subAtCode` is primitive recursive in both arguments. -/
theorem primrec₂_subAtCode : _root_.Primrec₂ subAtCode :=
  primrec_compileList partrec₂_subAtFn

/-- Evaluation of `subAtCode e s` on `encode t` equals evaluation of `e` on `encode (s ++ t)`. -/
theorem eval_subAtCode (e : ℕ) (s t : List ℕ) :
    (ofNat Partrec.Code (e.subAtCode s)).eval (encode t) =
      (ofNat Partrec.Code e).eval (encode (s ++ t)) :=
  eval_compileList partrec₂_subAtFn (e, s) t

/-- The set accepted by `subAtCode e s` is the shifted set `{t | s ++ t ∈ treeSet e}`. -/
@[simp]
theorem treeSet_subAtCode (e : ℕ) (s : List ℕ) :
    (e.subAtCode s).treeSet = {t | s ++ t ∈ e.treeSet} := by
  ext t
  simp [eval_subAtCode]

/-- For a tree code `e`, `subAtCode e s` is a tree code iff `s ∈ treeOf e`. -/
theorem isTreeCode_subAtCode_iff {e : ℕ} (he : e.IsTreeCode) (s : List ℕ) :
    (e.subAtCode s).IsTreeCode ↔ s ∈ e.treeOf := by
  constructor
  · intro h
    have := h.nil_mem_treeSet
    rw [treeSet_subAtCode] at this
    simpa [mem_treeOf_of_isTreeCode he] using this
  · intro hs
    refine ⟨fun n => ?_, ?_, fun x a hx => ?_⟩
    · have h := he.1 (encode (s ++ ofNat (List ℕ) n))
      simpa [← eval_subAtCode e s (ofNat (List ℕ) n)] using h
    · rw [treeSet_subAtCode]
      simpa [mem_treeOf_of_isTreeCode he] using hs
    · rw [treeSet_subAtCode] at hx ⊢
      exact he.mem_treeSet_of_append_singleton (by simpa [List.append_assoc] using hx)

/-- For a tree code `e`, applying `treeOf` to `subAtCode e s` always yields the residual subtree
`Descriptive.Tree.subAt (treeOf e) s`; when `s ∉ treeOf e`, both sides are `⊥` and `subAtCode e s`
is not a tree code. -/
theorem treeOf_subAtCode {e : ℕ} (he : e.IsTreeCode) (s : List ℕ) :
    (e.subAtCode s).treeOf = Descriptive.Tree.subAt e.treeOf s := by
  by_cases hs : s ∈ e.treeOf
  · ext t
    rw [mem_treeOf_of_isTreeCode ((isTreeCode_subAtCode_iff he s).2 hs), treeSet_subAtCode,
      Descriptive.Tree.mem_subAt, mem_treeOf_of_isTreeCode he]
    rfl
  · have hnot : ¬ (e.subAtCode s).IsTreeCode := mt (isTreeCode_subAtCode_iff he s).1 hs
    rw [treeOf_of_not_isTreeCode hnot]
    ext t
    simp only [Descriptive.Tree.mem_subAt]
    exact ⟨False.elim, fun h => hs (Descriptive.Tree.mem_of_append h)⟩

/-! ### Uniform synchronous-product codes -/

private theorem partrec₂_prodFn :
    _root_.Partrec₂ fun (p : ℕ × ℕ) (l : List ℕ) =>
      ((ofNat Partrec.Code p.1).eval (encode (l.map fun x => x.unpair.1))).bind fun a =>
        ((ofNat Partrec.Code p.2).eval (encode (l.map fun x => x.unpair.2))).map fun b =>
          a * b := by
  have hc₁ : Computable fun q : (ℕ × ℕ) × List ℕ => ofNat Partrec.Code q.1.1 :=
    (_root_.Primrec.ofNat Partrec.Code).to_comp.comp (Computable.fst.comp Computable.fst)
  have hc₂ : Computable fun q : (ℕ × ℕ) × List ℕ => ofNat Partrec.Code q.1.2 :=
    (_root_.Primrec.ofNat Partrec.Code).to_comp.comp (Computable.snd.comp Computable.fst)
  have hl₁ : Computable fun q : (ℕ × ℕ) × List ℕ => encode (q.2.map fun x => x.unpair.1) :=
    (_root_.Primrec.encode.comp (_root_.Primrec.list_map _root_.Primrec.snd
      ((_root_.Primrec.fst.comp _root_.Primrec.unpair).comp _root_.Primrec.snd).to₂)).to_comp
  have hl₂ : Computable fun q : (ℕ × ℕ) × List ℕ => encode (q.2.map fun x => x.unpair.2) :=
    (_root_.Primrec.encode.comp (_root_.Primrec.list_map _root_.Primrec.snd
      ((_root_.Primrec.snd.comp _root_.Primrec.unpair).comp _root_.Primrec.snd).to₂)).to_comp
  have hf₁ : _root_.Partrec fun q : (ℕ × ℕ) × List ℕ =>
      (ofNat Partrec.Code q.1.1).eval (encode (q.2.map fun x => x.unpair.1)) :=
    Partrec.Code.eval_part.comp hc₁ hl₁
  have hf₂ : _root_.Partrec fun r : ((ℕ × ℕ) × List ℕ) × ℕ =>
      (ofNat Partrec.Code r.1.1.2).eval (encode (r.1.2.map fun x => x.unpair.2)) :=
    Partrec.Code.eval_part.comp (hc₂.comp Computable.fst) (hl₂.comp Computable.fst)
  exact hf₁.bind (hf₂.map (_root_.Primrec.nat_mul.to_comp.comp
    (Computable.snd.comp Computable.fst) Computable.snd).to₂)

/-- Given program indices `e₁` and `e₂`, compute an index for the synchronous product tree
transported to `ℕ` along `Nat.pairEquiv`. When `e₁` and `e₂` are tree codes, the result is a tree
code of that paired product. -/
noncomputable def prodCode (e₁ e₂ : ℕ) : ℕ :=
  compileList partrec₂_prodFn (e₁, e₂)

/-- `prodCode` is primitive recursive in both arguments. -/
theorem primrec₂_prodCode : _root_.Primrec₂ prodCode :=
  primrec_compileList partrec₂_prodFn

/-- Evaluation formula for `prodCode e₁ e₂`. -/
theorem eval_prodCode (e₁ e₂ : ℕ) (l : List ℕ) :
    (ofNat Partrec.Code (e₁.prodCode e₂)).eval (encode l) =
      ((ofNat Partrec.Code e₁).eval (encode (l.map fun x => x.unpair.1))).bind fun a =>
        ((ofNat Partrec.Code e₂).eval (encode (l.map fun x => x.unpair.2))).map fun b =>
          a * b :=
  eval_compileList partrec₂_prodFn (e₁, e₂) l

/-- The set accepted by `prodCode e₁ e₂` consists of the paired lists whose projections are
accepted by `e₁` and `e₂`. -/
@[simp]
theorem treeSet_prodCode (e₁ e₂ : ℕ) :
    (e₁.prodCode e₂).treeSet =
      {l | l.map (fun x => x.unpair.1) ∈ e₁.treeSet ∧
        l.map (fun x => x.unpair.2) ∈ e₂.treeSet} := by
  ext l
  simp only [mem_treeSet, eval_prodCode, Part.mem_bind_iff, Part.mem_map_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, b, hb, hmul⟩
    obtain ⟨rfl, rfl⟩ := mul_eq_one.1 hmul
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    exact ⟨1, ha, 1, hb, rfl⟩

/-- On tree codes `e₁, e₂`, `prodCode e₁ e₂` is a tree code. -/
theorem isTreeCode_prodCode {e₁ e₂ : ℕ} (he₁ : e₁.IsTreeCode) (he₂ : e₂.IsTreeCode) :
    (e₁.prodCode e₂).IsTreeCode := by
  refine ⟨fun n => ?_, ?_, fun x a hx => ?_⟩
  · let l := ofNat (List ℕ) n
    obtain ⟨a, ha, ha_le⟩ := he₁.1 (encode (l.map fun x => x.unpair.1))
    obtain ⟨b, hb, hb_le⟩ := he₂.1 (encode (l.map fun x => x.unpair.2))
    refine ⟨a * b, ?_, Nat.mul_le_mul ha_le hb_le⟩
    have hev := eval_prodCode e₁ e₂ l
    rw [encode_ofNat] at hev
    rw [hev]
    exact Part.mem_bind ha (Part.mem_map _ hb)
  · rw [treeSet_prodCode]
    exact ⟨by simpa using he₁.nil_mem_treeSet, by simpa using he₂.nil_mem_treeSet⟩
  · rw [treeSet_prodCode] at hx ⊢
    exact ⟨he₁.mem_treeSet_of_append_singleton (by simpa [List.map_append] using hx.1),
      he₂.mem_treeSet_of_append_singleton (by simpa [List.map_append] using hx.2)⟩

/-- On tree codes `e₁, e₂`, `prodCode e₁ e₂` codes the synchronous product transported along
`Nat.pairEquiv`. -/
theorem treeOf_prodCode {e₁ e₂ : ℕ} (he₁ : e₁.IsTreeCode) (he₂ : e₂.IsTreeCode) :
    (e₁.prodCode e₂).treeOf =
      Descriptive.Tree.mapEquiv pairEquiv
        (Descriptive.Tree.prod e₁.treeOf e₂.treeOf) := by
  ext l
  rw [mem_treeOf_of_isTreeCode (isTreeCode_prodCode he₁ he₂), treeSet_prodCode,
    Descriptive.Tree.mem_mapEquiv, Descriptive.Tree.mem_prod,
    mem_treeOf_of_isTreeCode he₁, mem_treeOf_of_isTreeCode he₂]
  simp only [Set.mem_ofPred_eq, List.map_map, Function.comp_def, pairEquiv_symm_apply]

/-- For tree codes `e₁` and `e₂`, equal-length nodes paired letterwise lie in
`treeOf (prodCode e₁ e₂)` iff each lies in its factor tree. -/
theorem zipWith_pair_mem_treeOf_prodCode {e₁ e₂ : ℕ} (he₁ : e₁.IsTreeCode) (he₂ : e₂.IsTreeCode)
    {u v : List ℕ} (hlen : u.length = v.length) :
    List.zipWith pair u v ∈ (e₁.prodCode e₂).treeOf ↔
      u ∈ e₁.treeOf ∧ v ∈ e₂.treeOf := by
  have hz : List.zipWith pair u v = (u.zip v).map pairEquiv := by
    rw [List.map_zip_eq_zipWith]
    simp only [pairEquiv_apply, Function.curry_uncurry]
  rw [treeOf_prodCode he₁ he₂, hz, Descriptive.Tree.map_mem_mapEquiv,
    Descriptive.Tree.zip_mem_prod hlen]

/-- On tree codes `e₁, e₂`, `treeOf (prodCode e₁ e₂)` is well-founded iff at least one factor is. -/
theorem isWellFounded_treeOf_prodCode_iff {e₁ e₂ : ℕ} (he₁ : e₁.IsTreeCode) (he₂ : e₂.IsTreeCode) :
    Descriptive.Tree.IsWellFounded (e₁.prodCode e₂).treeOf ↔
      Descriptive.Tree.IsWellFounded e₁.treeOf ∨ Descriptive.Tree.IsWellFounded e₂.treeOf := by
  rw [treeOf_prodCode he₁ he₂, Descriptive.Tree.isWellFounded_mapEquiv_iff,
    Descriptive.Tree.isWellFounded_prod_iff]

/-! ### Uniform countable-sum codes -/

private def sumFn (d : ℕ) : List ℕ → Part ℕ
  | [] => Part.some 1
  | n :: s => ((ofNat Partrec.Code d).eval n).bind fun e =>
      (ofNat Partrec.Code e).eval (encode s)

private theorem partrec₂_sumFn : _root_.Partrec₂ sumFn := by
  have hstep : _root_.Partrec₂ fun (p : ℕ × List ℕ) (k : ℕ) =>
      ((ofNat Partrec.Code p.1).eval k.unpair.1).bind fun e =>
        (ofNat Partrec.Code e).eval k.unpair.2 := by
    have hd : _root_.Partrec fun q : (ℕ × List ℕ) × ℕ =>
        (ofNat Partrec.Code q.1.1).eval q.2.unpair.1 :=
      Partrec.Code.eval_part.comp
        ((_root_.Primrec.ofNat Partrec.Code).to_comp.comp (Computable.fst.comp Computable.fst))
        (Computable.fst.comp (Computable.unpair.comp Computable.snd))
    have he : _root_.Partrec₂ fun (q : (ℕ × List ℕ) × ℕ) (e : ℕ) =>
        (ofNat Partrec.Code e).eval q.2.unpair.2 :=
      Partrec.Code.eval_part.comp
        ((_root_.Primrec.ofNat Partrec.Code).to_comp.comp Computable.snd)
        (Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp Computable.fst)))
    exact hd.bind he
  refine (_root_.Partrec.nat_casesOn_right (Computable.encode.comp Computable.snd)
    (Computable.const 1) hstep).of_eq fun ⟨d, l⟩ => ?_
  cases l with
  | nil => simp [sumFn]
  | cons n s => simp [sumFn]

/-- Given a program index `d`, compute an index for the sum tree `{[]} ∪ {n :: s | s ∈ T_n}`.
When `d` is total and outputs a tree code on every input, `sumCode d` is a tree code. -/
noncomputable def sumCode (d : ℕ) : ℕ :=
  compileList partrec₂_sumFn d

/-- `sumCode` is primitive recursive. -/
theorem primrec_sumCode : _root_.Primrec sumCode :=
  primrec_compileList partrec₂_sumFn

/-- `sumCode d` outputs `1` on `0` (the code of the empty sequence `[]`). -/
@[simp]
theorem eval_sumCode_zero (d : ℕ) :
    (ofNat Partrec.Code d.sumCode).eval 0 = Part.some 1 := by
  simpa [sumCode, sumFn] using eval_compileList partrec₂_sumFn d []

/-- On a nonempty sequence `n :: s`, `sumCode d` evaluates program `d` on `n` and runs the
resulting code on `encode s`. -/
theorem eval_sumCode_cons (d n : ℕ) (s : List ℕ) :
    (ofNat Partrec.Code d.sumCode).eval (encode (n :: s)) =
      ((ofNat Partrec.Code d).eval n).bind fun e =>
        (ofNat Partrec.Code e).eval (encode s) :=
  eval_compileList partrec₂_sumFn d (n :: s)

/-- If program `d` is total and outputs a tree code on every input, then `sumCode d` is a tree
code. -/
theorem isTreeCode_sumCode {d : ℕ}
    (hd : ∀ n, ∃ e ∈ (ofNat Partrec.Code d).eval n, e.IsTreeCode) :
    d.sumCode.IsTreeCode := by
  refine ⟨fun k => ?_, ?_, fun x a hx => ?_⟩
  · cases hl : ofNat (List ℕ) k with
    | nil =>
      refine ⟨1, ?_, le_rfl⟩
      have hk : k = 0 := by
        have := congrArg encode hl
        simpa using this
      rw [hk, eval_sumCode_zero]
      exact Part.mem_some 1
    | cons n s =>
      obtain ⟨e, he, hcode⟩ := hd n
      obtain ⟨v, hv, hle⟩ := hcode.1 (encode s)
      refine ⟨v, ?_, hle⟩
      have hk : k = encode (n :: s) := by
        have := congrArg encode hl
        simpa using this
      rw [hk, eval_sumCode_cons]
      exact Part.mem_bind he hv
  · simp [mem_treeSet]
  · cases x with
    | nil => simp [mem_treeSet]
    | cons n s =>
      obtain ⟨e, he, hcode⟩ := hd n
      simp only [List.cons_append, mem_treeSet, eval_sumCode_cons, Part.mem_bind_iff] at hx ⊢
      obtain ⟨e', he', hs'⟩ := hx
      rw [Part.mem_unique he' he] at hs'
      exact ⟨e, he, hcode.mem_treeSet_of_append_singleton hs'⟩

/-- When `f` gives the values of program `d` and every `f n` is a tree code, `sumCode d` codes the
sum tree `Descriptive.Tree.sum (fun n => treeOf (f n))`. -/
theorem treeOf_sumCode {d : ℕ} {f : ℕ → ℕ}
    (hf : ∀ n, f n ∈ (ofNat Partrec.Code d).eval n)
    (ht : ∀ n, (f n).IsTreeCode) :
    d.sumCode.treeOf = Descriptive.Tree.sum fun n => (f n).treeOf := by
  have hcode : d.sumCode.IsTreeCode := isTreeCode_sumCode fun n => ⟨f n, hf n, ht n⟩
  ext l
  rw [mem_treeOf_of_isTreeCode hcode]
  cases l with
  | nil => simp [mem_treeSet]
  | cons n s =>
    rw [mem_treeSet, eval_sumCode_cons, Descriptive.Tree.cons_mem_sum,
      mem_treeOf_of_isTreeCode (ht n), mem_treeSet]
    simp only [Part.mem_bind_iff]
    exact ⟨fun ⟨e, he, hs⟩ => Part.mem_unique he (hf n) ▸ hs, fun hs => ⟨f n, hf n, hs⟩⟩

/-- When `f` gives the values of program `d` and every `f n` is a tree code, `treeOf (sumCode d)`
is well-founded iff every `treeOf (f n)` is well-founded. -/
theorem isWellFounded_treeOf_sumCode_iff {d : ℕ} {f : ℕ → ℕ}
    (hf : ∀ n, f n ∈ (ofNat Partrec.Code d).eval n)
    (ht : ∀ n, (f n).IsTreeCode) :
    Descriptive.Tree.IsWellFounded d.sumCode.treeOf ↔
      ∀ n, Descriptive.Tree.IsWellFounded (f n).treeOf := by
  rw [treeOf_sumCode hf ht, Descriptive.Tree.isWellFounded_sum_iff]

end Nat
