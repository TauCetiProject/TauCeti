/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.PartrecCode
public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.SetTheory.Descriptive.Tree.Operations
import TauCeti.Computability.Hierarchy.Closure

/-!
# Computable tree codes

A **tree code** is a natural number `e` indexing a total `{0, 1}`-valued partial recursive function
`Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code e)` whose `1`-level set on encoded
lists of natural numbers forms a nonempty descriptive tree on `ℕ`. `TauCeti.treeOf e` is the coded
tree when `e` is a tree code and `⊥` otherwise.

## Main definitions

* `TauCeti.treeSet e`: the set of finite sequences of natural numbers accepted by program `e`.
* `TauCeti.IsTreeCode e`: `e` codes a total `{0, 1}`-valued characteristic function of a nonempty
  descriptive tree on `ℕ`.
* `TauCeti.treeOf e`: the coded descriptive tree on `ℕ` (and `⊥` off `IsTreeCode`).
* `TauCeti.subAtCode e s`: primitive-recursive code transformation computing the residual subtree
  `Descriptive.Tree.subAt (treeOf e) s`.
* `TauCeti.prodCode e₁ e₂`: primitive-recursive code transformation computing the synchronous
  product of two coded trees, transported from `ℕ × ℕ` to `ℕ` along `Nat.pairEquiv`.
* `TauCeti.sumCode d`: primitive-recursive code transformation computing the countable sum of the
  trees whose codes are produced by program `d`.

## Main results

* `TauCeti.isPi_two_isTreeCode`: `IsTreeCode` is `Π⁰₂`.
* `TauCeti.exists_isTreeCode_of_computablePred`: every nonempty computable descriptive tree on `ℕ`
  has a tree code.
* `TauCeti.isTreeCode_encode_const_one`, `TauCeti.treeOf_encode_const_one`,
  `TauCeti.not_isWellFounded_treeOf_encode_const_one`: the constant-`1` program is a tree code of
  the full tree, which is ill-founded.
* `TauCeti.isTreeCode_subAtCode_iff`, `TauCeti.treeOf_subAtCode`: for a tree code `e`,
  `subAtCode e s` is a tree code iff `s ∈ treeOf e`, and always codes `subAt (treeOf e) s`.
* `TauCeti.isTreeCode_prodCode`, `TauCeti.treeOf_prodCode`,
  `TauCeti.isWellFounded_treeOf_prodCode_iff`: `prodCode` preserves tree codes and computes the
  paired synchronous product.
* `TauCeti.isTreeCode_sumCode`, `TauCeti.treeOf_sumCode`,
  `TauCeti.isWellFounded_treeOf_sumCode_iff`: `sumCode` preserves tree codes and computes the
  countable sum, which is well-founded iff every summand is.
-/

public section

open Encodable Denumerable

namespace TauCeti

/-! ### Core definitions and basic API -/

/-- The set of finite sequences of natural numbers accepted (with output `1`) by the `e`-th
partial recursive function. -/
def treeSet (e : ℕ) : Set (List ℕ) :=
  {s | 1 ∈ (ofNat Nat.Partrec.Code e).eval (encode s)}

/-- Membership in `treeSet e`. -/
@[simp]
theorem mem_treeSet {e : ℕ} {s : List ℕ} :
    s ∈ treeSet e ↔ 1 ∈ (ofNat Nat.Partrec.Code e).eval (encode s) :=
  Iff.rfl

/-- `e` is a tree code when the `e`-th partial recursive function is total and `{0, 1}`-valued,
accepts the empty sequence `[]`, and its accepted set is closed under taking prefixes. -/
def IsTreeCode (e : ℕ) : Prop :=
  (∀ n, ∃ v ∈ (ofNat Nat.Partrec.Code e).eval n, v ≤ 1) ∧
    [] ∈ treeSet e ∧
    ∀ ⦃x : List ℕ⦄ ⦃a : ℕ⦄, x ++ [a] ∈ treeSet e → x ∈ treeSet e

/-- Unfolding lemma for `IsTreeCode`. -/
theorem isTreeCode_iff {e : ℕ} :
    IsTreeCode e ↔
      (∀ n, ∃ v ∈ (ofNat Nat.Partrec.Code e).eval n, v ≤ 1) ∧
        [] ∈ treeSet e ∧
        ∀ ⦃x : List ℕ⦄ ⦃a : ℕ⦄, x ++ [a] ∈ treeSet e → x ∈ treeSet e :=
  Iff.rfl

/-- A tree code denotes a total function. -/
theorem IsTreeCode.dom {e : ℕ} (he : IsTreeCode e) (n : ℕ) :
    ((ofNat Nat.Partrec.Code e).eval n).Dom :=
  let ⟨v, hv, _⟩ := he.1 n
  Part.dom_iff_mem.2 ⟨v, hv⟩

/-- Every output of a tree code is at most `1`. -/
theorem IsTreeCode.le_one {e n v : ℕ} (he : IsTreeCode e)
    (hv : v ∈ (ofNat Nat.Partrec.Code e).eval n) : v ≤ 1 := by
  obtain ⟨w, hw, hle⟩ := he.1 n
  rwa [Part.mem_unique hv hw]

/-- A tree code accepts the empty sequence. -/
theorem IsTreeCode.nil_mem_treeSet {e : ℕ} (he : IsTreeCode e) : [] ∈ treeSet e :=
  he.2.1

/-- The set accepted by a tree code is closed under removing the last entry. -/
theorem IsTreeCode.mem_treeSet_of_append_singleton {e : ℕ} (he : IsTreeCode e)
    {x : List ℕ} {a : ℕ} (h : x ++ [a] ∈ treeSet e) : x ∈ treeSet e :=
  he.2.2 h

open scoped Classical in
/-- The descriptive tree on `ℕ` coded by `e`, defaulting to `⊥` when `e` is not a tree code. -/
noncomputable def treeOf (e : ℕ) : Descriptive.tree ℕ :=
  if h : IsTreeCode e then ⟨treeSet e, h.2.2⟩ else ⊥

/-- Off `IsTreeCode`, `treeOf` returns the empty tree `⊥`. -/
@[simp]
theorem treeOf_of_not_isTreeCode {e : ℕ} (he : ¬ IsTreeCode e) : treeOf e = ⊥ := by
  simp [treeOf, he]

/-- Membership in `treeOf e`. -/
theorem mem_treeOf_iff {e : ℕ} {s : List ℕ} :
    s ∈ treeOf e ↔ IsTreeCode e ∧ s ∈ treeSet e := by
  by_cases he : IsTreeCode e
  · rw [treeOf, dite_eq_left he]
    exact ⟨fun h => ⟨he, h⟩, fun h => h.2⟩
  · rw [treeOf, dite_eq_right he]
    simp [he]

/-- For a tree code `e`, membership in `treeOf e` coincides with membership in `treeSet e`. -/
theorem mem_treeOf_of_isTreeCode {e : ℕ} (he : IsTreeCode e) {s : List ℕ} :
    s ∈ treeOf e ↔ s ∈ treeSet e := by
  rw [treeOf, dite_eq_left he]
  rfl

/-- The root `[]` lies in `treeOf e` iff `e` is a tree code. -/
@[simp]
theorem nil_mem_treeOf_iff {e : ℕ} : [] ∈ treeOf e ↔ IsTreeCode e := by
  rw [mem_treeOf_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, h.nil_mem_treeSet⟩⟩

/-- `treeOf e` is empty iff `e` is not a tree code. -/
theorem treeOf_eq_bot_iff {e : ℕ} : treeOf e = ⊥ ↔ ¬ IsTreeCode e := by
  rw [Descriptive.Tree.tree_eq_bot, nil_mem_treeOf_iff]

/-- On a tree code, output `1` characterizes membership in `treeOf e`. -/
theorem IsTreeCode.eval_eq_one_iff {e : ℕ} (he : IsTreeCode e) {s : List ℕ} :
    (ofNat Nat.Partrec.Code e).eval (encode s) = Part.some 1 ↔ s ∈ treeOf e := by
  rw [mem_treeOf_of_isTreeCode he, mem_treeSet, Part.eq_some_iff]

/-- On a tree code, output `0` characterizes non-membership in `treeOf e`. -/
theorem IsTreeCode.eval_eq_zero_iff {e : ℕ} (he : IsTreeCode e) {s : List ℕ} :
    (ofNat Nat.Partrec.Code e).eval (encode s) = Part.some 0 ↔ s ∉ treeOf e := by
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

/-- Every nonempty computable descriptive tree on `ℕ` has a tree code. -/
theorem exists_isTreeCode_of_computablePred {T : Descriptive.tree ℕ} (hne : [] ∈ T)
    (hT : ComputablePred (· ∈ T)) : ∃ e, IsTreeCode e ∧ treeOf e = T := by
  classical
  let f : ℕ → ℕ := fun n => if ofNat (List ℕ) n ∈ T then 1 else 0
  have hf : Computable f := by
    obtain ⟨_, hdec⟩ := hT
    exact (Computable.cond (hdec.comp (Computable.ofNat (List ℕ))) (Computable.const 1)
      (Computable.const 0)).of_eq fun n => by by_cases h : ofNat (List ℕ) n ∈ T <;> simp [f, h]
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hf.partrec)
  have hmem (s : List ℕ) : s ∈ treeSet (encode c) ↔ s ∈ T := by
    have hev := congrFun hc (encode s)
    simp only [mem_treeSet, ofNat_encode, hev, PFun.coe_val, f, Part.mem_some_iff]
    by_cases h : s ∈ T <;> simp [h]
  have hcode : IsTreeCode (encode c) := by
    refine ⟨fun n => ⟨f n, ?_, ?_⟩, (hmem []).2 hne,
      fun x a hx => (hmem x).2 (T.prop ((hmem _).1 hx))⟩
    · have hev := congrFun hc n
      simp only [ofNat_encode, hev, PFun.coe_val, Part.mem_some_iff]
    · by_cases h : ofNat (List ℕ) n ∈ T <;> simp [f, h]
  refine ⟨encode c, hcode, ?_⟩
  ext s
  rw [mem_treeOf_of_isTreeCode hcode, hmem]

/-- The code of the constant function `1` is a tree code. -/
theorem isTreeCode_encode_const_one : IsTreeCode (encode (Nat.Partrec.Code.const 1)) := by
  refine ⟨fun n => ⟨1, by simp [Nat.Partrec.Code.eval_const], le_rfl⟩, ?_, fun _ _ _ => ?_⟩ <;>
    simp [Nat.Partrec.Code.eval_const]

/-- The constant-`1` program codes the full tree `⊤` on `ℕ`. -/
@[simp]
theorem treeOf_encode_const_one : treeOf (encode (Nat.Partrec.Code.const 1)) = ⊤ := by
  ext s
  rw [mem_treeOf_of_isTreeCode isTreeCode_encode_const_one]
  simp [Nat.Partrec.Code.eval_const]

/-- The tree coded by the constant-`1` program is ill-founded. -/
theorem not_isWellFounded_treeOf_encode_const_one :
    ¬ Descriptive.Tree.IsWellFounded (treeOf (encode (Nat.Partrec.Code.const 1))) := by
  rw [treeOf_encode_const_one]
  exact Descriptive.Tree.not_isWellFounded_top

/-! ### Arithmetical complexity -/

/-- The relation `v ∈ (ofNat Code e).eval n` is `Σ⁰₁`. -/
private theorem isSigma_one_mem_eval :
    ArithmeticalHierarchy.IsSigma ∅ 1
      fun p : (ℕ × ℕ) × ℕ => p.2 ∈ (ofNat Nat.Partrec.Code p.1.1).eval p.1.2 := by
  let b : ((ℕ × ℕ) × ℕ) × ℕ → Bool :=
    fun q => decide (Nat.Partrec.Code.evaln q.2 (ofNat Nat.Partrec.Code q.1.1.1) q.1.1.2 =
      some q.1.2)
  have hargs : Primrec fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      ((q.2, ofNat Nat.Partrec.Code q.1.1.1), q.1.1.2) :=
    (Primrec.snd.pair ((Primrec.ofNat Nat.Partrec.Code).comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).pair
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hb : Primrec b :=
    (Primrec.eq.comp (Nat.Partrec.Code.primrec_evaln.comp hargs)
      (Primrec.option_some_iff.2 (Primrec.snd.comp Primrec.fst))).decide
  refine ArithmeticalHierarchy.isSigma_one_iff.2 ⟨b, hb.computableIn, fun p => ?_⟩
  simp only [b, decide_eq_true_eq, ← Option.mem_def]
  exact Nat.Partrec.Code.evaln_complete

/-- Membership in `treeSet e` is `Σ⁰₁` uniformly in `(e, s)`. -/
theorem isSigma_one_mem_treeSet :
    ArithmeticalHierarchy.IsSigma ∅ 1 fun p : ℕ × List ℕ => p.2 ∈ treeSet p.1 :=
  isSigma_one_mem_eval.preimage <|
    (Primrec.fst.pair (Primrec.encode.comp Primrec.snd) |>.pair (Primrec.const 1)).computableIn

/-- The set of tree codes is `Π⁰₂`. -/
theorem isPi_two_isTreeCode : ArithmeticalHierarchy.IsPi ∅ 2 IsTreeCode := by
  have h0 : ArithmeticalHierarchy.IsSigma ∅ 1
      fun p : ℕ × ℕ => 0 ∈ (ofNat Nat.Partrec.Code p.1).eval p.2 :=
    isSigma_one_mem_eval.preimage (Primrec.id.pair (Primrec.const 0)).computableIn
  have h1 : ArithmeticalHierarchy.IsSigma ∅ 1
      fun p : ℕ × ℕ => 1 ∈ (ofNat Nat.Partrec.Code p.1).eval p.2 :=
    isSigma_one_mem_eval.preimage (Primrec.id.pair (Primrec.const 1)).computableIn
  have htot : ArithmeticalHierarchy.IsPi ∅ 2
      fun e : ℕ => ∀ n, ∃ v ∈ (ofNat Nat.Partrec.Code e).eval n, v ≤ 1 :=
    (ArithmeticalHierarchy.isPi_succ_iff.2 ⟨_, h0.or h1, fun e => forall_congr' fun n => by
      constructor
      · rintro ⟨v, hv, hle⟩
        match v, hle with
        | 0, _ => exact Or.inl hv
        | 1, _ => exact Or.inr hv
      · rintro (h | h)
        · exact ⟨0, h, by decide⟩
        · exact ⟨1, h, le_rfl⟩⟩)
  have hnil : ArithmeticalHierarchy.IsPi ∅ 2 fun e : ℕ => [] ∈ treeSet e :=
    (isSigma_one_mem_treeSet.preimage
      (Primrec.id.pair (Primrec.const ([] : List ℕ))).computableIn).pi_succ
  have hpre_ante : ArithmeticalHierarchy.IsSigma ∅ 2
      fun p : ℕ × (List ℕ × ℕ) => p.2.1 ++ [p.2.2] ∈ treeSet p.1 :=
    (isSigma_one_mem_treeSet.preimage
      (Primrec.fst.pair (Primrec.list_concat.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd))).computableIn).succ
  have hpre_cons : ArithmeticalHierarchy.IsPi ∅ 2
      fun p : ℕ × (List ℕ × ℕ) => p.2.1 ∈ treeSet p.1 :=
    (isSigma_one_mem_treeSet.preimage
      (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)).computableIn).pi_succ
  have hclosed : ArithmeticalHierarchy.IsPi ∅ 2
      fun e : ℕ => ∀ ⦃x : List ℕ⦄ ⦃a : ℕ⦄, x ++ [a] ∈ treeSet e → x ∈ treeSet e :=
    (ArithmeticalHierarchy.IsPi.forall (ArithmeticalHierarchy.IsPi.imp hpre_ante hpre_cons)).of_eq
      fun _ => Prod.forall
  exact htot.and (hnil.and hclosed)

/-! ### Uniform subtree codes -/

private theorem partrec_subAtMasterFn :
    Partrec fun n : ℕ =>
      (ofNat Nat.Partrec.Code n.unpair.1.unpair.1).eval
        (encode (ofNat (List ℕ) n.unpair.1.unpair.2 ++ ofNat (List ℕ) n.unpair.2)) := by
  have hc : Computable fun n : ℕ => ofNat Nat.Partrec.Code n.unpair.1.unpair.1 :=
    (Primrec.ofNat Nat.Partrec.Code).to_comp.comp
      (Computable.fst.comp (Computable.unpair.comp (Computable.fst.comp Computable.unpair)))
  have hs : Computable fun n : ℕ => ofNat (List ℕ) n.unpair.1.unpair.2 :=
    (Primrec.ofNat (List ℕ)).to_comp.comp
      (Computable.snd.comp (Computable.unpair.comp (Computable.fst.comp Computable.unpair)))
  have ht : Computable fun n : ℕ => ofNat (List ℕ) n.unpair.2 :=
    (Primrec.ofNat (List ℕ)).to_comp.comp (Computable.snd.comp Computable.unpair)
  exact Nat.Partrec.Code.eval_part.comp hc
    (Computable.encode.comp (Computable.list_append.comp hs ht))

private noncomputable def subAtMasterCode : Nat.Partrec.Code :=
  (Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 partrec_subAtMasterFn)).choose

private theorem eval_subAtMasterCode (e : ℕ) (s t : List ℕ) :
    subAtMasterCode.eval (Nat.pair (Nat.pair e (encode s)) (encode t)) =
      (ofNat Nat.Partrec.Code e).eval (encode (s ++ t)) := by
  have h := (Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 partrec_subAtMasterFn)).choose_spec
  simpa [subAtMasterCode] using congrFun h (Nat.pair (Nat.pair e (encode s)) (encode t))

/-- Given a program index `e` and a finite sequence `s`, compute an index for the shifted program
`t ↦ φ_e(s ++ t)`. -/
noncomputable def subAtCode (e : ℕ) (s : List ℕ) : ℕ :=
  encode (subAtMasterCode.curry (Nat.pair e (encode s)))

/-- `subAtCode` is primitive recursive in both arguments. -/
theorem primrec₂_subAtCode : Primrec₂ subAtCode :=
  Primrec.encode.comp <| Nat.Partrec.Code.primrec₂_curry.comp
    (Primrec.const subAtMasterCode) (Primrec₂.natPair.comp Primrec.fst
      (Primrec.encode.comp Primrec.snd))

/-- Evaluation of `subAtCode e s` on `encode t` equals evaluation of `e` on `encode (s ++ t)`. -/
theorem eval_subAtCode (e : ℕ) (s t : List ℕ) :
    (ofNat Nat.Partrec.Code (subAtCode e s)).eval (encode t) =
      (ofNat Nat.Partrec.Code e).eval (encode (s ++ t)) := by
  rw [subAtCode, ofNat_encode, Nat.Partrec.Code.eval_curry, eval_subAtMasterCode]

/-- The set accepted by `subAtCode e s` is the shifted set `{t | s ++ t ∈ treeSet e}`. -/
@[simp]
theorem treeSet_subAtCode (e : ℕ) (s : List ℕ) :
    treeSet (subAtCode e s) = {t | s ++ t ∈ treeSet e} := by
  ext t
  simp [eval_subAtCode]

/-- For a tree code `e`, `subAtCode e s` is a tree code iff `s ∈ treeOf e`. -/
theorem isTreeCode_subAtCode_iff {e : ℕ} (he : IsTreeCode e) (s : List ℕ) :
    IsTreeCode (subAtCode e s) ↔ s ∈ treeOf e := by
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

/-- For a tree code `e`, `subAtCode e s` always codes the residual subtree
`Descriptive.Tree.subAt (treeOf e) s`. -/
theorem treeOf_subAtCode {e : ℕ} (he : IsTreeCode e) (s : List ℕ) :
    treeOf (subAtCode e s) = Descriptive.Tree.subAt (treeOf e) s := by
  by_cases hs : s ∈ treeOf e
  · ext t
    rw [mem_treeOf_of_isTreeCode ((isTreeCode_subAtCode_iff he s).2 hs), treeSet_subAtCode,
      Descriptive.Tree.mem_subAt, mem_treeOf_of_isTreeCode he]
    rfl
  · have hnot : ¬ IsTreeCode (subAtCode e s) := mt (isTreeCode_subAtCode_iff he s).1 hs
    rw [treeOf_of_not_isTreeCode hnot]
    ext t
    simp only [Descriptive.Tree.mem_subAt]
    exact ⟨False.elim, fun h => hs (Descriptive.Tree.mem_of_append h)⟩

/-! ### Uniform synchronous-product codes -/

private theorem partrec_prodMasterFn :
    Partrec fun n : ℕ =>
      ((ofNat Nat.Partrec.Code n.unpair.1.unpair.1).eval
          (encode ((ofNat (List ℕ) n.unpair.2).map fun x => x.unpair.1))).bind fun a =>
        ((ofNat Nat.Partrec.Code n.unpair.1.unpair.2).eval
            (encode ((ofNat (List ℕ) n.unpair.2).map fun x => x.unpair.2))).map fun b => a * b := by
  have hc₁ : Computable fun n : ℕ => ofNat Nat.Partrec.Code n.unpair.1.unpair.1 :=
    (Primrec.ofNat Nat.Partrec.Code).to_comp.comp
      (Computable.fst.comp (Computable.unpair.comp (Computable.fst.comp Computable.unpair)))
  have hc₂ : Computable fun n : ℕ => ofNat Nat.Partrec.Code n.unpair.1.unpair.2 :=
    (Primrec.ofNat Nat.Partrec.Code).to_comp.comp
      (Computable.snd.comp (Computable.unpair.comp (Computable.fst.comp Computable.unpair)))
  have hl : Primrec fun n : ℕ => ofNat (List ℕ) n.unpair.2 :=
    (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp Primrec.unpair)
  have hl₁ : Computable fun n : ℕ => encode ((ofNat (List ℕ) n.unpair.2).map fun x => x.unpair.1) :=
    (Primrec.encode.comp (Primrec.list_map hl
      ((Primrec.fst.comp Primrec.unpair).comp Primrec.snd).to₂)).to_comp
  have hl₂ : Computable fun n : ℕ => encode ((ofNat (List ℕ) n.unpair.2).map fun x => x.unpair.2) :=
    (Primrec.encode.comp (Primrec.list_map hl
      ((Primrec.snd.comp Primrec.unpair).comp Primrec.snd).to₂)).to_comp
  have hf₁ : Partrec fun n : ℕ =>
      (ofNat Nat.Partrec.Code n.unpair.1.unpair.1).eval
        (encode ((ofNat (List ℕ) n.unpair.2).map fun x => x.unpair.1)) :=
    Nat.Partrec.Code.eval_part.comp hc₁ hl₁
  have hf₂ : Partrec fun (p : ℕ × ℕ) =>
      (ofNat Nat.Partrec.Code p.1.unpair.1.unpair.2).eval
        (encode ((ofNat (List ℕ) p.1.unpair.2).map fun x => x.unpair.2)) :=
    Nat.Partrec.Code.eval_part.comp (hc₂.comp Computable.fst) (hl₂.comp Computable.fst)
  exact hf₁.bind (hf₂.map (Primrec.nat_mul.to_comp.comp
    (Computable.snd.comp Computable.fst) Computable.snd).to₂)

private noncomputable def prodMasterCode : Nat.Partrec.Code :=
  (Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 partrec_prodMasterFn)).choose

private theorem eval_prodMasterCode (e₁ e₂ : ℕ) (l : List ℕ) :
    prodMasterCode.eval (Nat.pair (Nat.pair e₁ e₂) (encode l)) =
      ((ofNat Nat.Partrec.Code e₁).eval (encode (l.map fun x => x.unpair.1))).bind fun a =>
        ((ofNat Nat.Partrec.Code e₂).eval (encode (l.map fun x => x.unpair.2))).map fun b =>
          a * b := by
  have h := (Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 partrec_prodMasterFn)).choose_spec
  simpa [prodMasterCode] using congrFun h (Nat.pair (Nat.pair e₁ e₂) (encode l))

/-- Given program indices `e₁` and `e₂`, compute an index for the synchronous product tree
transported to `ℕ` along `Nat.pairEquiv`. -/
noncomputable def prodCode (e₁ e₂ : ℕ) : ℕ :=
  encode (prodMasterCode.curry (Nat.pair e₁ e₂))

/-- `prodCode` is primitive recursive in both arguments. -/
theorem primrec₂_prodCode : Primrec₂ prodCode :=
  Primrec.encode.comp <| Nat.Partrec.Code.primrec₂_curry.comp
    (Primrec.const prodMasterCode) Primrec₂.natPair

/-- Evaluation formula for `prodCode e₁ e₂`. -/
theorem eval_prodCode (e₁ e₂ : ℕ) (l : List ℕ) :
    (ofNat Nat.Partrec.Code (prodCode e₁ e₂)).eval (encode l) =
      ((ofNat Nat.Partrec.Code e₁).eval (encode (l.map fun x => x.unpair.1))).bind fun a =>
        ((ofNat Nat.Partrec.Code e₂).eval (encode (l.map fun x => x.unpair.2))).map fun b =>
          a * b := by
  rw [prodCode, ofNat_encode, Nat.Partrec.Code.eval_curry, eval_prodMasterCode]

/-- The set accepted by `prodCode e₁ e₂` consists of the paired lists whose projections are
accepted by `e₁` and `e₂`. -/
@[simp]
theorem treeSet_prodCode (e₁ e₂ : ℕ) :
    treeSet (prodCode e₁ e₂) =
      {l | l.map (fun x => x.unpair.1) ∈ treeSet e₁ ∧
        l.map (fun x => x.unpair.2) ∈ treeSet e₂} := by
  ext l
  simp only [mem_treeSet, eval_prodCode, Part.mem_bind_iff, Part.mem_map_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, b, hb, hmul⟩
    obtain ⟨rfl, rfl⟩ := mul_eq_one.1 hmul
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    exact ⟨1, ha, 1, hb, rfl⟩

/-- On tree codes `e₁, e₂`, `prodCode e₁ e₂` is a tree code. -/
theorem isTreeCode_prodCode {e₁ e₂ : ℕ} (he₁ : IsTreeCode e₁) (he₂ : IsTreeCode e₂) :
    IsTreeCode (prodCode e₁ e₂) := by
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
theorem treeOf_prodCode {e₁ e₂ : ℕ} (he₁ : IsTreeCode e₁) (he₂ : IsTreeCode e₂) :
    treeOf (prodCode e₁ e₂) =
      Descriptive.Tree.mapEquiv Nat.pairEquiv
        (Descriptive.Tree.prod (treeOf e₁) (treeOf e₂)) := by
  ext l
  rw [mem_treeOf_of_isTreeCode (isTreeCode_prodCode he₁ he₂), treeSet_prodCode,
    Descriptive.Tree.mem_mapEquiv, Descriptive.Tree.mem_prod,
    mem_treeOf_of_isTreeCode he₁, mem_treeOf_of_isTreeCode he₂]
  simp only [Set.mem_ofPred_eq, List.map_map]
  rfl

/-- Equal-length nodes paired letterwise lie in `treeOf (prodCode e₁ e₂)` iff each lies in its
factor tree. -/
theorem zipWith_pair_mem_treeOf_prodCode {e₁ e₂ : ℕ} (he₁ : IsTreeCode e₁) (he₂ : IsTreeCode e₂)
    {u v : List ℕ} (hlen : u.length = v.length) :
    List.zipWith Nat.pair u v ∈ treeOf (prodCode e₁ e₂) ↔
      u ∈ treeOf e₁ ∧ v ∈ treeOf e₂ := by
  have hz : List.zipWith Nat.pair u v = (u.zip v).map Nat.pairEquiv := by
    induction u generalizing v with
    | nil => simp
    | cons a u ih =>
      cases v with
      | nil => simp
      | cons b v =>
        simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, Nat.pairEquiv_apply]
        congr 1
        exact ih (Nat.succ.inj hlen)
  rw [treeOf_prodCode he₁ he₂, hz, Descriptive.Tree.map_mem_mapEquiv,
    Descriptive.Tree.zip_mem_prod hlen]

/-- On tree codes `e₁, e₂`, `treeOf (prodCode e₁ e₂)` is well-founded iff at least one factor is. -/
theorem isWellFounded_treeOf_prodCode_iff {e₁ e₂ : ℕ} (he₁ : IsTreeCode e₁) (he₂ : IsTreeCode e₂) :
    Descriptive.Tree.IsWellFounded (treeOf (prodCode e₁ e₂)) ↔
      Descriptive.Tree.IsWellFounded (treeOf e₁) ∨ Descriptive.Tree.IsWellFounded (treeOf e₂) := by
  rw [treeOf_prodCode he₁ he₂, Descriptive.Tree.isWellFounded_mapEquiv_iff,
    Descriptive.Tree.isWellFounded_prod_iff]

/-! ### Uniform countable-sum codes -/

private theorem partrec_sumInnerFn :
    Partrec fun q : ℕ =>
      ((ofNat Nat.Partrec.Code q.unpair.1).eval q.unpair.2.unpair.1).bind fun e =>
        (ofNat Nat.Partrec.Code e).eval q.unpair.2.unpair.2 := by
  have hf : Partrec fun q : ℕ => (ofNat Nat.Partrec.Code q.unpair.1).eval q.unpair.2.unpair.1 :=
    Nat.Partrec.Code.eval_part.comp
      ((Primrec.ofNat Nat.Partrec.Code).to_comp.comp (Computable.fst.comp Computable.unpair))
      (Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp Computable.unpair)))
  have hg : Partrec₂ fun (q : ℕ) (e : ℕ) =>
      (ofNat Nat.Partrec.Code e).eval q.unpair.2.unpair.2 :=
    Nat.Partrec.Code.eval_part.comp
      ((Primrec.ofNat Nat.Partrec.Code).to_comp.comp Computable.snd)
      (Computable.snd.comp (Computable.unpair.comp
        (Computable.snd.comp (Computable.unpair.comp Computable.fst))))
  exact hf.bind hg

private noncomputable def sumInnerCode : Nat.Partrec.Code :=
  (Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 partrec_sumInnerFn)).choose

private theorem eval_sumInnerCode (d n k : ℕ) :
    sumInnerCode.eval (Nat.pair d (Nat.pair n k)) =
      ((ofNat Nat.Partrec.Code d).eval n).bind fun e =>
        (ofNat Nat.Partrec.Code e).eval k := by
  have h := (Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 partrec_sumInnerFn)).choose_spec
  simpa [sumInnerCode] using congrFun h (Nat.pair d (Nat.pair n k))

private noncomputable def sumDispatch (q : ℕ) : Nat.Partrec.Code × ℕ :=
  (ofNat (List ℕ) q.unpair.2).casesOn (Nat.Partrec.Code.const 1, 0)
    fun n s => (sumInnerCode, Nat.pair q.unpair.1 (Nat.pair n (encode s)))

private theorem partrec_sumMasterFn :
    Partrec fun q : ℕ => (sumDispatch q).1.eval (sumDispatch q).2 := by
  have hd : Primrec sumDispatch :=
    Primrec.list_casesOn ((Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp Primrec.unpair))
      (Primrec.const (Nat.Partrec.Code.const 1, 0))
      ((Primrec.const sumInnerCode).pair
        (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
          (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.encode.comp (Primrec.snd.comp Primrec.snd))))).to₂
  exact Nat.Partrec.Code.eval_part.comp
    (Primrec.fst.comp hd).to_comp (Primrec.snd.comp hd).to_comp

private noncomputable def sumMasterCode : Nat.Partrec.Code :=
  (Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 partrec_sumMasterFn)).choose

private theorem eval_sumMasterCode_nil (d : ℕ) :
    sumMasterCode.eval (Nat.pair d 0) = Part.some 1 := by
  have h := (Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 partrec_sumMasterFn)).choose_spec
  simpa [sumMasterCode, sumDispatch, Nat.Partrec.Code.eval_const] using
    congrFun h (Nat.pair d 0)

private theorem eval_sumMasterCode_cons (d n : ℕ) (s : List ℕ) :
    sumMasterCode.eval (Nat.pair d (encode (n :: s))) =
      ((ofNat Nat.Partrec.Code d).eval n).bind fun e =>
        (ofNat Nat.Partrec.Code e).eval (encode s) := by
  have h := (Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 partrec_sumMasterFn)).choose_spec
  have h' := congrFun h (Nat.pair d (encode (n :: s)))
  simpa [sumMasterCode, sumDispatch, eval_sumInnerCode] using h'

/-- Given a program index `d` enumerating a sequence of tree codes, compute an index for the sum
tree `{[]} ∪ {n :: s | s ∈ T_n}`. -/
noncomputable def sumCode (d : ℕ) : ℕ :=
  encode (sumMasterCode.curry d)

/-- `sumCode` is primitive recursive. -/
theorem primrec_sumCode : Primrec sumCode :=
  Primrec.encode.comp <| Nat.Partrec.Code.primrec₂_curry.comp
    (Primrec.const sumMasterCode) Primrec.id

/-- `sumCode d` outputs `1` on `0` (the code of the empty sequence `[]`). -/
@[simp]
theorem eval_sumCode_zero (d : ℕ) :
    (ofNat Nat.Partrec.Code (sumCode d)).eval 0 = Part.some 1 := by
  rw [sumCode, ofNat_encode, Nat.Partrec.Code.eval_curry, eval_sumMasterCode_nil]

/-- On a nonempty sequence `n :: s`, `sumCode d` evaluates program `d` on `n` and runs the
resulting code on `encode s`. -/
theorem eval_sumCode_cons (d n : ℕ) (s : List ℕ) :
    (ofNat Nat.Partrec.Code (sumCode d)).eval (encode (n :: s)) =
      ((ofNat Nat.Partrec.Code d).eval n).bind fun e =>
        (ofNat Nat.Partrec.Code e).eval (encode s) := by
  rw [sumCode, ofNat_encode, Nat.Partrec.Code.eval_curry, eval_sumMasterCode_cons]

/-- If program `d` is total and outputs a tree code on every input, then `sumCode d` is a tree
code. -/
theorem isTreeCode_sumCode {d : ℕ}
    (hd : ∀ n, ∃ e ∈ (ofNat Nat.Partrec.Code d).eval n, IsTreeCode e) :
    IsTreeCode (sumCode d) := by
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
    (hf : ∀ n, f n ∈ (ofNat Nat.Partrec.Code d).eval n)
    (ht : ∀ n, IsTreeCode (f n)) :
    treeOf (sumCode d) = Descriptive.Tree.sum fun n => treeOf (f n) := by
  have hcode : IsTreeCode (sumCode d) := isTreeCode_sumCode fun n => ⟨f n, hf n, ht n⟩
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
    (hf : ∀ n, f n ∈ (ofNat Nat.Partrec.Code d).eval n)
    (ht : ∀ n, IsTreeCode (f n)) :
    Descriptive.Tree.IsWellFounded (treeOf (sumCode d)) ↔
      ∀ n, Descriptive.Tree.IsWellFounded (treeOf (f n)) := by
  rw [treeOf_sumCode hf ht, Descriptive.Tree.isWellFounded_sum_iff]

end TauCeti
