/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.RelIso.Basic
public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.SingleOracle.Code
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import TauCeti.Computability.SingleOracle.Combinators
import TauCeti.Computability.SingleOracle.Primrec
import TauCeti.Computability.SingleOracle.Staged.Search
import TauCeti.Data.List.Range

/-!
# Effective enumeration of computable linear orders

Every single-oracle program index `e : ℕ` and oracle `Y : Set ℕ` determine a linear order `L_e^Y`
on a subset `ComputableLinearOrder.domain Y e` of `ℕ`, uniformly computable from `Y`. The
construction follows the standard finite-stage padding procedure (Montalbán, *Computable Structure
Theory: Beyond the Arithmetic*, Lemma I.29):

* At stage `s`, a frontier `k` tracks the next candidate element to test: all smaller candidates
  `0, …, k - 1` have already passed at earlier stages, and the frontier advances by at most one per
  stage. It can therefore lag behind evaluations that have already halted by stage `s`.
* Whenever the test passes at stage `s` for `{0, …, k}`, the frontier advances to `k + 1` at stage
  `s + 1`.
* Stage `s` enters `domain Y e` if the test passes at stage `s` for its frontier `k` and
  `e(k, k) = 1` at stage `s`; two members `a, b` are ordered by comparing their frontiers at stage
  `max a b`.

Every index yields a genuine linear order with no totality assumption on `e`, and every
`Y`-computable linear order on a subset of `ℕ` is order-isomorphic to `Elem Y e` for some `e`.
The finite-prefix decision procedures `memBool` and `leBool` are primitive recursive because they
are built from primitive-recursive bounded simulation, finite tests, and frontier recursion.
Separately, `memBool` at stage `s` reads only the finite oracle prefix of length `s`, and `leBool`
at `a, b` reads only the prefix of length `max a b`, making `L_e^Y` usable inside arithmetical
normal forms uniformly in `Y` and `e`.

## Main definitions

* `TauCeti.ComputableLinearOrder.memBool`, `TauCeti.ComputableLinearOrder.leBool`: primitive
  recursive finite-prefix decision procedures for membership and ordering.
* `TauCeti.ComputableLinearOrder.domain`, `TauCeti.ComputableLinearOrder.le`,
  `TauCeti.ComputableLinearOrder.lt`: the domain and order relations of `L_e^Y`.
* `TauCeti.ComputableLinearOrder.Elem`: the carrier of `L_e^Y`, equipped with its `LinearOrder`
  instance (wrapped to avoid a diamond with `Subtype ℕ`).
* `TauCeti.ComputableLinearOrder.IsLinearOrderCode`: validity predicate stating that program `e`
  relative to `Y` is a total `{0, 1}`-valued linear order on `{i | e(i, i) = 1}` (characterized by
  `TauCeti.ComputableLinearOrder.isLinearOrderCode_iff`).

## Main results

* `TauCeti.ComputableLinearOrder.le_antisymm`, `TauCeti.ComputableLinearOrder.le_trans`,
  `TauCeti.ComputableLinearOrder.le_total_of_mem`,
  `TauCeti.ComputableLinearOrder.lt_iff_le_not_ge`: linear-order axioms for every `Y` and `e`.
* `TauCeti.ComputableLinearOrder.exists_code_le`,
  `TauCeti.ComputableLinearOrder.exists_code_mem`,
  `TauCeti.ComputableLinearOrder.exists_code_lt`: uniform `Y`-computability of `L_e^Y`.
* `TauCeti.ComputableLinearOrder.exists_orderIso_of_isLinearOrderCode`,
  `TauCeti.ComputableLinearOrder.exists_index_orderIso`: universality of the enumeration
  (relativized Montalbán, Lemma I.29).
* `TauCeti.ComputableLinearOrder.exists_index_singleton`: an index whose domain is a fixed
  singleton relative to every oracle.

## References

* A. Montalbán, *Computable Structure Theory: Beyond the Arithmetic* (draft of 2025-04-22),
  Lemma I.29.
-/

public section

open Encodable Denumerable TauCeti.Oracle.Single

namespace TauCeti.ComputableLinearOrder

/-! ### Finite-stage bounded evaluation of Boolean pairs -/

/-- Run program `e` on `Nat.pair i j` with fuel `s` against the finite oracle list `l`,
returning `some false` on output `0`, `some true` on output `1`, and `none` otherwise. -/
private def evalBit (l : List ℕ) (e s i j : ℕ) : Option Bool :=
  (Code.evaln (fun z => l[z]?) s (ofNat Code e) (Nat.pair i j)).bind fun d =>
    Encodable.decode₂ Bool d.output

private theorem primrec_evalBit :
    Primrec fun p : List ℕ × ℕ × ℕ × ℕ × ℕ => evalBit p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  have hev : Primrec fun p : List ℕ × ℕ × ℕ × ℕ × ℕ =>
      Code.evaln (fun z => p.1[z]?) p.2.2.1 (ofNat Code p.2.1)
        (Nat.pair p.2.2.2.1 p.2.2.2.2) :=
    Code.primrec_evaln_list.comp <| Primrec.fst.pair <|
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair <|
        ((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.snd)).pair <|
          Primrec₂.natPair.comp
            (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  exact (Primrec.option_bind hev
    (Primrec.decode₂.comp (Code.Halt.primrec_output.comp Primrec.snd)).to₂).of_eq fun _ => rfl

private theorem evalBit_eq_of_eqOn {l₁ l₂ : List ℕ} {e s i j : ℕ}
    (h : ∀ z < s, l₁[z]? = l₂[z]?) :
    evalBit l₁ e s i j = evalBit l₂ e s i j := by
  simp only [evalBit, Code.evaln_eq_of_eqOn (fun z hz => h z (Set.mem_Iio.1 hz))]

private theorem evalBit_mono {l₁ l₂ : List ℕ} {e s₁ s₂ i j : ℕ} {b : Bool}
    (hs : s₁ ≤ s₂) (h : ∀ z < s₁, l₁[z]? = l₂[z]?) (hb : evalBit l₁ e s₁ i j = some b) :
    evalBit l₂ e s₂ i j = some b := by
  rw [evalBit, Option.bind_eq_some_iff] at hb ⊢
  obtain ⟨d, hd, hdb⟩ := hb
  have hd' : Code.evaln (fun z => l₂[z]?) s₁ (ofNat Code e) (Nat.pair i j) = some d := by
    rwa [← Code.evaln_eq_of_eqOn (fun z hz => h z (Set.mem_Iio.1 hz))]
  exact ⟨d, Code.evaln_mono hs hd', hdb⟩

private theorem evalBit_zero (l : List ℕ) (e i j : ℕ) : evalBit l e 0 i j = none := by
  simp [evalBit]

private theorem evalBit_eq_some_iff {l : List ℕ} {e s i j : ℕ} {b : Bool} :
    evalBit l e s i j = some b ↔
      ∃ d, Code.evaln (fun z => l[z]?) s (ofNat Code e) (Nat.pair i j) = some d ∧
        d.output = encode b := by
  rw [evalBit, Option.bind_eq_some_iff]
  simp [Encodable.decode₂_eq_some, eq_comm]

private theorem evalBit_range_map_eq_some_iff {Y : Set ℕ} {k e s i j : ℕ} {b : Bool}
    (hsk : s ≤ k) :
    evalBit ((List.range k).map (Y.indicator 1)) e s i j = some b ↔
      ∃ d, Code.evaln (Code.setAnswers Y) s (ofNat Code e) (Nat.pair i j) = some d ∧
        d.output = encode b := by
  have heq : evalBit ((List.range k).map (Y.indicator 1)) e s i j =
      evalBit ((List.range s).map (Y.indicator 1)) e s i j :=
    evalBit_eq_of_eqOn fun z hz => (List.getElem?_map_range_eq_of_le _ hsk hz).symm
  have hset : Code.setAnswers Y = fun z => some (Y.indicator 1 z) :=
    funext fun z => Code.setAnswers_apply Y z
  rw [heq, evalBit_eq_some_iff, Code.evaln_range_map, hset]

private theorem evalBit_range_map_sound {Y : Set ℕ} {k e s i j : ℕ} {b : Bool}
    (hsk : s ≤ k) (hb : evalBit ((List.range k).map (Y.indicator 1)) e s i j = some b) :
    encode b ∈ Code.eval Y.oracle (ofNat Code e) (Nat.pair i j) := by
  obtain ⟨d, hd, hout⟩ := (evalBit_range_map_eq_some_iff hsk).1 hb
  exact hout ▸ Code.evaln_sound hd fun z _ y hy => by
    simp only [Code.setAnswers_apply, Option.some.injEq] at hy
    simp [Set.oracle_apply, hy]

/-! ### Stage acceptance and frontier advancement -/

/-- Test whether at stage `s` against oracle prefix `l`, program `e` has halted with `{0, 1}`
outputs on all pairs `(i, j)` with `i, j ≤ k`, forming a linear order on the accepted elements
`{i ≤ k | evalBit l e s i i = some true}`. -/
private def canAdvance (l : List ℕ) (e s k : ℕ) : Bool :=
  let r := List.range (k + 1)
  r.all fun i => r.all fun j =>
    (evalBit l e s i j).isSome &&
    (!(evalBit l e s i i == some true) || !(evalBit l e s j j == some true) ||
      (((evalBit l e s i j == some true) || (evalBit l e s j i == some true)) &&
       (!(evalBit l e s i j == some true) || !(evalBit l e s j i == some true) || i == j) &&
       r.all fun t =>
         !(evalBit l e s t t == some true) ||
         !(evalBit l e s i j == some true) ||
         !(evalBit l e s j t == some true) ||
         (evalBit l e s i t == some true)))

private theorem evalBit_isTrue_primrec {α : Type} [Primcodable α]
    {l : α → List ℕ} {e s i j : α → ℕ}
    (hl : Primrec l) (he : Primrec e) (hs : Primrec s) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun a => evalBit (l a) (e a) (s a) (i a) (j a) == some true := by
  have hbeq_eq : ∀ o : Option Bool, (o == some true) = decide (o = some true) := by
    rintro (_ | _ | _) <;> rfl
  exact (Primrec.eq.decide.comp
    (primrec_evalBit.comp (hl.pair (he.pair (hs.pair (hi.pair hj)))))
    (Primrec.const (some true))).of_eq fun a => (hbeq_eq _).symm

private theorem primrec_canAdvance_trans :
    Primrec fun q : ((List ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ =>
      (List.range (q.1.1.2.2.2 + 1)).all fun t =>
        !(evalBit q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 t t == some true) ||
        !(evalBit q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.2 q.2 == some true) ||
        !(evalBit q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.2 t == some true) ||
        (evalBit q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.2 t == some true) := by
  have hl : Primrec fun q : (((List ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have he : Primrec fun q : (((List ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have hs : Primrec fun q : (((List ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
  have hi : Primrec fun q : (((List ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hj : Primrec fun q : (((List ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hr : Primrec fun q : ((List ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ => List.range (q.1.1.2.2.2 + 1) :=
    Primrec.list_range.comp (Primrec.succ.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))
  exact Primrec.list_all hr <| .mk <|
    Primrec.or.comp (Primrec.or.comp (Primrec.or.comp
      (Primrec.not.comp (evalBit_isTrue_primrec hl he hs Primrec.snd Primrec.snd))
      (Primrec.not.comp (evalBit_isTrue_primrec hl he hs hi hj)))
      (Primrec.not.comp (evalBit_isTrue_primrec hl he hs hj Primrec.snd)))
      (evalBit_isTrue_primrec hl he hs hi Primrec.snd)

private theorem primrec_canAdvance :
    Primrec fun p : List ℕ × ℕ × ℕ × ℕ => canAdvance p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hl : Primrec fun q : ((List ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ => q.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have he : Primrec fun q : ((List ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ => q.1.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hs : Primrec fun q : ((List ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ => q.1.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have hi : Primrec fun q : ((List ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ => q.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hj : Primrec fun q : ((List ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ => q.2 := Primrec.snd
  have hr : Primrec fun p : List ℕ × ℕ × ℕ × ℕ => List.range (p.2.2.2 + 1) :=
    Primrec.list_range.comp (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hbody := Primrec.and.comp
    (Primrec.option_isSome.comp
      (primrec_evalBit.comp (hl.pair (he.pair (hs.pair (hi.pair hj)))))) <|
    Primrec.or.comp (Primrec.or.comp
      (Primrec.not.comp (evalBit_isTrue_primrec hl he hs hi hi))
      (Primrec.not.comp (evalBit_isTrue_primrec hl he hs hj hj))) <|
    Primrec.and.comp (Primrec.and.comp
      (Primrec.or.comp (evalBit_isTrue_primrec hl he hs hi hj)
        (evalBit_isTrue_primrec hl he hs hj hi))
      (Primrec.or.comp (Primrec.or.comp
        (Primrec.not.comp (evalBit_isTrue_primrec hl he hs hi hj))
        (Primrec.not.comp (evalBit_isTrue_primrec hl he hs hj hi)))
        (Primrec.beq.comp hi hj)))
      primrec_canAdvance_trans
  exact (Primrec.list_all hr (Primrec.list_all (hr.comp Primrec.fst) hbody.to₂).to₂).of_eq
    fun _ => rfl

private theorem canAdvance_eq_of_eqOn {l₁ l₂ : List ℕ} {e s k : ℕ}
    (h : ∀ z < s, l₁[z]? = l₂[z]?) :
    canAdvance l₁ e s k = canAdvance l₂ e s k := by
  simp only [canAdvance, evalBit_eq_of_eqOn h]

private theorem canAdvance_zero (l : List ℕ) (e k : ℕ) : canAdvance l e 0 k = false := by
  simp only [canAdvance, evalBit_zero, Option.isSome_none, Bool.false_and,
    List.all_eq_false, List.mem_range, Nat.lt_succ_iff]
  exact ⟨0, Nat.zero_le k, fun h => by
    have := List.all_eq_true.1 h 0 (List.mem_range.2 (Nat.zero_lt_succ k))
    exact Bool.false_ne_true this⟩

private theorem canAdvance_eq_true_iff {l : List ℕ} {e s k : ℕ} :
    canAdvance l e s k = true ↔
      (∀ i ≤ k, ∀ j ≤ k, (evalBit l e s i j).isSome = true) ∧
      (∀ i ≤ k, ∀ j ≤ k,
        evalBit l e s i i = some true → evalBit l e s j j = some true →
          evalBit l e s i j = some true ∨ evalBit l e s j i = some true) ∧
      (∀ i ≤ k, ∀ j ≤ k,
        evalBit l e s i i = some true → evalBit l e s j j = some true →
          evalBit l e s i j = some true → evalBit l e s j i = some true → i = j) ∧
      (∀ i ≤ k, ∀ j ≤ k, ∀ t ≤ k,
        evalBit l e s i i = some true → evalBit l e s j j = some true →
        evalBit l e s t t = some true →
        evalBit l e s i j = some true → evalBit l e s j t = some true →
          evalBit l e s i t = some true) := by
  simp only [canAdvance, List.all_eq_true, List.mem_range, Nat.lt_succ_iff,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne]
  constructor
  · intro h
    refine ⟨fun i hi j hj => (h i hi j hj).1,
      fun i hi j hj hii hjj => by rcases (h i hi j hj).2 with (h1 | h2) | h3 <;> simp_all,
      fun i hi j hj hii hjj hij hji => by
        rcases (h i hi j hj).2 with (h1 | h2) | ⟨⟨_, hanti⟩, _⟩ <;> simp_all,
      fun i hi j hj t ht hii hjj htt hij hjt => by
        rcases (h i hi j hj).2 with (h1 | h2) | ⟨_, htr⟩
        · exact (h1 hii).elim
        · exact (h2 hjj).elim
        · have := htr t ht; simp_all⟩
  · rintro ⟨hsome, htot, hanti, htrans⟩ i hi j hj
    refine ⟨hsome i hi j hj, ?_⟩
    by_cases hii : evalBit l e s i i = some true <;> by_cases hjj : evalBit l e s j j = some true
    · refine Or.inr ⟨⟨htot i hi j hj hii hjj, ?_⟩, fun t ht => ?_⟩
      · by_cases hij : evalBit l e s i j = some true <;>
          by_cases hji : evalBit l e s j i = some true
        · exact Or.inr (hanti i hi j hj hii hjj hij hji)
        · exact Or.inl (Or.inr hji)
        · exact Or.inl (Or.inl hij)
        · exact Or.inl (Or.inl hij)
      · by_cases htt : evalBit l e s t t = some true <;>
          by_cases hij : evalBit l e s i j = some true <;>
          by_cases hjt : evalBit l e s j t = some true
        · exact Or.inr (htrans i hi j hj t ht hii hjj htt hij hjt)
        all_goals simp_all
    · exact Or.inl (Or.inr hjj)
    · exact Or.inl (Or.inl hii)
    · exact Or.inl (Or.inl hii)

private theorem canAdvance_mono {l₁ l₂ : List ℕ} {e s₁ s₂ k : ℕ}
    (hs : s₁ ≤ s₂) (h : ∀ z < s₁, l₁[z]? = l₂[z]?)
    (hc : canAdvance l₁ e s₁ k = true) :
    (∀ i ≤ k, ∀ j ≤ k, evalBit l₂ e s₂ i j = evalBit l₁ e s₁ i j) ∧
      canAdvance l₂ e s₂ k = true := by
  have hsome := (canAdvance_eq_true_iff.1 hc).1
  have heq : ∀ i ≤ k, ∀ j ≤ k, evalBit l₂ e s₂ i j = evalBit l₁ e s₁ i j := by
    intro i hi j hj
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hsome i hi j hj)
    rw [hb, evalBit_mono hs h hb]
  refine ⟨heq, canAdvance_eq_true_iff.2 ?_⟩
  obtain ⟨_, htot, hanti, htrans⟩ := canAdvance_eq_true_iff.1 hc
  refine ⟨fun i hi j hj => ?_, fun i hi j hj hii hjj => ?_,
    fun i hi j hj hii hjj hij hji => ?_, fun i hi j hj t ht hii hjj htt hij hjt => ?_⟩
  · rw [heq i hi j hj]; exact hsome i hi j hj
  · rw [heq i hi i hi] at hii; rw [heq j hj j hj] at hjj
    rw [heq i hi j hj, heq j hj i hi]; exact htot i hi j hj hii hjj
  · rw [heq i hi i hi] at hii; rw [heq j hj j hj] at hjj
    rw [heq i hi j hj] at hij; rw [heq j hj i hi] at hji
    exact hanti i hi j hj hii hjj hij hji
  · rw [heq i hi i hi] at hii; rw [heq j hj j hj] at hjj; rw [heq t ht t ht] at htt
    rw [heq i hi j hj] at hij; rw [heq j hj t ht] at hjt; rw [heq i hi t ht]
    exact htrans i hi j hj t ht hii hjj htt hij hjt

/-- The frontier at stage `s`: the next candidate element to be checked against `{0, …, k}`. -/
private def frontier (l : List ℕ) (e : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 =>
    let k := frontier l e s
    if canAdvance l e s k then k + 1 else k

private theorem primrec_frontier :
    Primrec fun p : List ℕ × ℕ × ℕ => frontier p.1 p.2.1 p.2.2 := by
  have hstep : Primrec fun x : (List ℕ × ℕ × ℕ) × (ℕ × ℕ) =>
      if canAdvance x.1.1 x.1.2.1 x.2.1 x.2.2 then x.2.2 + 1 else x.2.2 :=
    Primrec.ite
      (Primrec.eq.comp
        (primrec_canAdvance.comp
          ((Primrec.fst.comp Primrec.fst).pair
            ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
              ((Primrec.fst.comp Primrec.snd).pair (Primrec.snd.comp Primrec.snd)))))
        (Primrec.const true))
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  exact (Primrec.nat_rec' (f := fun p : List ℕ × ℕ × ℕ => p.2.2)
    (g := fun _ => 0)
    (h := fun p q => if canAdvance p.1 p.2.1 q.1 q.2 then q.2 + 1 else q.2)
    (Primrec.snd.comp Primrec.snd) (Primrec.const 0) hstep.to₂).of_eq
    fun ⟨l, e, s⟩ => by
      induction s with
      | zero => rfl
      | succ s ih => simp [frontier, ih]

private theorem frontier_eq_of_eqOn {l₁ l₂ : List ℕ} {e s : ℕ}
    (h : ∀ z < s, l₁[z]? = l₂[z]?) :
    frontier l₁ e s = frontier l₂ e s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have h' : ∀ z < s, l₁[z]? = l₂[z]? := fun z hz => h z (Nat.lt_succ_of_lt hz)
    simp only [frontier, ih h', canAdvance_eq_of_eqOn h']

private theorem frontier_mono {l : List ℕ} {e s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    frontier l e s₁ ≤ frontier l e s₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    simp only [frontier]
    split_ifs <;> omega

private theorem frontier_lt_of_canAdvance {l : List ℕ} {e s₁ s₂ : ℕ}
    (hc : canAdvance l e s₁ (frontier l e s₁) = true) (h : s₁ < s₂) :
    frontier l e s₁ < frontier l e s₂ := by
  have h1 : frontier l e (s₁ + 1) = frontier l e s₁ + 1 := by simp [frontier, hc]
  have h2 := frontier_mono (l := l) (e := e) (Nat.succ_le_of_lt h)
  rw [h1] at h2
  omega

/-! ### Public finite-prefix decision functions -/

/-- Primitive recursive test for whether stage `s` belongs to the domain of `L_e^Y`, reading only
the finite oracle prefix `l` of length `s`. -/
def memBool (l : List ℕ) (e s : ℕ) : Bool :=
  let k := frontier l e s
  canAdvance l e s k && (evalBit l e s k k == some true)

/-- Primitive recursive test for whether `a ≤ b` in `L_e^Y`, reading only the finite oracle
prefix `l` of length `max a b`. -/
def leBool (l : List ℕ) (e a b : ℕ) : Bool :=
  memBool l e a && memBool l e b &&
    (evalBit l e (max a b) (frontier l e a) (frontier l e b) == some true)

/-- `memBool` is primitive recursive in the oracle prefix, program index, and stage. -/
theorem primrec_memBool :
    Primrec fun p : List ℕ × ℕ × ℕ => memBool p.1 p.2.1 p.2.2 := by
  have hl : Primrec fun p : List ℕ × ℕ × ℕ => p.1 := Primrec.fst
  have he : Primrec fun p : List ℕ × ℕ × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
  have hs : Primrec fun p : List ℕ × ℕ × ℕ => p.2.2 := Primrec.snd.comp Primrec.snd
  have hk : Primrec fun p : List ℕ × ℕ × ℕ => frontier p.1 p.2.1 p.2.2 := primrec_frontier
  have hca := primrec_canAdvance.comp (hl.pair (he.pair (hs.pair hk)))
  have hbit := evalBit_isTrue_primrec hl he hs hk hk
  exact (Primrec.and.comp hca hbit).of_eq fun _ => rfl

/-- `leBool` is primitive recursive in the oracle prefix, program index, and two elements. -/
theorem primrec_leBool :
    Primrec fun p : List ℕ × ℕ × ℕ × ℕ => leBool p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hl : Primrec fun p : List ℕ × ℕ × ℕ × ℕ => p.1 := Primrec.fst
  have he : Primrec fun p : List ℕ × ℕ × ℕ × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
  have ha : Primrec fun p : List ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hb : Primrec fun p : List ℕ × ℕ × ℕ × ℕ => p.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hma := primrec_memBool.comp (hl.pair (he.pair ha))
  have hmb := primrec_memBool.comp (hl.pair (he.pair hb))
  have hfa := primrec_frontier.comp (hl.pair (he.pair ha))
  have hfb := primrec_frontier.comp (hl.pair (he.pair hb))
  have hbit := evalBit_isTrue_primrec hl he (Primrec.nat_max.comp ha hb) hfa hfb
  exact (Primrec.and.comp (Primrec.and.comp hma hmb) hbit).of_eq fun _ => rfl

/-- `memBool l e s` depends only on the first `s` entries of `l`. -/
theorem memBool_eq_of_eqOn {l₁ l₂ : List ℕ} {e s : ℕ} (h : ∀ z < s, l₁[z]? = l₂[z]?) :
    memBool l₁ e s = memBool l₂ e s := by
  simp only [memBool, frontier_eq_of_eqOn h, canAdvance_eq_of_eqOn h, evalBit_eq_of_eqOn h]

/-- `leBool l e a b` depends only on the first `max a b` entries of `l`. -/
theorem leBool_eq_of_eqOn {l₁ l₂ : List ℕ} {e a b : ℕ}
    (h : ∀ z < max a b, l₁[z]? = l₂[z]?) :
    leBool l₁ e a b = leBool l₂ e a b := by
  have ha : ∀ z < a, l₁[z]? = l₂[z]? := fun z hz => h z (hz.trans_le (le_max_left a b))
  have hb : ∀ z < b, l₁[z]? = l₂[z]? := fun z hz => h z (hz.trans_le (le_max_right a b))
  simp only [leBool, memBool_eq_of_eqOn ha, memBool_eq_of_eqOn hb,
    frontier_eq_of_eqOn ha, frontier_eq_of_eqOn hb, evalBit_eq_of_eqOn h]

/-- On the diagonal, `leBool` coincides with `memBool`. -/
@[simp]
theorem leBool_self (l : List ℕ) (e a : ℕ) : leBool l e a a = memBool l e a := by
  simp only [leBool, memBool, max_self, Bool.and_self]
  cases canAdvance l e a (frontier l e a) <;>
    cases (evalBit l e a (frontier l e a) (frontier l e a) == some true) <;> rfl

/-! ### The indexed linear order `L_e^Y` -/

/-- The domain of the `e`-th `Y`-computable linear order `L_e^Y`. -/
def domain (Y : Set ℕ) (e : ℕ) : Set ℕ :=
  {s | memBool ((List.range s).map (Y.indicator 1)) e s = true}

/-- The non-strict order relation of `L_e^Y`. -/
def le (Y : Set ℕ) (e a b : ℕ) : Prop :=
  leBool ((List.range (max a b)).map (Y.indicator 1)) e a b = true

/-- The strict order relation of `L_e^Y`. -/
def lt (Y : Set ℕ) (e a b : ℕ) : Prop :=
  le Y e a b ∧ a ≠ b

variable {Y : Set ℕ} {e a b c : ℕ}

/-- `memBool` on any oracle prefix of length at least `s` decides membership in `domain Y e`. -/
theorem memBool_range_map_iff {k s : ℕ} (hsk : s ≤ k) :
    memBool ((List.range k).map (Y.indicator 1)) e s = true ↔ s ∈ domain Y e := by
  rw [domain, Set.mem_ofPred_eq, memBool_eq_of_eqOn fun z hz =>
    (List.getElem?_map_range_eq_of_le _ hsk hz).symm]

/-- `leBool` on any oracle prefix of length at least `max a b` decides `le Y e a b`. -/
theorem leBool_range_map_iff {k : ℕ} (hk : max a b ≤ k) :
    leBool ((List.range k).map (Y.indicator 1)) e a b = true ↔ le Y e a b := by
  rw [le, leBool_eq_of_eqOn fun z hz =>
    (List.getElem?_map_range_eq_of_le _ hk hz).symm]

private theorem le_iff_unpack {k : ℕ} (hk : max a b ≤ k) :
    let l := (List.range k).map (Y.indicator (1 : ℕ → ℕ))
    le Y e a b ↔ a ∈ domain Y e ∧ b ∈ domain Y e ∧
      evalBit l e (max a b) (frontier l e a) (frontier l e b) = some true := by
  rw [← leBool_range_map_iff hk, leBool]
  simp only [Bool.and_eq_true, beq_iff_eq, memBool_range_map_iff ((le_max_left a b).trans hk),
    memBool_range_map_iff ((le_max_right a b).trans hk), and_assoc]

private theorem mem_domain_unpack {k s : ℕ} (hsk : s ≤ k) :
    let l := (List.range k).map (Y.indicator (1 : ℕ → ℕ))
    s ∈ domain Y e ↔ canAdvance l e s (frontier l e s) = true ∧
      evalBit l e s (frontier l e s) (frontier l e s) = some true := by
  rw [← memBool_range_map_iff hsk, memBool]
  simp only [Bool.and_eq_true, beq_iff_eq]

/-- A pair `(a, b)` satisfies `le Y e a b` on the diagonal iff `a ∈ domain Y e`. -/
@[simp]
theorem le_self_iff : le Y e a a ↔ a ∈ domain Y e := by
  simp [le, domain]

/-- The left argument of `le Y e` lies in `domain Y e`. -/
theorem mem_domain_of_le_left (h : le Y e a b) : a ∈ domain Y e :=
  ((le_iff_unpack le_rfl).1 h).1

/-- The right argument of `le Y e` lies in `domain Y e`. -/
theorem mem_domain_of_le_right (h : le Y e a b) : b ∈ domain Y e :=
  ((le_iff_unpack le_rfl).1 h).2.1

/-- `lt Y e a b` unfolds to `le Y e a b ∧ a ≠ b`. -/
theorem lt_iff_le_and_ne : lt Y e a b ↔ le Y e a b ∧ a ≠ b :=
  Iff.rfl

/-- The left argument of `lt Y e` lies in `domain Y e`. -/
theorem mem_domain_of_lt_left (h : lt Y e a b) : a ∈ domain Y e :=
  mem_domain_of_le_left h.1

/-- The right argument of `lt Y e` lies in `domain Y e`. -/
theorem mem_domain_of_lt_right (h : lt Y e a b) : b ∈ domain Y e :=
  mem_domain_of_le_right h.1

/-- Stage `0` never enters `domain Y e`. -/
@[simp]
theorem zero_notMem_domain : 0 ∉ domain Y e := by
  simp [domain, memBool, canAdvance_zero]

private theorem canAdvance_of_mem_domain {k s : ℕ} (hsk : s ≤ k) (hs : s ∈ domain Y e) :
    let l := (List.range k).map (Y.indicator (1 : ℕ → ℕ))
    canAdvance l e s (frontier l e s) = true :=
  ((mem_domain_unpack hsk).1 hs).1

private theorem evalBit_diag_of_mem_domain {k s : ℕ} (hsk : s ≤ k) (hs : s ∈ domain Y e) :
    let l := (List.range k).map (Y.indicator (1 : ℕ → ℕ))
    evalBit l e k (frontier l e s) (frontier l e s) = some true :=
  evalBit_mono hsk (fun _ _ => rfl) ((mem_domain_unpack hsk).1 hs).2

private theorem canAdvance_max {l : List ℕ} {e a b : ℕ}
    (ha : canAdvance l e a (frontier l e a) = true)
    (hb : canAdvance l e b (frontier l e b) = true) :
    canAdvance l e (max a b) (frontier l e (max a b)) = true :=
  max_ind (motive := fun m => canAdvance l e m (frontier l e m) = true)
    (fun _ => ha) (fun _ => hb)

/-- Antisymmetry of `le Y e`. -/
theorem le_antisymm (hab : le Y e a b) (hba : le Y e b a) : a = b := by
  set k := max a b
  let l := (List.range k).map (Y.indicator (1 : ℕ → ℕ))
  obtain ⟨ha, hb, heab⟩ := (le_iff_unpack (k := k) le_rfl).1 hab
  obtain ⟨_, _, heba⟩ := (le_iff_unpack (k := k) (by omega)).1 hba
  rw [max_comm] at heba
  have hca : canAdvance l e a (frontier l e a) = true :=
    canAdvance_of_mem_domain (le_max_left a b) ha
  have hcb : canAdvance l e b (frontier l e b) = true :=
    canAdvance_of_mem_domain (le_max_right a b) hb
  have hf_eq : frontier l e a = frontier l e b :=
    (canAdvance_eq_true_iff.1 (canAdvance_max hca hcb)).2.2.1
      _ (frontier_mono (le_max_left a b)) _ (frontier_mono (le_max_right a b))
      (evalBit_diag_of_mem_domain (le_max_left a b) ha)
      (evalBit_diag_of_mem_domain (le_max_right a b) hb)
      heab heba
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd hf_eq (frontier_lt_of_canAdvance hca hlt).ne
  · rfl
  · exact absurd hf_eq (frontier_lt_of_canAdvance hcb hgt).ne'

/-- Transitivity of `le Y e`. -/
theorem le_trans (hab : le Y e a b) (hbc : le Y e b c) : le Y e a c := by
  set k := max (max a b) c
  let l := (List.range k).map (Y.indicator (1 : ℕ → ℕ))
  have hak : a ≤ k := (le_max_left a b).trans (le_max_left _ _)
  have hbk : b ≤ k := (le_max_right a b).trans (le_max_left _ _)
  have hck' : c ≤ k := le_max_right _ _
  obtain ⟨ha, hb, heab⟩ := (le_iff_unpack (k := k) (le_max_left _ _)).1 hab
  obtain ⟨_, hc, hebc⟩ := (le_iff_unpack (k := k) (max_le hbk hck')).1 hbc
  have hca : canAdvance l e a (frontier l e a) = true := canAdvance_of_mem_domain hak ha
  have hcb : canAdvance l e b (frontier l e b) = true := canAdvance_of_mem_domain hbk hb
  have hcc : canAdvance l e c (frontier l e c) = true := canAdvance_of_mem_domain hck' hc
  have hck : canAdvance l e k (frontier l e k) = true :=
    canAdvance_max (canAdvance_max hca hcb) hcc
  have heac : evalBit l e k (frontier l e a) (frontier l e c) = some true :=
    (canAdvance_eq_true_iff.1 hck).2.2.2 _ (frontier_mono hak) _ (frontier_mono hbk)
      _ (frontier_mono hck')
      (evalBit_diag_of_mem_domain hak ha) (evalBit_diag_of_mem_domain hbk hb)
      (evalBit_diag_of_mem_domain hck' hc)
      (evalBit_mono (le_max_left _ _) (fun _ _ => rfl) heab)
      (evalBit_mono (max_le hbk hck') (fun _ _ => rfl) hebc)
  refine (le_iff_unpack (k := k) (max_le hak hck')).2 ⟨ha, hc, ?_⟩
  have hsome : (evalBit l e (max a c) (frontier l e a) (frontier l e c)).isSome = true :=
    (canAdvance_eq_true_iff.1 (canAdvance_max hca hcc)).1
      _ (frontier_mono (le_max_left a c)) _ (frontier_mono (le_max_right a c))
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 hsome
  have := evalBit_mono (max_le hak hck') (fun _ _ => rfl) hb'
  rw [heac, Option.some.injEq] at this
  exact this ▸ hb'

/-- Totality of `le Y e` on `domain Y e`. -/
theorem le_total_of_mem (ha : a ∈ domain Y e) (hb : b ∈ domain Y e) :
    le Y e a b ∨ le Y e b a := by
  set k := max a b
  let l := (List.range k).map (Y.indicator (1 : ℕ → ℕ))
  have hck : canAdvance l e k (frontier l e k) = true :=
    canAdvance_max (canAdvance_of_mem_domain (le_max_left a b) ha)
      (canAdvance_of_mem_domain (le_max_right a b) hb)
  rcases (canAdvance_eq_true_iff.1 hck).2.1 _ (frontier_mono (le_max_left a b))
    _ (frontier_mono (le_max_right a b))
    (evalBit_diag_of_mem_domain (le_max_left a b) ha)
    (evalBit_diag_of_mem_domain (le_max_right a b) hb) with hab | hba
  · exact Or.inl ((le_iff_unpack le_rfl).2 ⟨ha, hb, hab⟩)
  · exact Or.inr ((le_iff_unpack (k := k) (by rw [max_comm])).2 ⟨hb, ha, by rwa [max_comm]⟩)

/-- `lt Y e` coincides with the strict part of `le Y e`. -/
theorem lt_iff_le_not_ge : lt Y e a b ↔ le Y e a b ∧ ¬ le Y e b a := by
  refine ⟨fun ⟨hab, hne⟩ => ⟨hab, fun hba => hne (le_antisymm hab hba)⟩,
    fun ⟨hab, hnba⟩ => ⟨hab, fun h => hnba (h ▸ hab)⟩⟩

/-! ### Bundled carrier with `LinearOrder` -/

/-- The carrier of the `e`-th `Y`-computable linear order `L_e^Y`. Wrapped as a structure so its
`LinearOrder` instance does not collide with `Subtype ℕ`. -/
@[ext]
structure Elem (Y : Set ℕ) (e : ℕ) : Type where
  /-- The underlying stage index in `ℕ`. -/
  val : ℕ
  /-- Membership of `val` in `domain Y e`. -/
  mem : val ∈ domain Y e

noncomputable instance (Y : Set ℕ) (e : ℕ) : LinearOrder (Elem Y e) :=
  { le := fun x y => le Y e x.val y.val
    lt := fun x y => lt Y e x.val y.val
    le_refl := fun x => le_self_iff.2 x.mem
    le_trans := fun _ _ _ => le_trans
    le_antisymm := fun _ _ h₁ h₂ => Elem.ext (le_antisymm h₁ h₂)
    le_total := fun x y => le_total_of_mem x.mem y.mem
    lt_iff_le_not_ge := fun _ _ => lt_iff_le_not_ge
    toDecidableLE := Classical.decRel _ }

/-- Ordering on `Elem Y e` is `ComputableLinearOrder.le Y e`. -/
@[simp]
theorem Elem.le_iff {x y : Elem Y e} : x ≤ y ↔ le Y e x.val y.val :=
  Iff.rfl

/-- Strict ordering on `Elem Y e` is `ComputableLinearOrder.lt Y e`. -/
@[simp]
theorem Elem.lt_iff {x y : Elem Y e} : x < y ↔ lt Y e x.val y.val :=
  Iff.rfl

/-- Well-foundedness of `Elem Y e` agrees with well-foundedness of `lt Y e` on `domain Y e`. -/
theorem Elem.wellFounded_lt_iff :
    WellFounded ((· < ·) : Elem Y e → Elem Y e → Prop) ↔
      WellFounded (fun x y : domain Y e => lt Y e x.val y.val) := by
  let f : Elem Y e ≃ domain Y e :=
    { toFun := fun x => ⟨x.val, x.mem⟩
      invFun := fun x => ⟨x.val, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨fun h => InvImage.wf f.symm h, fun h => InvImage.wf f h⟩

/-! ### Uniform computability of `L_e^Y` -/

open Classical in
/-- One oracle program uniformly computes `le Y e a b` from `Y` on input
`Nat.pair e (Nat.pair a b)`. -/
theorem exists_code_le :
    ∃ c : Code, ∀ (Y : Set ℕ) (e a b : ℕ),
      Code.eval Y.oracle c (Nat.pair e (Nat.pair a b)) =
        Part.some (if le Y e a b then 1 else 0) := by
  let bnd : ℕ → ℕ := fun n => max n.unpair.2.unpair.1 n.unpair.2.unpair.2
  let g : ℕ → List ℕ → ℕ := fun n l =>
    encode (leBool l n.unpair.1 n.unpair.2.unpair.1 n.unpair.2.unpair.2)
  have harg : Primrec fun n : ℕ => n.unpair.2.unpair :=
    Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
  have hbnd : Primrec bnd :=
    Primrec.nat_max.comp (Primrec.fst.comp harg) (Primrec.snd.comp harg)
  have hg : Primrec₂ g :=
    Primrec.encode.comp <| primrec_leBool.comp <|
      Primrec.snd.pair <|
        (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)).pair <|
          (Primrec.fst.comp (harg.comp Primrec.fst)).pair
            (Primrec.snd.comp (harg.comp Primrec.fst))
  obtain ⟨c, hc⟩ := Code.exists_code_answers_apply_bound hbnd hg
  refine ⟨c, fun Y e a b => ?_⟩
  rw [Y.oracle_eq_indicator, hc]
  simp only [bnd, g, Nat.unpair_pair, le]
  by_cases h : leBool ((List.range (max a b)).map (Y.indicator 1)) e a b = true <;> simp [h]

open Classical in
/-- One oracle program uniformly computes membership in `domain Y e` from `Y` on input
`Nat.pair e a`. -/
theorem exists_code_mem :
    ∃ c : Code, ∀ (Y : Set ℕ) (e a : ℕ),
      Code.eval Y.oracle c (Nat.pair e a) =
        Part.some (if a ∈ domain Y e then 1 else 0) := by
  obtain ⟨cle, hcle⟩ := exists_code_le
  obtain ⟨arg, harg⟩ := Code.exists_code_of_computable
    (g := fun n : ℕ => Nat.pair n.unpair.1 (Nat.pair n.unpair.2 n.unpair.2))
    (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.unpair)
        (Primrec.snd.comp Primrec.unpair))).to_comp
  refine ⟨Code.comp cle arg, fun Y e a => ?_⟩
  rw [Code.eval_comp, harg]
  exact (Part.bind_some _ _).trans (by simp only [Nat.unpair_pair, hcle, le_self_iff])

open Classical in
/-- One oracle program uniformly computes `lt Y e a b` from `Y` on input
`Nat.pair e (Nat.pair a b)`. -/
theorem exists_code_lt :
    ∃ c : Code, ∀ (Y : Set ℕ) (e a b : ℕ),
      Code.eval Y.oracle c (Nat.pair e (Nat.pair a b)) =
        Part.some (if lt Y e a b then 1 else 0) := by
  obtain ⟨cle, hcle⟩ := exists_code_le
  have harg : Primrec fun n : ℕ => n.unpair.2.unpair :=
    Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
  obtain ⟨neq, hneq⟩ := Code.exists_code_of_computable
    (g := fun n : ℕ => encode (!(n.unpair.2.unpair.1 == n.unpair.2.unpair.2)))
    (Primrec.encode.comp
      (Primrec.not.comp (Primrec.beq.comp (Primrec.fst.comp harg) (Primrec.snd.comp harg)))).to_comp
  refine ⟨Code.boolAnd cle neq, fun Y e a b => ?_⟩
  rw [Code.eval_boolAnd Y.oracle cle neq _ (decide (le Y e a b)) (!(a == b))
    (by rw [hcle]; by_cases h : le Y e a b <;> simp [h])
    (by rw [hneq]; simp)]
  by_cases h1 : le Y e a b <;> by_cases h2 : a = b <;>
    simp [lt_iff_le_and_ne, h1, h2, ← encode_true]

/-! ### Universality (Montalbán, Lemma I.29) -/

/-- `e` is a valid code for a `Y`-computable linear order when `ofNat Code e` relative to `Y`
is total and `{0, 1}`-valued on pairs, and the relation `1 ∈ eval (Nat.pair i j)` is a linear
order on its diagonal `{i | 1 ∈ eval (Nat.pair i i)}`. -/
def IsLinearOrderCode (Y : Set ℕ) (e : ℕ) : Prop :=
  let R i j := 1 ∈ Code.eval Y.oracle (ofNat Code e) (Nat.pair i j)
  (∀ i j, ∃ b : Bool, encode b ∈ Code.eval Y.oracle (ofNat Code e) (Nat.pair i j)) ∧
  (∀ i j, R i i → R j j → R i j ∨ R j i) ∧
  (∀ i j, R i i → R j j → R i j → R j i → i = j) ∧
  (∀ i j t, R i i → R j j → R t t → R i j → R j t → R i t)

/-- Unfolding characterization of `IsLinearOrderCode`. -/
theorem isLinearOrderCode_iff {Y : Set ℕ} {e : ℕ} :
    IsLinearOrderCode Y e ↔
      let R i j := 1 ∈ Code.eval Y.oracle (ofNat Code e) (Nat.pair i j)
      (∀ i j, ∃ b : Bool, encode b ∈ Code.eval Y.oracle (ofNat Code e) (Nat.pair i j)) ∧
      (∀ i j, R i i → R j j → R i j ∨ R j i) ∧
      (∀ i j, R i i → R j j → R i j → R j i → i = j) ∧
      (∀ i j t, R i i → R j j → R t t → R i j → R j t → R i t) :=
  Iff.rfl

private theorem evalBit_mono_range {Y : Set ℕ} {s₁ s₂ i j : ℕ} {b : Bool}
    (hs : s₁ ≤ s₂) (hb : evalBit ((List.range s₁).map (Y.indicator 1)) e s₁ i j = some b) :
    evalBit ((List.range s₂).map (Y.indicator 1)) e s₂ i j = some b :=
  evalBit_mono hs (fun _ hz => List.getElem?_map_range_eq_of_le _ hs hz) hb

open Classical in
private theorem exists_evalBit_of_total {Y : Set ℕ}
    (htot : ∀ i j, ∃ b : Bool, encode b ∈ Code.eval Y.oracle (ofNat Code e) (Nat.pair i j))
    (m : ℕ) :
    ∃ s, ∀ i ≤ m, ∀ j ≤ m,
      evalBit ((List.range s).map (Y.indicator 1)) e s i j =
        some (decide (1 ∈ Code.eval Y.oracle (ofNat Code e) (Nat.pair i j))) := by
  have hev : ∀ i j, ∀ᶠ s in Filter.atTop,
      evalBit ((List.range s).map (Y.indicator 1)) e s i j =
        some (decide (1 ∈ Code.eval Y.oracle (ofNat Code e) (Nat.pair i j))) := by
    intro i j
    obtain ⟨b, hb⟩ := htot i j
    obtain ⟨s, d, hd, hout⟩ :=
      (Code.mem_eval_iff_exists_evaln (σ := Code.setAnswers Y)
        (fun z y => by simp [eq_comm])).1 hb
    have hb' : encode b = 1 ↔ 1 ∈ Code.eval Y.oracle (ofNat Code e) (Nat.pair i j) :=
      ⟨fun h => h ▸ hb, fun h => Part.mem_unique hb h⟩
    have hdec : decide (1 ∈ Code.eval Y.oracle (ofNat Code e) (Nat.pair i j)) = b := by
      cases b
      · rw [decide_eq_false_iff_not]; intro h1; exact absurd (hb'.2 h1) (by decide)
      · rw [decide_eq_true_eq]; exact hb'.1 rfl
    have hs : evalBit ((List.range s).map (Y.indicator 1)) e s i j =
        some (decide (1 ∈ Code.eval Y.oracle (ofNat Code e) (Nat.pair i j))) :=
      (evalBit_range_map_eq_some_iff le_rfl).2 ⟨d, hd, hdec.symm ▸ hout⟩
    exact Filter.eventually_atTop.2 ⟨s, fun t ht => evalBit_mono_range ht hs⟩
  have hall : ∀ᶠ s in Filter.atTop, ∀ i ∈ Finset.range (m + 1), ∀ j ∈ Finset.range (m + 1),
      evalBit ((List.range s).map (Y.indicator 1)) e s i j =
        some (decide (1 ∈ Code.eval Y.oracle (ofNat Code e) (Nat.pair i j))) :=
    (Filter.eventually_all_finset _).2 fun i _ =>
      (Filter.eventually_all_finset _).2 fun j _ => hev i j
  obtain ⟨s, hs⟩ := hall.exists
  exact ⟨s, fun i hi j hj =>
    hs i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
      j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))⟩

private theorem exists_canAdvance_of_isLinearOrderCode (he : IsLinearOrderCode Y e) (k : ℕ) :
    ∃ s, canAdvance ((List.range s).map (Y.indicator 1)) e s k = true := by
  classical
  obtain ⟨htot, hlin, hanti, htrans⟩ := he
  obtain ⟨s, hs⟩ := exists_evalBit_of_total htot k
  refine ⟨s, canAdvance_eq_true_iff.2 ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i hi j hj; simp [hs i hi j hj]
  · intro i hi j hj hii hjj
    simp only [hs i hi i hi, hs j hj j hj, hs i hi j hj, hs j hj i hi,
      Option.some.injEq, decide_eq_true_eq] at hii hjj ⊢
    exact hlin i j hii hjj
  · intro i hi j hj hii hjj hij hji
    simp only [hs i hi i hi, hs j hj j hj, hs i hi j hj, hs j hj i hi,
      Option.some.injEq, decide_eq_true_eq] at hii hjj hij hji
    exact hanti i j hii hjj hij hji
  · intro i hi j hj t ht hii hjj htt hij hjt
    simp only [hs i hi i hi, hs j hj j hj, hs t ht t ht, hs i hi j hj, hs j hj t ht, hs i hi t ht,
      Option.some.injEq, decide_eq_true_eq] at hii hjj htt hij hjt ⊢
    exact htrans i j t hii hjj htt hij hjt

private theorem frontier_range_map_succ (Y : Set ℕ) (e s : ℕ) :
    frontier ((List.range (s + 1)).map (Y.indicator 1)) e (s + 1) =
      if canAdvance ((List.range s).map (Y.indicator 1)) e s
          (frontier ((List.range s).map (Y.indicator 1)) e s)
      then frontier ((List.range s).map (Y.indicator 1)) e s + 1
      else frontier ((List.range s).map (Y.indicator 1)) e s := by
  have hagr : ∀ z < s,
      ((List.range (s + 1)).map (Y.indicator (1 : ℕ → ℕ)))[z]? =
        ((List.range s).map (Y.indicator 1))[z]? :=
    fun _ hz => (List.getElem?_map_range_eq_of_le _ (Nat.le_succ s) hz).symm
  simp only [frontier, frontier_eq_of_eqOn hagr, canAdvance_eq_of_eqOn hagr]

private theorem exists_frontier_eq_and_canAdvance_of_exists_ge {Y : Set ℕ} {e m : ℕ}
    (hgt : ∃ t, m + 1 ≤ frontier ((List.range t).map (Y.indicator 1)) e t) :
    ∃ s, frontier ((List.range s).map (Y.indicator 1)) e s = m ∧
      canAdvance ((List.range s).map (Y.indicator 1)) e s m = true ∧
      frontier ((List.range (s + 1)).map (Y.indicator 1)) e (s + 1) = m + 1 := by
  classical
  let t := Nat.find hgt
  have ht : m + 1 ≤ frontier ((List.range t).map (Y.indicator 1)) e t := Nat.find_spec hgt
  have ht_pos : 0 < t := Nat.pos_of_ne_zero fun h0 => by simp [h0, frontier] at ht
  set s := t - 1
  have hst : s + 1 = t := Nat.sub_add_cancel ht_pos
  have hprev : frontier ((List.range s).map (Y.indicator 1)) e s < m + 1 :=
    lt_of_not_ge (Nat.find_min hgt (Nat.sub_lt ht_pos Nat.one_pos))
  rw [← hst, frontier_range_map_succ] at ht
  split_ifs at ht with hca
  · have hfs : frontier ((List.range s).map (Y.indicator 1)) e s = m := by omega
    have hca' : canAdvance ((List.range s).map (Y.indicator 1)) e s m = true := by
      rwa [← hfs]
    refine ⟨s, hfs, hca', ?_⟩
    rw [frontier_range_map_succ, hfs, hca']
    simp
  · omega

private theorem exists_frontier_eq_stage (he : IsLinearOrderCode Y e) (m : ℕ) :
    ∃ s, frontier ((List.range s).map (Y.indicator (1 : ℕ → ℕ))) e s = m := by
  induction m with
  | zero => exact ⟨0, rfl⟩
  | succ m ih =>
    obtain ⟨s0, hs0⟩ := ih
    obtain ⟨s1, hs1⟩ := exists_canAdvance_of_isLinearOrderCode he m
    have hgt : ∃ t, m + 1 ≤ frontier ((List.range t).map (Y.indicator 1)) e t := by
      set S := max s0 s1
      have hfS : m ≤ frontier ((List.range S).map (Y.indicator 1)) e S := by
        rw [← hs0, frontier_eq_of_eqOn fun _ hz =>
          List.getElem?_map_range_eq_of_le _ (le_max_left s0 s1) hz]
        exact frontier_mono (le_max_left s0 s1)
      refine ⟨S + 1, ?_⟩
      rw [frontier_range_map_succ]
      rcases eq_or_lt_of_le hfS with hfeq | hflt
      · have hcS : canAdvance ((List.range S).map (Y.indicator 1)) e S m = true :=
          (canAdvance_mono (le_max_right s0 s1)
            (fun _ hz => List.getElem?_map_range_eq_of_le _ (le_max_right s0 s1) hz) hs1).2
        simp [← hfeq, hcS]
      · split_ifs <;> omega
    obtain ⟨s, -, -, hsucc⟩ := exists_frontier_eq_and_canAdvance_of_exists_ge hgt
    exact ⟨s + 1, hsucc⟩

private theorem exists_frontier_eq_of_isLinearOrderCode (he : IsLinearOrderCode Y e) (k : ℕ) :
    ∃ s, frontier ((List.range s).map (Y.indicator 1)) e s = k ∧
      canAdvance ((List.range s).map (Y.indicator 1)) e s k = true := by
  obtain ⟨t, ht⟩ := exists_frontier_eq_stage he (k + 1)
  obtain ⟨s, hfs, hcas, -⟩ :=
    exists_frontier_eq_and_canAdvance_of_exists_ge ⟨t, ht.ge⟩
  exact ⟨s, hfs, hcas⟩

private theorem mem_domain_of_frontier_eq {Y : Set ℕ} {e s k : ℕ}
    (hfs : frontier ((List.range s).map (Y.indicator 1)) e s = k)
    (hcas : canAdvance ((List.range s).map (Y.indicator 1)) e s k = true)
    (h1 : 1 ∈ Code.eval Y.oracle (ofNat Code e) (Nat.pair k k)) :
    s ∈ domain Y e := by
  have hsome : (evalBit ((List.range s).map (Y.indicator 1)) e s k k).isSome = true :=
    (canAdvance_eq_true_iff.1 hcas).1 k le_rfl k le_rfl
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hsome
  have hb_mem := evalBit_range_map_sound le_rfl hb
  have hb_true : b = true := by
    cases b
    · exact absurd (Part.mem_unique hb_mem h1) (by decide)
    · rfl
  exact (mem_domain_unpack le_rfl).2 (by rw [hfs]; exact ⟨hcas, hb_true ▸ hb⟩)

private theorem eval_frontier_iff_le {Y : Set ℕ} {e : ℕ} (x y : Elem Y e) :
    1 ∈ Code.eval Y.oracle (ofNat Code e)
      (Nat.pair (frontier ((List.range x.val).map (Y.indicator 1)) e x.val)
        (frontier ((List.range y.val).map (Y.indicator 1)) e y.val)) ↔
      le Y e x.val y.val := by
  set M := max x.val y.val
  let l := (List.range M).map (Y.indicator (1 : ℕ → ℕ))
  have hfx : frontier ((List.range x.val).map (Y.indicator 1)) e x.val = frontier l e x.val :=
    frontier_eq_of_eqOn fun _ hz =>
      List.getElem?_map_range_eq_of_le _ (le_max_left x.val y.val) hz
  have hfy : frontier ((List.range y.val).map (Y.indicator 1)) e y.val = frontier l e y.val :=
    frontier_eq_of_eqOn fun _ hz =>
      List.getElem?_map_range_eq_of_le _ (le_max_right x.val y.val) hz
  have hcm : canAdvance l e M (frontier l e M) = true :=
    canAdvance_max (canAdvance_of_mem_domain (le_max_left x.val y.val) x.mem)
      (canAdvance_of_mem_domain (le_max_right x.val y.val) y.mem)
  have hsome : (evalBit l e M (frontier l e x.val) (frontier l e y.val)).isSome = true :=
    (canAdvance_eq_true_iff.1 hcm).1 _ (frontier_mono (le_max_left x.val y.val))
      _ (frontier_mono (le_max_right x.val y.val))
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hsome
  have hiff := le_iff_unpack (Y := Y) (e := e) (a := x.val) (b := y.val) (k := M) le_rfl
  dsimp only at hiff
  rw [hiff]
  simp only [x.mem, y.mem, true_and]
  rw [hfx, hfy, hb]
  have hsound := evalBit_range_map_sound (k := M) le_rfl hb
  cases b
  · exact ⟨fun h1 => absurd (Part.mem_unique hsound h1) (by decide), fun h => by cases h⟩
  · exact ⟨fun _ => rfl, fun _ => hsound⟩

/-- Every valid code `e` for a `Y`-computable linear order presented by an embedding `f : α ↪ ℕ`
produces an order isomorphism `Elem Y e ≃o α`. -/
theorem exists_orderIso_of_isLinearOrderCode (he : IsLinearOrderCode Y e)
    {α : Type*} [LE α] (f : α ↪ ℕ)
    (hrange : ∀ i, i ∈ Set.range f ↔ 1 ∈ Code.eval Y.oracle (ofNat Code e) (Nat.pair i i))
    (hle : ∀ a b : α, a ≤ b ↔ 1 ∈ Code.eval Y.oracle (ofNat Code e) (Nat.pair (f a) (f b))) :
    Nonempty (Elem Y e ≃o α) := by
  classical
  have : Std.Refl ((· ≤ ·) : α → α → Prop) :=
    ⟨fun a => (hle a a).2 ((hrange (f a)).1 ⟨a, rfl⟩)⟩
  have hmem_range : ∀ x : Elem Y e,
      frontier ((List.range x.val).map (Y.indicator 1)) e x.val ∈ Set.range f := fun x =>
    (hrange _).2 (by
      simpa using evalBit_range_map_sound le_rfl
        ((mem_domain_unpack (k := x.val) le_rfl).1 x.mem).2)
  let g : Elem Y e → α := fun x => (hmem_range x).choose
  have hfg : ∀ x : Elem Y e, f (g x) = frontier ((List.range x.val).map (Y.indicator 1)) e x.val :=
    fun x => (hmem_range x).choose_spec
  have hmap : ∀ x y : Elem Y e, g x ≤ g y ↔ x ≤ y := fun x y => by
    rw [Elem.le_iff, hle (g x) (g y), hfg x, hfg y]
    exact eval_frontier_iff_le x y
  have hsurj : Function.Surjective g := fun a => by
    obtain ⟨s, hfs, hcas⟩ := exists_frontier_eq_of_isLinearOrderCode he (f a)
    have hs_mem := mem_domain_of_frontier_eq hfs hcas ((hrange (f a)).1 ⟨a, rfl⟩)
    exact ⟨⟨s, hs_mem⟩, f.injective ((hfg ⟨s, hs_mem⟩).trans hfs)⟩
  exact ⟨OrderIso.ofSurjective (RelEmbedding.ofMapRelIff g hmap) hsurj⟩

private theorem isLinearOrderCode_of_embedding {Y : Set ℕ} {c : Code}
    {α : Type*} [LinearOrder α] (f : α ↪ ℕ)
    (htot : ∀ i j, ∃ b : Bool, encode b ∈ Code.eval Y.oracle c (Nat.pair i j))
    (hmem : ∀ i j, 1 ∈ Code.eval Y.oracle c (Nat.pair i j) ↔
      ∃ x y : α, f x = i ∧ f y = j ∧ x ≤ y) :
    IsLinearOrderCode Y (encode c) := by
  refine ⟨fun i j => by rw [ofNat_encode]; exact htot i j, ?_, ?_, ?_⟩
  · intro i j hi hj
    rw [ofNat_encode] at hi hj ⊢
    obtain ⟨x, _, hx, -, -⟩ := (hmem i i).1 hi
    obtain ⟨y, _, hy, -, -⟩ := (hmem j j).1 hj
    rcases le_total x y with h | h
    · exact Or.inl ((hmem i j).2 ⟨x, y, hx, hy, h⟩)
    · exact Or.inr ((hmem j i).2 ⟨y, x, hy, hx, h⟩)
  · intro i j _ _ hij hji
    rw [ofNat_encode] at hij hji
    obtain ⟨x, y, hx, hy, h1⟩ := (hmem i j).1 hij
    obtain ⟨y', x', hy', hx', h2⟩ := (hmem j i).1 hji
    obtain rfl := f.injective (hx.trans hx'.symm)
    obtain rfl := f.injective (hy.trans hy'.symm)
    rw [← hx, ← hy, _root_.le_antisymm h1 h2]
  · intro i j t _ _ _ hij hjt
    rw [ofNat_encode] at hij hjt ⊢
    obtain ⟨x, y, hx, hy, h1⟩ := (hmem i j).1 hij
    obtain ⟨y', z, hy', hz, h2⟩ := (hmem j t).1 hjt
    obtain rfl := f.injective (hy.trans hy'.symm)
    exact (hmem i t).2 ⟨x, z, hx, hz, _root_.le_trans h1 h2⟩

/-- **Relativized Montalbán, Lemma I.29.** Every `Y`-computable linear order presented by an
embedding `f : α ↪ ℕ` is order-isomorphic to `Elem Y e` for some index `e : ℕ`. -/
theorem exists_index_orderIso (Y : Set ℕ) {α : Type*} [LinearOrder α] (f : α ↪ ℕ)
    (hD : TauCeti.ArithmeticalHierarchy.IsSigma Y 0
      (fun p : ℕ × ℕ => ∃ a b : α, f a = p.1 ∧ f b = p.2 ∧ a ≤ b)) :
    ∃ e : ℕ, Nonempty (Elem Y e ≃o α) := by
  obtain ⟨b, hb, hbeq⟩ := TauCeti.ArithmeticalHierarchy.isSigma_zero_iff.1 hD
  have hf : ComputableIn {Y.oracle} fun n : ℕ => encode (b n.unpair) :=
    Primrec.encode.computableIn.comp (hb.comp Primrec.unpair.computableIn)
  obtain ⟨c, hc⟩ := Code.exists_code.1 (RecursiveIn.iff_nat.1 hf.recursiveIn)
  have hmem : ∀ i j, 1 ∈ Code.eval Y.oracle c (Nat.pair i j) ↔
      ∃ x y : α, f x = i ∧ f y = j ∧ x ≤ y := by
    intro i j
    rw [hc]
    simp only [Nat.unpair_pair, Part.mem_some_iff, ← encode_true, encode_inj]
    exact ⟨fun h => (hbeq (i, j)).1 h.symm, fun h => ((hbeq (i, j)).2 h).symm⟩
  have hcode := isLinearOrderCode_of_embedding f
    (fun i j => ⟨b (i, j), by rw [hc]; simp⟩) hmem
  refine ⟨encode c, exists_orderIso_of_isLinearOrderCode hcode f ?_ ?_⟩
  · intro i
    rw [ofNat_encode, hmem]
    exact ⟨fun ⟨a, ha⟩ => ⟨a, a, ha, ha, le_rfl⟩, fun ⟨a, _, ha, _, _⟩ => ⟨a, ha⟩⟩
  · intro x y
    rw [ofNat_encode, hmem]
    refine ⟨fun h => ⟨x, y, rfl, rfl, h⟩, fun ⟨x', y', hx, hy, h⟩ => ?_⟩
    rwa [f.injective hx, f.injective hy] at h

private theorem evalBit_eq_of_use_zero {c : Code} {g : ℕ → ℕ}
    (hc : ∀ n, ∃ k, ∀ σ, Code.evaln σ k c n = some ⟨g n, 0⟩)
    (l₁ l₂ : List ℕ) (s i j : ℕ) :
    evalBit l₁ (encode c) s i j = evalBit l₂ (encode c) s i j := by
  simp only [evalBit, ofNat_encode]
  obtain ⟨k, hk⟩ := hc (Nat.pair i j)
  have huse : ∀ σ d, Code.evaln σ s c (Nat.pair i j) = some d → d.use = 0 := fun σ d hd =>
    congrArg Code.Halt.use (Option.some.inj
      ((Code.evaln_mono (le_max_left s k) hd).symm.trans
        (Code.evaln_mono (le_max_right s k) (hk σ))))
  have hsame : Code.evaln (fun z => l₁[z]?) s c (Nat.pair i j) =
      Code.evaln (fun z => l₂[z]?) s c (Nat.pair i j) :=
    Option.ext fun d =>
      ⟨fun hd => Code.evaln_eq_some_of_use_eq_zero _ hd (huse _ d hd),
       fun hd => Code.evaln_eq_some_of_use_eq_zero _ hd (huse _ d hd)⟩
  rw [hsame]

/-- There is a fixed index `e` and stage `a` such that `domain Y e = {a}` for every oracle `Y`. -/
theorem exists_index_singleton : ∃ e a : ℕ, ∀ Y : Set ℕ, domain Y e = {a} := by
  let g : ℕ → ℕ := fun n => if n = Nat.pair 0 0 then 1 else 0
  have hg : Computable g := (Primrec.ite (Primrec.eq.comp Primrec.id
    (Primrec.const (Nat.pair 0 0))) (Primrec.const 1) (Primrec.const 0)).to_comp
  obtain ⟨c, hc⟩ := Code.exists_forall_evaln_eq_some_of_computable hg
  have hval : ∀ (Y : Set ℕ) (n : ℕ), Code.eval Y.oracle c n = Part.some (g n) := fun Y n => by
    obtain ⟨k, hk⟩ := hc n
    exact Part.eq_some_iff.2 (Code.evaln_sound (hk (Code.setAnswers Y)) fun z _ y hy => by
      simp only [Code.setAnswers_apply, Option.some.injEq] at hy
      simp [Set.oracle_apply, hy])
  let f0 : Fin 1 ↪ ℕ := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩
  have hmem : ∀ i j, 1 ∈ Code.eval (∅ : Set ℕ).oracle c (Nat.pair i j) ↔
      ∃ x y : Fin 1, f0 x = i ∧ f0 y = j ∧ x ≤ y := fun i j => by
    rw [hval]; simp [g, f0, Nat.pair_eq_pair]; tauto
  have hcode := isLinearOrderCode_of_embedding f0
    (fun i j => ⟨decide (Nat.pair i j = Nat.pair 0 0), by
      rw [hval]; by_cases h : Nat.pair i j = Nat.pair 0 0 <;> simp [g, h]⟩) hmem
  obtain ⟨iso⟩ := exists_orderIso_of_isLinearOrderCode hcode f0
    (fun i => by rw [ofNat_encode, hmem]; simp [f0, eq_comm])
    (fun x y => by rw [ofNat_encode, hmem]; simp [f0, Subsingleton.elim x y])
  refine ⟨encode c, (iso.symm 0).val, fun Y => ?_⟩
  have hind := evalBit_eq_of_use_zero hc
  have hdom_eq : domain Y (encode c) = domain ∅ (encode c) := by
    ext t
    have hfr : ∀ r ≤ t, frontier ((List.range t).map (Y.indicator 1)) (encode c) r =
        frontier ((List.range t).map ((∅ : Set ℕ).indicator 1)) (encode c) r := by
      intro r hr; induction r with
      | zero => rfl
      | succ r ihr =>
        have hca : canAdvance ((List.range t).map (Y.indicator 1)) (encode c) r
            (frontier ((List.range t).map ((∅ : Set ℕ).indicator 1)) (encode c) r) =
          canAdvance ((List.range t).map ((∅ : Set ℕ).indicator 1)) (encode c) r
            (frontier ((List.range t).map ((∅ : Set ℕ).indicator 1)) (encode c) r) := by
          simp only [canAdvance, fun i j => hind ((List.range t).map (Y.indicator 1))
            ((List.range t).map ((∅ : Set ℕ).indicator 1)) r i j]
        simp only [frontier, ihr (Nat.le_of_succ_le hr), hca]
    rw [← memBool_range_map_iff (k := t) le_rfl, ← memBool_range_map_iff (k := t) le_rfl]
    simp only [memBool, canAdvance, hfr t le_rfl,
      fun i j => hind ((List.range t).map (Y.indicator 1))
        ((List.range t).map ((∅ : Set ℕ).indicator 1)) t i j]
  rw [hdom_eq]; ext t
  refine ⟨fun ht => ?_, fun ht => ht ▸ (iso.symm 0).mem⟩
  have : (⟨t, ht⟩ : Elem ∅ (encode c)) = iso.symm 0 :=
    iso.injective (Subsingleton.elim _ _)
  exact congrArg Elem.val this

end TauCeti.ComputableLinearOrder
