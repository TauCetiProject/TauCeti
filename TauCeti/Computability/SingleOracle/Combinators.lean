/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.Code
public import TauCeti.Computability.TuringDegree
import TauCeti.Computability.Partrec.Search
import TauCeti.Computability.Primrec.Basic
import TauCeti.Computability.SingleOracle.Staged.Search
import TauCeti.Data.PFun.Basic

/-!
# Boolean combinators and helper programs for oracle programs

This file provides reusable, oracle-independent combinators and helper programs on
`TauCeti.Oracle.Single.Code`:

* `TauCeti.Oracle.Single.Code.boolNot`, `TauCeti.Oracle.Single.Code.boolAnd`, and
  `TauCeti.Oracle.Single.Code.boolOr`: explicit primitive recursive Boolean combinators on
  `0`/`1`-valued programs (`encode false = 0`, `encode true = 1`). Their semantic equations hold
  relative to every partial oracle whenever the operand programs halt with Boolean outputs on the
  given input.
* `TauCeti.Oracle.Single.Code.exists_boolGuardCode` and
  `TauCeti.Oracle.Single.Code.exists_listHeadCode`: existence of query-free programs for
  checking whether an input is Boolean (`< 2`) and for extracting the head of an encoded list of
  naturals.
* `TauCeti.Oracle.Single.Code.exists_code_eval_eq_oracle_inter` and
  `TauCeti.Oracle.Single.Code.exists_code_eval_eq_oracle_sdiff`: for a computable set `S`, one
  program computes `X ∩ S`, and one computes `X \ S`, from every set oracle `X`.
* `TauCeti.Oracle.Single.Code.exists_parityJoin`: a primitive recursive combinator forming the
  parity join of two oracle programs, selecting the first on even inputs `2 k` and the second on
  odd inputs `2 k + 1`, each evaluated at `k = n / 2`.
* `TauCeti.Oracle.Single.Code.boolSearch`: unbounded least-witness search for total Boolean-valued
  programs, built from `Code.searchStages`.
* `TauCeti.Oracle.Single.Code.boundedBoolFold`, `TauCeti.Oracle.Single.Code.boundedAnd`, and
  `TauCeti.Oracle.Single.Code.boundedOr`: bounded Boolean fold combinators over `List.range k`.
-/

public section

open Encodable Denumerable

namespace TauCeti.Oracle.Single.Code

/-! ### Boolean code combinators -/

private theorem eval_prec_one (O : ℕ →. ℕ) (cf cg : Code) (a : ℕ) :
    eval O (prec cf cg) (Nat.pair a 1) =
      eval O cf a >>= fun y => eval O cg (Nat.pair a (Nat.pair 0 y)) := by
  rw [← Nat.zero_add 1, eval_prec_succ]
  simp

/-- Explicit oracle-independent Boolean negation on `0`/`1`-valued programs (`encode false = 0`,
`encode true = 1`). -/
def boolNot (c : Code) : Code :=
  comp (prec (comp succ zero) zero) (pair zero c)

/-- Boolean negation of programs is primitive recursive. -/
theorem primrec_boolNot : Primrec boolNot :=
  primrec₂_comp.comp (Primrec.const _) (primrec₂_pair.comp (Primrec.const _) Primrec.id)

/-- Evaluating `boolNot c` when `c` outputs an encoded Boolean `b` returns `encode (!b)`, relative
to every partial oracle. -/
theorem eval_boolNot (O : ℕ →. ℕ) (c : Code) (n : ℕ) (b : Bool)
    (hc : encode b ∈ eval O c n) :
    eval O (boolNot c) n = Part.some (encode (!b)) := by
  have hce : eval O c n = Part.some (encode b) := Part.eq_some_iff.2 hc
  cases b <;> simp [boolNot, hce, Seq.seq, eval_prec_one]

/-- Explicit oracle-independent Boolean conjunction on `0`/`1`-valued programs. -/
def boolAnd (c₁ c₂ : Code) : Code :=
  comp (prec zero left) (pair c₂ c₁)

/-- Boolean conjunction of programs is primitive recursive in both operands. -/
theorem primrec₂_boolAnd : Primrec₂ boolAnd :=
  primrec₂_comp.comp (Primrec.const _) (primrec₂_pair.comp Primrec.snd Primrec.fst)

/-- Evaluating `boolAnd c₁ c₂` when `c₁` and `c₂` output encoded Booleans `b₁` and `b₂` returns
`encode (b₁ && b₂)`, relative to every partial oracle. -/
theorem eval_boolAnd (O : ℕ →. ℕ) (c₁ c₂ : Code) (n : ℕ) (b₁ b₂ : Bool)
    (h₁ : encode b₁ ∈ eval O c₁ n) (h₂ : encode b₂ ∈ eval O c₂ n) :
    eval O (boolAnd c₁ c₂) n = Part.some (encode (b₁ && b₂)) := by
  have he₁ : eval O c₁ n = Part.some (encode b₁) := Part.eq_some_iff.2 h₁
  have he₂ : eval O c₂ n = Part.some (encode b₂) := Part.eq_some_iff.2 h₂
  cases b₁ <;> cases b₂ <;> simp [boolAnd, he₁, he₂, Seq.seq, eval_prec_one]

/-- Explicit oracle-independent Boolean disjunction on `0`/`1`-valued programs. -/
def boolOr (c₁ c₂ : Code) : Code :=
  comp (prec (pair left right) (comp succ zero)) (pair c₂ c₁)

/-- Boolean disjunction of programs is primitive recursive in both operands. -/
theorem primrec₂_boolOr : Primrec₂ boolOr :=
  primrec₂_comp.comp (Primrec.const _) (primrec₂_pair.comp Primrec.snd Primrec.fst)

/-- Evaluating `boolOr c₁ c₂` when `c₁` and `c₂` output encoded Booleans `b₁` and `b₂` returns
`encode (b₁ || b₂)`, relative to every partial oracle. -/
theorem eval_boolOr (O : ℕ →. ℕ) (c₁ c₂ : Code) (n : ℕ) (b₁ b₂ : Bool)
    (h₁ : encode b₁ ∈ eval O c₁ n) (h₂ : encode b₂ ∈ eval O c₂ n) :
    eval O (boolOr c₁ c₂) n = Part.some (encode (b₁ || b₂)) := by
  have he₁ : eval O c₁ n = Part.some (encode b₁) := Part.eq_some_iff.2 h₁
  have he₂ : eval O c₂ n = Part.some (encode b₂) := Part.eq_some_iff.2 h₂
  cases b₁ <;> cases b₂ <;> simp [boolOr, he₁, he₂, Seq.seq, eval_prec_one]

/-! ### Auxiliary query-free programs -/

/-- There is an oracle-independent program that halts exactly on inputs `0` or `1`, returning
`0`. -/
theorem exists_boolGuardCode :
    ∃ c : Code, ∀ (O : ℕ →. ℕ) (n : ℕ),
      eval O c n = Part.assert (n < 2) fun _ => Part.some 0 := by
  have hopt : Computable fun n : ℕ => if n < 2 then some 0 else (none : Option ℕ) :=
    (Primrec.ite (Primrec.nat_lt.comp Primrec.id (Primrec.const 2))
      (Primrec.option_some.comp (Primrec.const 0)) (Primrec.const none)).to_comp
  have hpart : Nat.Partrec fun n : ℕ => Part.assert (n < 2) fun _ => Part.some 0 := by
    refine (Partrec.nat_iff.1 (Computable.ofOption hopt)).of_eq fun n => ?_
    ext y
    by_cases hn : n < 2 <;> simp [Part.assert, hn, eq_comm]
  obtain ⟨c, hc⟩ := exists_forall_eval_eq_of_partrec hpart
  exact ⟨c, fun O n => congrFun (hc O) n⟩

/-- There is an oracle-independent program extracting the head of an encoded list of naturals. -/
theorem exists_listHeadCode :
    ∃ c : Code, ∀ (O : ℕ →. ℕ) (n : ℕ), eval O c n = Part.some (ofNat (List ℕ) n).headI := by
  have hpart : Nat.Partrec fun n : ℕ => ((ofNat (List ℕ) n).headI : Part ℕ) :=
    Nat.Partrec.of_primrec (Primrec.nat_iff.1 (Primrec.list_headI.comp (Primrec.ofNat (List ℕ))))
  obtain ⟨c, hc⟩ := exists_forall_eval_eq_of_partrec hpart
  exact ⟨c, fun O n => by simpa using congrFun (hc O) n⟩

/-! ### Restricting a set oracle to a computable set -/

/-- For computable `S`, one program computes `X ∩ S` from every set `X`. This is the form of
`TuringReducible.inter_oracle`, for a computable second set, that is uniform in the oracle. -/
theorem exists_code_eval_eq_oracle_inter {S : Set ℕ} (hS : ComputablePred (· ∈ S)) :
    ∃ d : Code, ∀ X : Set ℕ, eval X.oracle d = (X ∩ S).oracle := by
  classical
  have hg : Computable fun p : ℕ => bif decide (p.unpair.1 ∈ S) then p.unpair.2 else 0 :=
    Computable.cond (hS.decide.comp (Computable.fst.comp Computable.unpair))
      (Computable.snd.comp Computable.unpair) (Computable.const 0)
  obtain ⟨m, hm⟩ := exists_code_of_computable hg
  refine ⟨comp m (pair (pair left right) oracle), fun X => ?_⟩
  funext n
  rw [eval_comp_pair (a := n) (b := X.indicator 1 n) (by simp) (by simp), hm]
  by_cases hn : n ∈ S <;> simp [hn, Set.indicator_apply]

/-- For computable `S`, one program computes `X \ S` from every set `X`. -/
theorem exists_code_eval_eq_oracle_sdiff {S : Set ℕ} (hS : ComputablePred (· ∈ S)) :
    ∃ d : Code, ∀ X : Set ℕ, eval X.oracle d = (X \ S).oracle := by
  simpa only [Set.sdiff_eq] using exists_code_eval_eq_oracle_inter (S := Sᶜ) hS.not

/-! ### Parity join combinator -/

/-- There is a primitive recursive combinator `J` forming the parity join of two oracle programs:
whenever `c₁` and `c₂` halt on `n / 2` with outputs `a` and `b`, `J c₁ c₂` halts on `n` and
returns `a` for even `n` and `b` for odd `n`, relative to every partial oracle. -/
theorem exists_parityJoin :
    ∃ J : Code → Code → Code, Primrec₂ J ∧
      ∀ {O : ℕ →. ℕ} {c₁ c₂ : Code} (n : ℕ) {a b : ℕ},
        eval O c₁ (n / 2) = Part.some a → eval O c₂ (n / 2) = Part.some b →
          eval O (J c₁ c₂) n = Part.some (if n % 2 = 0 then a else b) := by
  obtain ⟨h, hh⟩ := exists_code_of_computable (g := fun n => n / 2)
    (Primrec.nat_div.comp Primrec.id (Primrec.const 2)).to_comp
  obtain ⟨s, hs⟩ := exists_code_of_computable Primrec.unpair_parity_select.to_comp
  refine ⟨fun c₁ c₂ => .comp s (.pair (.pair .left .right) (.pair (.comp c₁ h) (.comp c₂ h))),
    ?_, fun {O c₁ c₂} n {a b} h₁ h₂ => ?_⟩
  · exact primrec₂_comp.comp (.const s) <| primrec₂_pair.comp (.const _) <|
      primrec₂_pair.comp (primrec₂_comp.comp .fst (.const h)) (primrec₂_comp.comp .snd (.const h))
  · have he₁ : eval O (.comp c₁ h) n = Part.some a := by
      rw [eval_comp, hh, PFun.some_bind, h₁]
    have he₂ : eval O (.comp c₂ h) n = Part.some b := by
      rw [eval_comp, hh, PFun.some_bind, h₂]
    have hp : eval O (.pair (.comp c₁ h) (.comp c₂ h)) n = Part.some (Nat.pair a b) := by
      rw [eval_pair_of_left_eq_some he₁, he₂, Part.map_some]
    rw [eval_comp_pair (eval_pair_left_right n ▸ Part.mem_some n) (hp ▸ Part.mem_some _), hs]
    simp

/-! ### Unbounded Boolean search -/

/-- Unbounded least-witness search for a Boolean-valued program on paired inputs `Nat.pair a y`,
compiled via `searchStages`. -/
def boolSearch (c : Code) : Code :=
  (comp (prec zero (comp succ left)) (pair right c)).searchStages

/-- Unbounded Boolean search is primitive recursive on codes. -/
theorem primrec_boolSearch : Primrec boolSearch :=
  primrec_searchStages.comp <|
    primrec₂_comp.comp (Primrec.const (prec zero (comp succ left))) <|
      primrec₂_pair.comp (Primrec.const right) Primrec.id

/-- Evaluating `boolSearch c` on `a` when `c` computes a total Boolean predicate `b` on
`Nat.pair a y` yields `Nat.rfind (fun y => Part.some (b y))`. -/
theorem eval_boolSearch {O : ℕ →. ℕ} {c : Code} {a : ℕ} {b : ℕ → Bool}
    (hc : ∀ y, eval O c (Nat.pair a y) = Part.some (encode (b y))) :
    eval O (boolSearch c) a = Nat.rfind (fun y => Part.some (b y)) := by
  have hA : ∀ y, eval O (comp (prec zero (comp succ left)) (pair right c)) (Nat.pair a y) =
      Part.some (encode (bif b y then some y else (none : Option ℕ))) := fun y => by
    have h1 : y ∈ eval O right (Nat.pair a y) := by simp
    have h2 : encode (b y) ∈ eval O c (Nat.pair a y) := by rw [hc y]; exact Part.mem_some _
    rw [eval_comp_pair h1 h2]
    cases b y <;> simp [eval_prec_one]
  refine (eval_searchStages hA).trans ?_
  ext y
  rw [Nat.mem_rfindOpt_iff, Nat.mem_rfind (p := fun y => (Part.some (b y) : Part Bool))]
  simp

/-- `boolSearch c` halts on `a` iff the total Boolean predicate `b` holds at some `y`. -/
theorem dom_eval_boolSearch_iff {O : ℕ →. ℕ} {c : Code} {a : ℕ} {b : ℕ → Bool}
    (hc : ∀ y, eval O c (Nat.pair a y) = Part.some (encode (b y))) :
    (eval O (boolSearch c) a).Dom ↔ ∃ y, b y = true := by
  rw [eval_boolSearch hc]
  exact (Nat.rfind_dom (p := fun y => (Part.some (b y) : Part Bool))).trans (by simp)

/-- When a witness exists, `boolSearch c` halts with the least witness `Nat.find hex`. -/
theorem eval_boolSearch_eq_some {O : ℕ →. ℕ} {c : Code} {a : ℕ} {b : ℕ → Bool}
    (hc : ∀ y, eval O c (Nat.pair a y) = Part.some (encode (b y)))
    (hex : ∃ y, b y = true) :
    eval O (boolSearch c) a = Part.some (Nat.find hex) := by
  classical
  rw [eval_boolSearch hc, Part.eq_some_iff,
    Nat.mem_rfind (p := fun y => (Part.some (b y) : Part Bool))]
  refine ⟨by simp [Nat.find_spec hex], fun {m} hm => ?_⟩
  have hmin : b m ≠ true := Nat.find_min hex hm
  cases hb : b m <;> simp_all

/-! ### Bounded Boolean folds -/

/-- Bounded fold over `y < k` starting from `init` and combining the accumulator with `c` on
`Nat.pair a y` via `op`. -/
def boundedBoolFold (init : Code) (op : Code → Code → Code) (c : Code) : Code :=
  prec init (op (comp right right) (comp c (pair left (comp left right))))

/-- Evaluating `boundedBoolFold init op c` on `Nat.pair a k` (for `k ≤ m`) computes the left fold
of `f` over `(List.range k).map v` starting from `b₀`. -/
theorem eval_boundedBoolFold {O : ℕ →. ℕ} {init c : Code} {op : Code → Code → Code}
    {b₀ : Bool} {f : Bool → Bool → Bool} {a m : ℕ} {v : ℕ → Bool}
    (hinit : encode b₀ ∈ eval O init a)
    (hop : ∀ {c₁ c₂ : Code} {n : ℕ} {x y : Bool},
      encode x ∈ eval O c₁ n → encode y ∈ eval O c₂ n →
        eval O (op c₁ c₂) n = Part.some (encode (f x y)))
    (hv : ∀ y < m, encode (v y) ∈ eval O c (Nat.pair a y)) :
    ∀ k ≤ m,
      eval O (boundedBoolFold init op c) (Nat.pair a k) =
        Part.some (encode (((List.range k).map v).foldl f b₀)) := by
  intro k hk
  induction k with
  | zero =>
    simpa [boundedBoolFold, eval_prec_zero] using Part.eq_some_iff.2 hinit
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hk)
    let arg := Nat.pair a (Nat.pair k (encode (((List.range k).map v).foldl f b₀)))
    have hacc : encode (((List.range k).map v).foldl f b₀) ∈
        eval O (comp right right) arg := by
      simp [arg, eval_comp, eval_right]
    have hcur : encode (v k) ∈
        eval O (comp c (pair left (comp left right))) arg := by
      have hleft : a ∈ eval O left arg := by simp [arg, eval_left]
      have hidx : k ∈ eval O (comp left right) arg := by
        simp [arg, eval_comp, eval_right, eval_left]
      rw [eval_comp_pair hleft hidx]
      exact hv k hk
    rw [boundedBoolFold, eval_prec_succ]
    rw [boundedBoolFold] at hprev
    rw [hprev]
    simpa [arg, List.range_succ] using hop hacc hcur

/-- Bounded Boolean conjunction over `y < k` for a Boolean-valued program `c` on `Nat.pair a y`. -/
def boundedAnd (c : Code) : Code :=
  boundedBoolFold (comp succ zero) boolAnd c

/-- Bounded Boolean conjunction is primitive recursive on codes. -/
theorem primrec_boundedAnd : Primrec boundedAnd :=
  primrec₂_prec.comp (Primrec.const (comp succ zero)) <|
    primrec₂_boolAnd.comp (Primrec.const (comp right right)) <|
      primrec₂_comp.comp Primrec.id (Primrec.const (pair left (comp left right)))

/-- Evaluating `boundedAnd c` on `Nat.pair a k` (for `k ≤ m`) returns
`encode ((List.range k).all v)`. -/
theorem eval_boundedAnd {O : ℕ →. ℕ} {c : Code} {a m : ℕ} {v : ℕ → Bool}
    (hv : ∀ y < m, encode (v y) ∈ eval O c (Nat.pair a y)) :
    ∀ k ≤ m,
      eval O (boundedAnd c) (Nat.pair a k) = Part.some (encode ((List.range k).all v)) := by
  intro k hk
  rw [boundedAnd, eval_boundedBoolFold (b₀ := true) (f := and)
    (by simp [eval_comp, eval_zero, eval_succ])
    (fun h₁ h₂ => eval_boolAnd O _ _ _ _ _ h₁ h₂) hv k hk]
  congr 2
  induction k with
  | zero => rfl
  | succ k ih => simp [List.range_succ, ih (Nat.le_of_succ_le hk)]

/-- Bounded Boolean disjunction over `y < k` for a Boolean-valued program `c` on `Nat.pair a y`. -/
def boundedOr (c : Code) : Code :=
  boundedBoolFold zero boolOr c

/-- Bounded Boolean disjunction is primitive recursive on codes. -/
theorem primrec_boundedOr : Primrec boundedOr :=
  primrec₂_prec.comp (Primrec.const zero) <|
    primrec₂_boolOr.comp (Primrec.const (comp right right)) <|
      primrec₂_comp.comp Primrec.id (Primrec.const (pair left (comp left right)))

/-- Evaluating `boundedOr c` on `Nat.pair a k` (for `k ≤ m`) returns
`encode ((List.range k).any v)`. -/
theorem eval_boundedOr {O : ℕ →. ℕ} {c : Code} {a m : ℕ} {v : ℕ → Bool}
    (hv : ∀ y < m, encode (v y) ∈ eval O c (Nat.pair a y)) :
    ∀ k ≤ m,
      eval O (boundedOr c) (Nat.pair a k) = Part.some (encode ((List.range k).any v)) := by
  intro k hk
  rw [boundedOr, eval_boundedBoolFold (b₀ := false) (f := or)
    (by simp [eval_zero])
    (fun h₁ h₂ => eval_boolOr O _ _ _ _ _ h₁ h₂) hv k hk]
  congr 2
  induction k with
  | zero => rfl
  | succ k ih => simp [List.range_succ, ih (Nat.le_of_succ_le hk)]

end TauCeti.Oracle.Single.Code
