/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.Code
public import TauCeti.Computability.TuringDegree
import TauCeti.Computability.Primrec.Basic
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
* `TauCeti.Oracle.Single.Code.exists_boolGuardCode`,
  `TauCeti.Oracle.Single.Code.exists_listHeadCode`,
  `TauCeti.Oracle.Single.Code.appendListCode`, and
  `TauCeti.Oracle.Single.Code.decodeGuardCode`: oracle-independent programs for checking whether an
  input is Boolean (`< 2`), extracting the head of an encoded list of naturals, appending two
  encoded lists, and returning a fixed value iff an input decodes to a given `Primcodable` type.
* `TauCeti.Oracle.Single.Code.exists_code_eval_eq_oracle_inter` and
  `TauCeti.Oracle.Single.Code.exists_code_eval_eq_oracle_sdiff`: for a computable set `S`, one
  program computes `X ∩ S`, and one computes `X \ S`, from every set oracle `X`.
* `TauCeti.Oracle.Single.Code.exists_parityJoin`: a primitive recursive combinator forming the
  parity join of two oracle programs, selecting the first on even inputs `2 k` and the second on
  odd inputs `2 k + 1`, each evaluated at `k = n / 2`.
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

/-! ### Auxiliary oracle-independent programs -/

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

/-- Oracle-independent program appending two encoded lists of elements of `α`. -/
noncomputable def appendListCode (α : Type*) [Primcodable α] : Code :=
  (exists_code_of_computable₂ (f := fun a b : List α => a ++ b) Primrec.list_append.to_comp).choose

/-- `appendListCode α` computes list concatenation on encoded pairs, relative to every oracle. -/
@[simp]
theorem eval_appendListCode {α : Type*} [Primcodable α] (O : ℕ →. ℕ) (a b : List α) :
    eval O (appendListCode α) (Nat.pair (encode a) (encode b)) = Part.some (encode (a ++ b)) :=
  (exists_code_of_computable₂
    (f := fun a b : List α => a ++ b) Primrec.list_append.to_comp).choose_spec O a b

/-- There is an oracle-independent program that halts with output `v` exactly when its input
decodes to an element of `α`. -/
private theorem exists_decodeGuardCode (α : Type*) [Primcodable α] (v : ℕ) :
    ∃ c : Code, ∀ (O : ℕ →. ℕ) (n : ℕ),
      eval O c n = ((decode (α := α) n).map (fun _ => v) : Part ℕ) := by
  have hp : Nat.Partrec fun n : ℕ => ((decode (α := α) n).map (fun _ => v) : Part ℕ) :=
    Partrec.nat_iff.1 (Computable.ofOption
      (Primrec.option_map (Primrec.decode (α := α)) (Primrec.const v).to₂).to_comp)
  obtain ⟨c, hc⟩ := exists_forall_eval_eq_of_partrec hp
  exact ⟨c, fun O n => congrFun (hc O) n⟩

/-- Oracle-independent program halting with output `v` iff its input decodes to an element of
`α`. -/
noncomputable def decodeGuardCode (α : Type*) [Primcodable α] (v : ℕ) : Code :=
  (exists_decodeGuardCode α v).choose

/-- `decodeGuardCode α v` returns `v` when `decode (α := α) n` succeeds and diverges otherwise. -/
@[simp]
theorem eval_decodeGuardCode (α : Type*) [Primcodable α] (v : ℕ) (O : ℕ →. ℕ) (n : ℕ) :
    eval O (decodeGuardCode α v) n = ((decode (α := α) n).map (fun _ => v) : Part ℕ) :=
  (exists_decodeGuardCode α v).choose_spec O n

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

end TauCeti.Oracle.Single.Code
