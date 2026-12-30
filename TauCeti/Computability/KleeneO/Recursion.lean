/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.KleeneO.Predecessors
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.SingleOracle.Recursion
import TauCeti.Computability.SingleOracle.Universal
import TauCeti.Data.PFun.Basic

/-!
# Effective transfinite recursion along `<_O` and notation addition

This file develops two consequences of the uniform c.e. enumeration of `<*`-predecessors
(`TauCeti.KleeneO.predCode`):

1. **Effective transfinite recursion along `<_O`**: given a computable functional `F a e` that
   produces a value at `a` from a program `e` computing the partial restriction to
   `{b | StarLT Y b a}`, the recursion theorem yields a total computable `G` with
   `G a = F a (restrictStarLT g a)` and `g` computing `G`. A program-level form using
   `TauCeti.Oracle.Single.Code.fixed_point` is also provided.
2. **Notation addition `+_O`** (`TauCeti.KleeneO.add`): a primitive recursive (hence total
   computable) binary operation on codes defined by the recursion theorem with equations
   `add a 1 = a`, `add a (2 ^ c) = 2 ^ add a c` (`c ≥ 1`),
   `add a (3 * 5 ^ e) = 3 * 5 ^ addLimIndex a e` (where program `addLimIndex a e` computes
   `n ↦ add a (φ^Y_e n)`), and `add a b = 7` on all malformed second arguments.

The fallback `7` is a fixed positive code of none of the three valid shapes, so it is never in
`KleeneO Y` and cannot manufacture the zero notation `1` from a malformed operand. For every
oracle `Y : Set ℕ` and `a ∈ O^Y`, we prove:

* ordinal addition: `Denotes Y a α → Denotes Y b β → Denotes Y (add a b) (α + β)`;
* strict `<*`-increase: `b ∈ O^Y → b ≠ 1 → StarLT Y a (add a b)` and
  `b ∈ O^Y → StarLT Y x b → StarLT Y (add a x) (add a b)`;
* left injectivity on `O^Y`: `add a x = add a y → x = y`;
* left cancellation on `O^Y`: `StarLT Y (add a x) (add a y) → StarLT Y x y`;
* inversion: `add a b ∈ O^Y → b ∈ O^Y ∧ ordinalOf Y b ≤ ordinalOf Y (add a b)`.

## Main definitions

* `TauCeti.KleeneO.restrictStarLT`: restricts an oracle program `e` to the domain of `predCode a`.
* `TauCeti.KleeneO.addLimIndex`: the program index computed by `add` on limit codes `3 * 5 ^ e`.
* `TauCeti.KleeneO.add`: Kleene notation addition `+_O`.

## Main results

* `TauCeti.KleeneO.exists_computable_transfinite_rec`,
  `TauCeti.KleeneO.transfinite_rec_eq_on_kleeneO`,
  `TauCeti.KleeneO.exists_code_transfinite_rec`: effective transfinite recursion along `<_O`.
* `TauCeti.KleeneO.primrec₂_add`, `TauCeti.KleeneO.computable₂_add`: totality and primitive
  recursiveness of `add`.
* `TauCeti.KleeneO.add_one`, `TauCeti.KleeneO.add_two_pow`,
  `TauCeti.KleeneO.add_three_mul_five_pow`, `TauCeti.KleeneO.add_of_malformed`: defining
  equations of `add`.
* `TauCeti.KleeneO.Denotes.add`, `TauCeti.KleeneO.ordinalOf_add`,
  `TauCeti.KleeneO.starLT_add`, `TauCeti.KleeneO.starLT_add_of_starLT`: ordinal addition and
  monotonicity.
* `TauCeti.KleeneO.add_left_inj_of_kleeneO`, `TauCeti.KleeneO.starLT_of_add_starLT`,
  `TauCeti.KleeneO.denotes_of_denotes_add`, `TauCeti.KleeneO.kleeneO_right_of_kleeneO_add`,
  `TauCeti.KleeneO.ordinalOf_le_ordinalOf_add`: injectivity, cancellation, and inversion.

## References

* G. E. Sacks, *Higher Recursion Theory*, Springer, 1990, Chapter I, Section 3 (I.3.1–I.3.3).
-/

public section

open Encodable Denumerable TauCeti.Oracle.Single

namespace TauCeti.KleeneO

/-! ### Effective transfinite recursion along `<_O` -/

/-- Restrict the oracle program `e` to the `<*`-predecessors of `a` (enumerated by `predCode a`),
uniformly for every oracle `Y`. -/
noncomputable def restrictStarLT (e : Code) (a : ℕ) : Code :=
  Code.comp Code.left (Code.pair e (predCode a))

/-- `restrictStarLT` is primitive recursive in both the program and the bound. -/
theorem primrec₂_restrictStarLT : Primrec₂ restrictStarLT :=
  Code.primrec₂_comp.comp (Primrec.const Code.left)
    (Code.primrec₂_pair.comp Primrec.fst (primrec_predCode.comp Primrec.snd))

/-- Evaluation of `restrictStarLT e a` relative to `Y.oracle` runs `e` when `b <* a` and diverges
otherwise. -/
theorem eval_restrictStarLT (Y : Set ℕ) (e : Code) (a b : ℕ) :
    Code.eval Y.oracle (restrictStarLT e a) b =
      Part.assert (StarLT Y b a) fun _ => Code.eval Y.oracle e b := by
  refine Part.ext fun y => ?_
  rw [restrictStarLT, Code.eval_comp, Part.bind_eq_bind (g := fun z => Code.eval Y.oracle .left z),
    Part.mem_bind_iff]
  simp only [Code.mem_eval_pair, Code.eval_left, Part.mem_some_iff, Part.mem_assert_iff]
  constructor
  · rintro ⟨_, ⟨y₁, hy₁, y₂, hy₂, rfl⟩, rfl⟩
    rw [Nat.unpair_pair]
    exact ⟨(dom_eval_predCode Y a b).mp (Part.dom_iff_mem.mpr ⟨y₂, hy₂⟩), hy₁⟩
  · rintro ⟨hba, hy⟩
    obtain ⟨y₂, hy₂⟩ := Part.dom_iff_mem.mp ((dom_eval_predCode Y a b).mpr hba)
    exact ⟨Nat.pair y y₂, ⟨y, hy, y₂, hy₂, rfl⟩, by simp⟩

/-- If `e` computes a total function `G` relative to `Y.oracle`, then `restrictStarLT e a`
computes `PFun.res G {b | StarLT Y b a}`. -/
theorem eval_restrictStarLT_of_total {G : ℕ → ℕ} {e : Code} (Y : Set ℕ)
    (he : ∀ b, Code.eval Y.oracle e b = Part.some (G b)) (a : ℕ) :
    Code.eval Y.oracle (restrictStarLT e a) = PFun.res G {b | StarLT Y b a} := by
  funext b
  rw [eval_restrictStarLT, he b]
  ext y
  simp [PFun.mem_res, Part.mem_assert_iff, eq_comm]

/-- **Effective transfinite recursion along `<_O`** (total-output form): for any computable
functional `F : ℕ → Code → ℕ`, there is a computable `G : ℕ → ℕ` computed by an oracle-independent
program `g` such that `G a = F a (restrictStarLT g a)` for all `a`, and for every oracle `Y`,
`restrictStarLT g a` computes `G` restricted to `{b | StarLT Y b a}`. -/
theorem exists_computable_transfinite_rec {F : ℕ → Code → ℕ} (hF : Computable₂ F) :
    ∃ (G : ℕ → ℕ) (g : Code),
      Computable G ∧
      (∀ O a, Code.eval O g a = Part.some (G a)) ∧
      (∀ a, G a = F a (restrictStarLT g a)) ∧
      (∀ (Y : Set ℕ) a,
        Code.eval Y.oracle (restrictStarLT g a) = PFun.res G {b | StarLT Y b a}) := by
  have hcomp : Computable₂ fun (e : Code) (a : ℕ) => F a (restrictStarLT e a) :=
    hF.comp Computable.snd (primrec₂_restrictStarLT.to_comp.comp Computable.fst Computable.snd)
  obtain ⟨cF, hcF⟩ := Code.exists_code_of_computable₂ hcomp
  let g : Code := Code.fixedPoint cF
  let G : ℕ → ℕ := fun a => F a (restrictStarLT g a)
  have hG_comp : Computable G :=
    hF.comp Computable.id (primrec₂_restrictStarLT.to_comp.comp (Computable.const g) Computable.id)
  have hG_eval : ∀ O a, Code.eval O g a = Part.some (G a) := by
    intro O a
    dsimp only [g, G]
    rw [Code.eval_fixedPoint]
    simpa [g] using hcF O g a
  exact ⟨G, g, hG_comp, hG_eval, fun _ => rfl,
    fun Y a => eval_restrictStarLT_of_total Y (hG_eval Y.oracle) a⟩

/-- Uniqueness on `O^Y` for a function built by effective transfinite recursion: if `F a e`
returns `H a` whenever `e` computes `PFun.res H {b | StarLT Y b a}`, then `G` agrees with `H` on
`KleeneO Y`. -/
theorem transfinite_rec_eq_on_kleeneO {Y : Set ℕ} {F : ℕ → Code → ℕ} {G H : ℕ → ℕ} {g : Code}
    (hG : ∀ a, G a = F a (restrictStarLT g a))
    (hres : ∀ a, Code.eval Y.oracle (restrictStarLT g a) = PFun.res G {b | StarLT Y b a})
    (hH : ∀ a, KleeneO Y a → ∀ e : Code,
      Code.eval Y.oracle e = PFun.res H {b | StarLT Y b a} → F a e = H a) :
    ∀ a, KleeneO Y a → G a = H a := by
  intro a
  refine (wellFounded_ltO (Y := Y)).induction (C := fun a => KleeneO Y a → G a = H a) a
    fun a ih ha => ?_
  rw [hG a]
  refine hH a ha (restrictStarLT g a) ?_
  rw [hres a]
  funext b
  ext y
  simp only [PFun.mem_res]
  exact and_congr_right fun hba => by rw [ih b (.mk ha hba) (of_starLT ha hba)]

/-- **Effective transfinite recursion along `<_O`** (program-level form): for any computable
program transformation `F : Code → Code`, there is a single program `g` satisfying any
step specification on `O^Y` for every oracle `Y`. -/
theorem exists_code_transfinite_rec {F : Code → Code} (hF : Computable F) :
    ∃ g : Code, ∀ (Y : Set ℕ) (Φ : ℕ →. ℕ),
      (∀ e a, KleeneO Y a →
        (∀ b, StarLT Y b a → Code.eval Y.oracle e b = Φ b) →
        Code.eval Y.oracle (F e) a = Φ a) →
      ∀ a, KleeneO Y a → Code.eval Y.oracle g a = Φ a := by
  obtain ⟨g, hg⟩ := Code.fixed_point hF
  refine ⟨g, fun Y Φ hstep a => ?_⟩
  refine (wellFounded_ltO (Y := Y)).induction
    (C := fun a => KleeneO Y a → Code.eval Y.oracle g a = Φ a) a fun a ih ha => ?_
  have heq : Code.eval Y.oracle (F g) = Code.eval Y.oracle g := by
    rw [Set.oracle_eq_indicator]
    exact hg (Y.indicator 1)
  rw [← heq]
  exact hstep g a ha fun b hba => ih b (.mk ha hba) (of_starLT ha hba)

/-! ### Shape decoders for notation addition -/

/-- Recover `c ≥ 1` with `b = 2 ^ c`, if such a `c` exists. -/
private def powTwoLog (b : ℕ) : Option ℕ :=
  (List.range b).find? fun c => decide (1 ≤ c ∧ 2 ^ c = b)

/-- Recover `e` with `b = 3 * 5 ^ e`, if such an `e` exists. -/
private def limCodeOf (b : ℕ) : Option ℕ :=
  (List.range b).find? fun e => decide (3 * 5 ^ e = b)

private theorem primrec_powTwoLog : Primrec powTwoLog := by
  open Primrec in
  refine list_find? list_range ?_
  exact ((nat_le.comp (const 1) snd).and
    (Primrec.eq.comp (nat_pow.comp (const 2) snd) fst)).decide

private theorem primrec_limCodeOf : Primrec limCodeOf := by
  open Primrec in
  refine list_find? list_range ?_
  exact (Primrec.eq.comp (nat_mul.comp (const 3) (nat_pow.comp (const 5) snd)) fst).decide

private theorem powTwoLog_eq_some_iff {b c : ℕ} :
    powTwoLog b = some c ↔ 1 ≤ c ∧ b = 2 ^ c := by
  constructor
  · intro h
    have hmem := List.find?_some h
    simp only [decide_eq_true_eq] at hmem
    exact ⟨hmem.1, hmem.2.symm⟩
  · rintro ⟨hc, rfl⟩
    have hlt : c < 2 ^ c := Nat.lt_two_pow_self
    have hsome : (powTwoLog (2 ^ c)).isSome := by
      simp only [powTwoLog, List.find?_isSome, List.mem_range, decide_eq_true_eq]
      exact ⟨c, hlt, hc, rfl⟩
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hsome
    have hprop := List.find?_some hc'
    simp only [decide_eq_true_eq] at hprop
    have heq : c' = c := Nat.pow_right_injective le_rfl hprop.2
    rwa [heq] at hc'

private theorem limCodeOf_eq_some_iff {b e : ℕ} :
    limCodeOf b = some e ↔ b = 3 * 5 ^ e := by
  constructor
  · intro h
    have hmem := List.find?_some h
    simp only [decide_eq_true_eq] at hmem
    exact hmem.symm
  · rintro rfl
    have hlt : e < 3 * 5 ^ e := by
      have : e < 5 ^ e := Nat.lt_pow_self (by omega : 1 < 5)
      omega
    have hsome : (limCodeOf (3 * 5 ^ e)).isSome := by
      simp only [limCodeOf, List.find?_isSome, List.mem_range, decide_eq_true_eq]
      exact ⟨e, hlt, rfl⟩
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hsome
    have hprop := List.find?_some he'
    simp only [decide_eq_true_eq] at hprop
    have heq : e' = e := three_mul_five_pow_inj.mp hprop
    rwa [heq] at he'

private theorem powTwoLog_lt {b c : ℕ} (h : powTwoLog b = some c) : c < b :=
  List.mem_range.mp (List.mem_of_find?_eq_some h)

/-! ### Construction of notation addition `+_O` -/

/-- Given a recursive code `self` for `add`, compile the program that maps `⟨⟨a, e⟩, n⟩` to
`self ⟨a, universal ⟨e, n⟩⟩`. -/
private noncomputable def addLimCode (self : Code) : Code :=
  Code.comp self
    (Code.pair (Code.comp Code.left Code.left)
      (Code.comp Code.universal (Code.pair (Code.comp Code.right Code.left) Code.right)))

private theorem primrec_addLimCode : Primrec addLimCode :=
  Code.primrec₂_comp.comp Primrec.id (Primrec.const _)

/-- The limit-index compiler parameterized by `self`. -/
private noncomputable def addLimIdx (self : Code) (a e : ℕ) : ℕ :=
  encode ((addLimCode self).curry (Nat.pair a e))

private theorem primrec_addLimIdx : Primrec fun p : Code × ℕ × ℕ => addLimIdx p.1 p.2.1 p.2.2 :=
  Primrec.encode.comp <|
    Code.primrec₂_curry.comp (primrec_addLimCode.comp Primrec.fst)
      (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

private theorem addLimIdx_inj {self : Code} {a₁ e₁ a₂ e₂ : ℕ} :
    addLimIdx self a₁ e₁ = addLimIdx self a₂ e₂ ↔ a₁ = a₂ ∧ e₁ = e₂ := by
  simp only [addLimIdx, encode_inj, Code.curry_inj, true_and, Nat.pair_eq_pair]

/-- One recursion step for `addWith self a b`, looking up already computed values for `c < b`
in the table `L`. -/
private noncomputable def addWithStep (self : Code) (a : ℕ) (L : List ℕ) : ℕ :=
  let b := L.length
  if b = 1 then a
  else match powTwoLog b with
    | some c => 2 ^ L.getD c 0
    | none => match limCodeOf b with
      | some e => 3 * 5 ^ addLimIdx self a e
      | none => 7

/-- The body of notation addition parameterized by a code `self` used at limit nodes. -/
private noncomputable def addWith (self : Code) (a : ℕ) (b : ℕ) : ℕ :=
  if b = 1 then a
  else match h : powTwoLog b with
    | some c =>
      have : c < b := powTwoLog_lt h
      2 ^ addWith self a c
    | none => match limCodeOf b with
      | some e => 3 * 5 ^ addLimIdx self a e
      | none => 7
termination_by b

private theorem primrec_addWithStep :
    Primrec fun p : (Code × ℕ) × List ℕ => addWithStep p.1.1 p.1.2 p.2 := by
  open Primrec in
  let Q := (Code × ℕ) × List ℕ
  have hself : Primrec (fun p : Q => p.1.1) := fst.comp fst
  have ha : Primrec (fun p : Q => p.1.2) := snd.comp fst
  have hL : Primrec (fun p : Q => p.2) := snd
  have hb : Primrec (fun p : Q => p.2.length) := list_length.comp hL
  have hlim_branch : Primrec (fun p : Q =>
      match limCodeOf p.2.length with
      | some e => 3 * 5 ^ addLimIdx p.1.1 p.1.2 e
      | none => 7) := by
    have hs : Primrec₂ fun (p : Q) e => 3 * 5 ^ addLimIdx p.1.1 p.1.2 e :=
      nat_mul.comp (const 3)
        (nat_pow.comp (const 5)
          (primrec_addLimIdx.comp ((hself.comp fst).pair ((ha.comp fst).pair snd))))
    exact (option_casesOn (primrec_limCodeOf.comp hb) (const 7) hs).of_eq fun p => by
      cases limCodeOf p.2.length <;> rfl
  have hpow_branch : Primrec (fun p : Q =>
      match powTwoLog p.2.length with
      | some c => 2 ^ p.2.getD c 0
      | none => match limCodeOf p.2.length with
        | some e => 3 * 5 ^ addLimIdx p.1.1 p.1.2 e
        | none => 7) := by
    have hs : Primrec₂ fun (p : Q) c => 2 ^ p.2.getD c 0 :=
      nat_pow.comp (const 2) <|
        (option_getD.comp (list_getElem?.comp (hL.comp fst) snd) (const 0)).of_eq fun _ => by
          simp [List.getD_eq_getElem?_getD]
    exact (option_casesOn (primrec_powTwoLog.comp hb) hlim_branch hs).of_eq fun p => by
      cases powTwoLog p.2.length <;> rfl
  exact Primrec.ite (Primrec.eq.comp hb (const 1)) ha hpow_branch

private theorem primrec_addWith :
    Primrec fun p : (Code × ℕ) × ℕ => addWith p.1.1 p.1.2 p.2 := by
  have hstep : Primrec₂ fun (ca : Code × ℕ) (L : List ℕ) => some (addWithStep ca.1 ca.2 L) :=
    Primrec.option_some.comp primrec_addWithStep
  exact Primrec.nat_strong_rec (fun (ca : Code × ℕ) b => addWith ca.1 ca.2 b) hstep fun ca b => by
    rw [Option.some_inj, addWithStep, addWith]
    simp only [List.length_map, List.length_range]
    split_ifs with hb
    · rfl
    · cases hp : powTwoLog b with
      | none => rfl
      | some c =>
        have hlt : c < b := powTwoLog_lt hp
        simp [hlt]

private noncomputable def cAddWith : Code :=
  (Code.exists_code_of_computable₂
    (f := fun (self : Code) (p : ℕ × ℕ) => addWith self p.1 p.2)
    (primrec_addWith.to_comp.comp
      ((Computable.fst.pair (Computable.fst.comp Computable.snd)).pair
        (Computable.snd.comp Computable.snd)))).choose

private theorem eval_cAddWith (O : ℕ →. ℕ) (self : Code) (a b : ℕ) :
    Code.eval O cAddWith (Nat.pair (encode self) (Nat.pair a b)) =
      Part.some (addWith self a b) := by
  have h := (Code.exists_code_of_computable₂
    (f := fun (self : Code) (p : ℕ × ℕ) => addWith self p.1 p.2)
    (primrec_addWith.to_comp.comp
      ((Computable.fst.pair (Computable.fst.comp Computable.snd)).pair
        (Computable.snd.comp Computable.snd)))).choose_spec O self (a, b)
  simpa [cAddWith, encode_prod_val] using h

private noncomputable def addCode : Code :=
  Code.fixedPoint cAddWith

/-- Kleene notation addition `a +_O b`. On valid notations it satisfies `add a 1 = a`,
`add a (2 ^ c) = 2 ^ add a c` (`c ≥ 1`), and `add a (3 * 5 ^ e) = 3 * 5 ^ addLimIndex a e`,
while returning the fixed malformed code `7` for all other second operands. -/
noncomputable def add (a b : ℕ) : ℕ :=
  addWith addCode a b

/-- The program index produced by `add a (3 * 5 ^ e)`. Relative to every oracle `Y`, it computes
`n ↦ add a (φ^Y_e n)`. -/
noncomputable def addLimIndex (a e : ℕ) : ℕ :=
  addLimIdx addCode a e

/-! ### Defining equations and computability of `add` -/

/-- `add` is primitive recursive in both arguments. -/
theorem primrec₂_add : Primrec₂ add :=
  primrec_addWith.comp ((Primrec.const addCode).pair Primrec.fst |>.pair Primrec.snd)

/-- `add` is total computable in both arguments. -/
theorem computable₂_add : Computable₂ add :=
  primrec₂_add.to_comp

/-- `addCode` computes `add` on `Nat.pair a b` relative to every partial oracle. -/
private theorem eval_addCode (O : ℕ →. ℕ) (a b : ℕ) :
    Code.eval O addCode (Nat.pair a b) = Part.some (add a b) := by
  unfold add
  conv_lhs => rw [addCode, Code.eval_fixedPoint, eval_cAddWith]
  rfl

/-- `addLimIndex` is jointly injective in both arguments. -/
@[simp]
theorem addLimIndex_inj {a₁ e₁ a₂ e₂ : ℕ} :
    addLimIndex a₁ e₁ = addLimIndex a₂ e₂ ↔ a₁ = a₂ ∧ e₁ = e₂ :=
  addLimIdx_inj

/-- Relative to every oracle `Y`, the program `addLimIndex a e` computes `n ↦ add a (φ^Y_e n)`. -/
@[simp]
theorem eval_addLimIndex (Y : Set ℕ) (a e n : ℕ) :
    Code.eval Y.oracle (ofNat Code (addLimIndex a e)) n =
      (Code.eval Y.oracle (ofNat Code e) n).map (add a) := by
  rw [addLimIndex, addLimIdx, ofNat_encode, Code.eval_curry, addLimCode, Code.eval_comp]
  have hl : Code.eval Y.oracle (Code.comp Code.left Code.left) (Nat.pair (Nat.pair a e) n) =
      Part.some a := by
    rw [Code.eval_comp, Code.eval_left, Nat.unpair_pair, PFun.some_bind, Code.eval_left,
      Nat.unpair_pair]
  rw [Code.eval_pair_of_left_eq_some hl, Set.oracle_eq_indicator]
  have huniv : Code.eval ((Y.indicator 1 : ℕ → ℕ) : ℕ →. ℕ)
      (Code.comp Code.universal (Code.pair (Code.comp Code.right Code.left) Code.right))
      (Nat.pair (Nat.pair a e) n) =
      Code.eval ((Y.indicator 1 : ℕ → ℕ) : ℕ →. ℕ) (ofNat Code e) n := by
    rw [Code.eval_comp_pair (a := e) (b := n) (by simp) (by simp), Code.eval_universal]
  rw [huniv]
  refine Part.ext fun y => ?_
  rw [Part.bind_eq_bind (g := fun z => Code.eval ((Y.indicator 1 : ℕ → ℕ) : ℕ →. ℕ) addCode z),
    Part.mem_bind_iff]
  simp only [Part.mem_map_iff]
  constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩, hy⟩
    rw [← Set.oracle_eq_indicator, eval_addCode, Part.mem_some_iff] at hy
    exact ⟨m, hm, hy.symm⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨Nat.pair a m, ⟨m, hm, rfl⟩,
      by rw [← Set.oracle_eq_indicator, eval_addCode]; exact Part.mem_some _⟩

/-- Adding the zero notation `1` on the right leaves the first operand unchanged. -/
@[simp]
theorem add_one (a : ℕ) : add a 1 = a := by
  unfold add
  rw [addWith]
  simp

/-- Adding a successor code `2 ^ c` (`c ≥ 1`) gives `2 ^ add a c`. -/
theorem add_two_pow {c : ℕ} (hc : 1 ≤ c) (a : ℕ) : add a (2 ^ c) = 2 ^ add a c := by
  unfold add
  rw [addWith]
  have hne : 2 ^ c ≠ 1 := (Nat.one_lt_two_pow (by omega)).ne'
  have hlog : powTwoLog (2 ^ c) = some c := powTwoLog_eq_some_iff.mpr ⟨hc, rfl⟩
  simp only [hne, ↓reduceIte]
  split
  · next c' h' =>
    have : c' = c := Option.some.inj (h'.symm.trans hlog)
    subst this
    rfl
  · next h' => exact absurd (h'.symm.trans hlog) (by simp)

/-- Adding a limit code `3 * 5 ^ e` produces the limit code `3 * 5 ^ addLimIndex a e`. -/
theorem add_three_mul_five_pow (a e : ℕ) : add a (3 * 5 ^ e) = 3 * 5 ^ addLimIndex a e := by
  unfold add
  rw [addWith]
  have hne : 3 * 5 ^ e ≠ 1 := three_mul_five_pow_ne_one e
  have hpow : powTwoLog (3 * 5 ^ e) = none := by
    cases h : powTwoLog (3 * 5 ^ e) with
    | none => rfl
    | some c =>
      obtain ⟨hc, heq⟩ := powTwoLog_eq_some_iff.mp h
      exact absurd heq.symm (two_pow_ne_three_mul_five_pow hc e)
  have hlim : limCodeOf (3 * 5 ^ e) = some e := limCodeOf_eq_some_iff.mpr rfl
  simp only [hne, ↓reduceIte, hlim, addLimIndex]
  split
  · next c h' => exact absurd (h'.symm.trans hpow) (by simp)
  · rfl

/-- Any malformed second operand yields the fixed non-notation `7`. -/
theorem add_of_malformed {a b : ℕ} (h1 : b ≠ 1) (h2 : ∀ c, 1 ≤ c → b ≠ 2 ^ c)
    (h3 : ∀ e, b ≠ 3 * 5 ^ e) : add a b = 7 := by
  unfold add
  rw [addWith]
  have hpow : powTwoLog b = none := by
    cases h : powTwoLog b with
    | none => rfl
    | some c =>
      obtain ⟨hc, heq⟩ := powTwoLog_eq_some_iff.mp h
      exact absurd heq (h2 c hc)
  have hlim : limCodeOf b = none := by
    cases h : limCodeOf b with
    | none => rfl
    | some e => exact absurd (limCodeOf_eq_some_iff.mp h) (h3 e)
  simp only [h1, ↓reduceIte, hlim]
  split
  · next c h' => exact absurd (h'.symm.trans hpow) (by simp)
  · rfl

/-- The fallback code `7` is never a valid notation. -/
@[simp]
theorem not_kleeneO_seven (Y : Set ℕ) : ¬ KleeneO Y 7 := by
  rw [kleeneO_iff]
  rintro ⟨α, hα⟩
  generalize h7 : (7 : ℕ) = c at hα
  cases hα with
  | one => omega
  | @succ b _ hb =>
    have : 2 ∣ 7 := h7.symm ▸ dvd_pow_self 2 (by have := hb.one_le; omega)
    omega
  | @lim e _ _ _ _ _ =>
    have : 3 ∣ 7 := h7.symm ▸ dvd_mul_right 3 (5 ^ e)
    omega

/-- If `b` is neither `1`, nor a successor code, nor a limit code, `add a b = 7`. -/
private theorem add_eq_seven_of_none {a b : ℕ} (h1 : b ≠ 1)
    (hp : powTwoLog b = none) (hl : limCodeOf b = none) : add a b = 7 :=
  add_of_malformed h1
    (fun c hc heq => by have := powTwoLog_eq_some_iff.mpr ⟨hc, heq⟩; simp [hp] at this)
    (fun e heq => by have := limCodeOf_eq_some_iff.mpr heq; simp [hl] at this)

/-- Adding any code to a positive code produces a positive code. -/
theorem one_le_add {a : ℕ} (ha : 1 ≤ a) (b : ℕ) : 1 ≤ add a b := by
  by_cases h1 : b = 1
  · rwa [h1, add_one]
  · cases hp : powTwoLog b with
    | some c =>
      obtain ⟨hc, rfl⟩ := powTwoLog_eq_some_iff.mp hp
      rw [add_two_pow hc]
      exact Nat.one_le_two_pow
    | none =>
      cases hl : limCodeOf b with
      | some e =>
        obtain rfl := limCodeOf_eq_some_iff.mp hl
        rw [add_three_mul_five_pow]
        have := Nat.one_le_pow (addLimIndex a e) 5 (by omega)
        omega
      | none =>
        rw [add_eq_seven_of_none h1 hp hl]
        omega

/-- Adding a code different from `1` to a positive code yields a code at least `2`. -/
theorem two_le_add_of_ne_one {a b : ℕ} (ha : 1 ≤ a) (hb : b ≠ 1) : 2 ≤ add a b := by
  cases hp : powTwoLog b with
  | some c =>
    obtain ⟨hc, rfl⟩ := powTwoLog_eq_some_iff.mp hp
    rw [add_two_pow hc]
    have := one_le_add ha c
    exact Nat.succ_le_of_lt (Nat.one_lt_two_pow (by omega))
  | none =>
    cases hl : limCodeOf b with
    | some e =>
      obtain rfl := limCodeOf_eq_some_iff.mp hl
      rw [add_three_mul_five_pow]
      have := Nat.one_le_pow (addLimIndex a e) 5 (by omega)
      omega
    | none =>
      rw [add_eq_seven_of_none hb hp hl]
      omega

/-! ### Ordinal addition, monotonicity, injectivity, cancellation, and inversion -/

variable {Y : Set ℕ}

private theorem add_spec {a b : ℕ} {α β : Ordinal.{0}} (ha : Denotes Y a α) (hb : Denotes Y b β) :
    Denotes Y (add a b) (α + β) ∧
      (b ≠ 1 → StarLT Y a (add a b)) ∧
      (∀ x, StarLT Y x b → StarLT Y (add a x) (add a b)) := by
  induction hb with
  | one =>
    refine ⟨?_, fun h => absurd rfl h, fun x hx => absurd hx (not_starLT_one x)⟩
    simpa [add_one] using ha
  | @succ b β hb ih =>
    obtain ⟨hden, hlt_a, hmono⟩ := ih
    have heq : add a (2 ^ b) = 2 ^ add a b := add_two_pow hb.one_le a
    have hstep : StarLT Y (add a b) (add a (2 ^ b)) :=
      heq.symm ▸ StarLT.single (StarGen.succ hden.one_le)
    refine ⟨?_, fun _ => ?_, fun x hx => ?_⟩
    · rw [heq, Order.succ_eq_add_one, ← add_assoc, ← Order.succ_eq_add_one]
      exact Denotes.succ hden
    · by_cases hb1 : b = 1
      · simpa [hb1, add_one] using hstep
      · exact (hlt_a hb1).trans hstep
    · rcases (starLT_two_pow_iff hb.one_le x).mp hx with rfl | hxb
      · exact hstep
      · exact (hmono x hxb).trans hstep
  | @lim e f β hf _ hstep ih =>
    have heq := add_three_mul_five_pow a e
    have hfe : ∀ n, add a (f n) ∈ Code.eval Y.oracle (ofNat Code (addLimIndex a e)) n := by
      intro n
      rw [eval_addLimIndex]
      exact (Part.mem_map_iff _).mpr ⟨f n, hf n, rfl⟩
    have hden_lim : Denotes Y (add a (3 * 5 ^ e)) (α + ⨆ n, β n) := by
      rw [heq, Ordinal.add_iSup]
      exact Denotes.lim hfe (fun n => (ih n).1) (fun n => (ih (n + 1)).2.2 (f n) (hstep n))
    have hgen_n : ∀ n, StarLT Y (add a (f n)) (add a (3 * 5 ^ e)) := fun n =>
      heq.symm ▸ StarLT.single (StarGen.lim (hfe n) (ih n).1.one_le)
    have hlt_lim : StarLT Y a (add a (3 * 5 ^ e)) := by
      have hf1_ne : f 1 ≠ 1 := by
        have h2 : 2 ≤ f 1 := by simpa using (hstep 0).two_le_right
        omega
      exact ((ih 1).2.1 hf1_ne).trans (hgen_n 1)
    refine ⟨hden_lim, fun _ => hlt_lim, fun x hx => ?_⟩
    rcases (starLT_three_mul_five_pow_iff e x).mp hx with rfl | ⟨n, m, hm, -, rfl | hxm⟩
    · rwa [add_one]
    · obtain rfl := Part.mem_unique hm (hf n)
      exact hgen_n n
    · obtain rfl := Part.mem_unique hm (hf n)
      exact ((ih n).2.2 x hxm).trans (hgen_n n)

/-- Notation addition adds the denoted ordinals, uniformly for every oracle `Y`. -/
theorem Denotes.add {a b : ℕ} {α β : Ordinal.{0}} (ha : Denotes Y a α) (hb : Denotes Y b β) :
    Denotes Y (add a b) (α + β) :=
  (add_spec ha hb).1

/-- `KleeneO Y` is closed under notation addition. -/
theorem add_mem_kleeneO {a b : ℕ} (ha : KleeneO Y a) (hb : KleeneO Y b) : KleeneO Y (add a b) :=
  (Denotes.add (denotes_ordinalOf ha) (denotes_ordinalOf hb)).kleeneO

/-- On valid notations, `ordinalOf` commutes with `add`. -/
theorem ordinalOf_add {a b : ℕ} (ha : KleeneO Y a) (hb : KleeneO Y b) :
    ordinalOf Y (add a b) = ordinalOf Y a + ordinalOf Y b :=
  (Denotes.add (denotes_ordinalOf ha) (denotes_ordinalOf hb)).ordinalOf_eq

/-- Adding a nonzero valid notation moves strictly `<*`-up. -/
theorem starLT_add {a b : ℕ} (ha : KleeneO Y a) (hb : KleeneO Y b) (hb1 : b ≠ 1) :
    StarLT Y a (add a b) :=
  (add_spec (denotes_ordinalOf ha) (denotes_ordinalOf hb)).2.1 hb1

/-- Left notation addition strictly preserves `<*` below valid notations. -/
theorem starLT_add_of_starLT {a x b : ℕ} (ha : KleeneO Y a) (hb : KleeneO Y b)
    (hxb : StarLT Y x b) : StarLT Y (add a x) (add a b) :=
  (add_spec (denotes_ordinalOf ha) (denotes_ordinalOf hb)).2.2 x hxb

/-- **Left injectivity** of notation addition on `O^Y`. -/
theorem add_left_inj_of_kleeneO {a x y : ℕ} (ha : KleeneO Y a) (hx : KleeneO Y x)
    (hy : KleeneO Y y) (h : add a x = add a y) : x = y := by
  obtain ⟨ξ, hx'⟩ := kleeneO_iff.mp hx
  obtain ⟨η, hy'⟩ := kleeneO_iff.mp hy
  clear hx hy
  induction hx' generalizing y η with
  | one =>
    by_contra hne
    have hlt : StarLT Y a (add a y) := starLT_add ha hy'.kleeneO (Ne.symm hne)
    rw [← h, add_one] at hlt
    exact not_starLT_self ha hlt
  | @succ x ξ hx ih =>
    cases hy' with
    | one =>
      have hlt : StarLT Y a (add a (2 ^ x)) :=
        starLT_add ha (Denotes.succ hx).kleeneO
          (Nat.one_lt_two_pow (by have := hx.one_le; omega)).ne'
      rw [h, add_one] at hlt
      exact absurd hlt (not_starLT_self ha)
    | @succ y η hy =>
      rw [add_two_pow hx.one_le, add_two_pow hy.one_le] at h
      congr 1
      exact ih (Nat.pow_right_injective le_rfl h) η hy
    | @lim e f η _ _ _ =>
      rw [add_two_pow hx.one_le, add_three_mul_five_pow] at h
      exact absurd h (two_pow_ne_three_mul_five_pow (one_le_add ha.one_le x) _)
  | @lim e f ξ _ _ _ _ =>
    cases hy' with
    | one =>
      have hlt : StarLT Y a (add a (3 * 5 ^ e)) :=
        starLT_add ha (Denotes.lim ‹_› ‹_› ‹_›).kleeneO (three_mul_five_pow_ne_one e)
      rw [h, add_one] at hlt
      exact absurd hlt (not_starLT_self ha)
    | @succ y η hy =>
      rw [add_three_mul_five_pow, add_two_pow hy.one_le] at h
      exact absurd h.symm (two_pow_ne_three_mul_five_pow (one_le_add ha.one_le y) _)
    | @lim e' g η _ _ _ =>
      rw [add_three_mul_five_pow, add_three_mul_five_pow] at h
      have heq : addLimIndex a e = addLimIndex a e' := three_mul_five_pow_inj.mp h
      rw [(addLimIndex_inj.mp heq).2]

/-- **Left cancellation** for notation addition on `O^Y`: `add a x <* add a y` implies `x <* y`. -/
theorem starLT_of_add_starLT {a x y : ℕ} (ha : KleeneO Y a) (hx : KleeneO Y x)
    (hy : KleeneO Y y) (h : StarLT Y (add a x) (add a y)) : StarLT Y x y := by
  obtain ⟨η, hy'⟩ := kleeneO_iff.mp hy
  clear hy
  induction hy' generalizing x with
  | one =>
    rw [add_one] at h
    by_cases hx1 : x = 1
    · rw [hx1, add_one] at h
      exact absurd h (not_starLT_self ha)
    · exact absurd ((starLT_add ha hx hx1).trans h) (not_starLT_self ha)
  | @succ y η hy ih =>
    rw [add_two_pow hy.one_le] at h
    rcases (starLT_two_pow_iff (one_le_add ha.one_le y) (add a x)).mp h with heq | hlt
    · rw [add_left_inj_of_kleeneO ha hx hy.kleeneO heq]
      exact StarLT.single (StarGen.succ hy.one_le)
    · exact (ih hx hlt).trans (StarLT.single (StarGen.succ hy.one_le))
  | @lim e f η hf hd _ ih =>
    rw [add_three_mul_five_pow] at h
    rcases (starLT_three_mul_five_pow_iff (addLimIndex a e) (add a x)).mp h with
      h1 | ⟨n, m, hm, -, heq | hlt⟩
    · by_cases hx1 : x = 1
      · rw [hx1]
        exact StarLT.single (StarGen.zero (by have := Nat.one_le_pow e 5 (by omega); omega))
      · have := two_le_add_of_ne_one ha.one_le hx1
        omega
    · rw [eval_addLimIndex, Part.mem_map_iff] at hm
      obtain ⟨u, hu, rfl⟩ := hm
      obtain rfl : u = f n := Part.mem_unique hu (hf n)
      rw [add_left_inj_of_kleeneO ha hx (hd n).kleeneO heq]
      exact StarLT.single (StarGen.lim (hf n) (hd n).one_le)
    · rw [eval_addLimIndex, Part.mem_map_iff] at hm
      obtain ⟨u, hu, rfl⟩ := hm
      obtain rfl : u = f n := Part.mem_unique hu (hf n)
      exact (ih n hx hlt).trans (StarLT.single (StarGen.lim (hf n) (hd n).one_le))

/-- Limit-case step for `denotes_of_denotes_add`. -/
private theorem denotes_of_denotes_add_lim {a e e' : ℕ} {α : Ordinal.{0}} {g : ℕ → ℕ}
    {γ : ℕ → Ordinal.{0}} (ha : Denotes Y a α) (hidx : addLimIndex a e = e')
    (hg' : ∀ n, g n ∈ Code.eval Y.oracle (ofNat Code e') n)
    (hstep : ∀ n, StarLT Y (g n) (g (n + 1)))
    (ih : ∀ n u, add a u = g n → ∃ β ≤ γ n, Denotes Y u β) :
    ∃ β ≤ ⨆ n, γ n, Denotes Y (3 * 5 ^ e) β := by
  subst hidx
  have hmem : ∀ n, ∃ u ∈ Code.eval Y.oracle (ofNat Code e) n, add a u = g n := fun n => by
    have hn := hg' n
    rw [eval_addLimIndex, Part.mem_map_iff] at hn
    exact hn
  let f : ℕ → ℕ := fun n => (hmem n).choose
  have hf : ∀ n, f n ∈ Code.eval Y.oracle (ofNat Code e) n := fun n => (hmem n).choose_spec.1
  have hfg : ∀ n, add a (f n) = g n := fun n => (hmem n).choose_spec.2
  have hinv : ∀ n, ∃ β ≤ γ n, Denotes Y (f n) β := fun n => ih n (f n) (hfg n)
  let β : ℕ → Ordinal.{0} := fun n => (hinv n).choose
  have hβle : ∀ n, β n ≤ γ n := fun n => (hinv n).choose_spec.1
  have hβ : ∀ n, Denotes Y (f n) (β n) := fun n => (hinv n).choose_spec.2
  have hf_step : ∀ n, StarLT Y (f n) (f (n + 1)) := fun n =>
    starLT_of_add_starLT ha.kleeneO (hβ n).kleeneO (hβ (n + 1)).kleeneO
      (by rw [hfg n, hfg (n + 1)]; exact hstep n)
  exact ⟨⨆ n, β n, ciSup_mono Ordinal.bddAbove_of_small hβle, Denotes.lim hf hβ hf_step⟩

/-- **Inversion** for notation addition: if `a ∈ O^Y` and `add a b` denotes `γ`, then `b` denotes
some ordinal `β ≤ γ`. -/
theorem denotes_of_denotes_add {a b : ℕ} {α γ : Ordinal.{0}} (ha : Denotes Y a α)
    (hg : Denotes Y (add a b) γ) : ∃ β ≤ γ, Denotes Y b β := by
  generalize hceq : add a b = c at hg
  induction hg generalizing b with
  | one =>
    by_cases h1 : b = 1
    · exact ⟨0, le_rfl, h1 ▸ Denotes.one⟩
    · have := two_le_add_of_ne_one ha.one_le h1
      omega
  | @succ c γ hc ih =>
    by_cases h1 : b = 1
    · exact ⟨0, bot_le, h1 ▸ Denotes.one⟩
    · cases hp : powTwoLog b with
      | some u =>
        obtain ⟨hu, rfl⟩ := powTwoLog_eq_some_iff.mp hp
        rw [add_two_pow hu] at hceq
        obtain ⟨β, hβγ, hβ⟩ := ih (Nat.pow_right_injective le_rfl hceq)
        exact ⟨Order.succ β, Order.succ_le_succ hβγ, Denotes.succ hβ⟩
      | none =>
        cases hl : limCodeOf b with
        | some e =>
          obtain rfl := limCodeOf_eq_some_iff.mp hl
          rw [add_three_mul_five_pow] at hceq
          exact absurd hceq.symm (two_pow_ne_three_mul_five_pow hc.one_le _)
        | none =>
          have h7 := add_eq_seven_of_none (a := a) h1 hp hl
          rw [h7] at hceq
          exact absurd (hceq ▸ (Denotes.succ hc).kleeneO) (not_kleeneO_seven Y)
  | @lim e' g γ hg' hd hstep ih =>
    by_cases h1 : b = 1
    · exact ⟨0, bot_le, h1 ▸ Denotes.one⟩
    · cases hp : powTwoLog b with
      | some u =>
        obtain ⟨hu, rfl⟩ := powTwoLog_eq_some_iff.mp hp
        rw [add_two_pow hu] at hceq
        exact absurd hceq (two_pow_ne_three_mul_five_pow (one_le_add ha.one_le u) e')
      | none =>
        cases hl : limCodeOf b with
        | some e =>
          obtain rfl := limCodeOf_eq_some_iff.mp hl
          rw [add_three_mul_five_pow] at hceq
          exact denotes_of_denotes_add_lim ha (three_mul_five_pow_inj.mp hceq) hg' hstep
            (fun n _ hu => ih n hu)
        | none =>
          have h7 := add_eq_seven_of_none (a := a) h1 hp hl
          rw [h7] at hceq
          exact absurd (hceq ▸ (Denotes.lim hg' hd hstep).kleeneO) (not_kleeneO_seven Y)

/-- If `a ∈ O^Y` and `add a b ∈ O^Y`, then `b ∈ O^Y`. -/
theorem kleeneO_right_of_kleeneO_add {a b : ℕ} (ha : KleeneO Y a) (hab : KleeneO Y (add a b)) :
    KleeneO Y b :=
  let ⟨_, _, hβ⟩ := denotes_of_denotes_add (denotes_ordinalOf ha) (denotes_ordinalOf hab)
  hβ.kleeneO

/-- If `a ∈ O^Y` and `add a b ∈ O^Y`, then `ordinalOf Y b ≤ ordinalOf Y (add a b)`. -/
theorem ordinalOf_le_ordinalOf_add {a b : ℕ} (ha : KleeneO Y a) (hab : KleeneO Y (add a b)) :
    ordinalOf Y b ≤ ordinalOf Y (add a b) := by
  obtain ⟨β, hβle, hβ⟩ := denotes_of_denotes_add (denotes_ordinalOf ha) (denotes_ordinalOf hab)
  rwa [hβ.ordinalOf_eq]

/-! ### Sanity checks -/

/-- `add a 2 = 2 ^ a`. -/
@[simp]
theorem add_two (a : ℕ) : add a 2 = 2 ^ a := by
  simpa using add_two_pow (c := 1) le_rfl a

/-- Adding the zero notation `1` on the left preserves the denoted ordinal. -/
theorem ordinalOf_one_add {b : ℕ} (hb : KleeneO Y b) : ordinalOf Y (add 1 b) = ordinalOf Y b := by
  rw [ordinalOf_add one hb, denotes_one_iff.mpr rfl |>.ordinalOf_eq, zero_add]

/-- Strict increase fails for `b = 1`: `a` is not `<*`-below `add a 1 = a`. -/
theorem not_starLT_add_one {a : ℕ} (ha : KleeneO Y a) : ¬ StarLT Y a (add a 1) := by
  rw [add_one]
  exact fun h => lt_irrefl (ordinalOf Y a)
    ((denotes_ordinalOf ha).lt_of_starLT (denotes_ordinalOf ha) h)

/-- With fallback `7`, `add 1 128 = add 1 (2 ^ 7) = 2 ^ 7 = 128`. -/
theorem add_one_128 : add 1 128 = 128 := by
  have h128 : (128 : ℕ) = 2 ^ 7 := rfl
  have h7 : add 1 7 = 7 :=
    add_of_malformed (by omega)
      (fun c hc heq => by
        have := Nat.dvd_of_mod_eq_zero (show 7 % 2 = 0 by
          have : 2 ∣ 2 ^ c := dvd_pow_self 2 (by omega)
          rw [← heq] at this
          exact Nat.mod_eq_zero_of_dvd this)
        omega)
      (fun e heq => by
        have : 3 ∣ 7 := heq ▸ dvd_mul_right 3 (5 ^ e)
        omega)
  rw [h128, add_two_pow (by omega : 1 ≤ 7), h7]

/-- `128 = 2 ^ 7` is not a valid notation. -/
theorem not_kleeneO_128 (Y : Set ℕ) : ¬ KleeneO Y 128 := by
  rw [show (128 : ℕ) = 2 ^ 7 from rfl, two_pow_iff (by omega : 1 ≤ 7)]
  exact not_kleeneO_seven Y

end TauCeti.KleeneO
