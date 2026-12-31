/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.KleeneO.Predecessors
import TauCeti.Computability.SingleOracle.Recursion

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
   computable) binary operation on codes defined by the recursion theorem according to the outer
   code shape of its second operand (regardless of validity): `add a 1 = a`,
   `add a (2 ^ c) = 2 ^ add a c` (`c ≥ 1`), `add a (3 * 5 ^ e) = 3 * 5 ^ addLimIndex a e`
   (where program `addLimIndex a e` computes `n ↦ add a (φ^Y_e n)`), and fallback `add a b = 7`
   when `b` matches none of those three shapes.

The fallback `7` is a fixed positive code of none of the three recognized shapes, so it is never in
`KleeneO Y` and cannot manufacture the zero notation `1` from an unrecognized shape. For every
oracle `Y : Set ℕ`, we prove:

* strict `<*`-increase for every positive `a ≥ 1`:
  `b ∈ O^Y → b ≠ 1 → StarLT Y a (add a b)` and
  `b ∈ O^Y → StarLT Y x b → StarLT Y (add a x) (add a b)`;
* ordinal addition for `a ∈ O^Y`:
  `Denotes Y a α → Denotes Y b β → Denotes Y (add a b) (α + β)`;
* left cancellation for every `a : ℕ`: `add a y ∈ O^Y → add a x = add a y → x = y` and
  `add a y ∈ O^Y → StarLT Y (add a x) (add a y) → StarLT Y x y`;
* inversion for every positive `a ≥ 1`: `add a b ∈ O^Y ↔ a ∈ O^Y ∧ b ∈ O^Y`, and if
  `add a b` denotes `γ` then `b` denotes some `β ≤ γ` (with `add a b ∈ O^Y → b ∈ O^Y` holding
  for all `a : ℕ`).

## Main definitions

* `TauCeti.KleeneO.restrictStarLT`: restricts an oracle program `e` to the domain of `predCode a`.
* `TauCeti.KleeneO.addLimIndex`: the program index computed by `add` on limit codes `3 * 5 ^ e`.
* `TauCeti.KleeneO.add`: Kleene notation addition `+_O`.

## Main results

* `TauCeti.KleeneO.exists_computable_transfinite_rec`,
  `TauCeti.KleeneO.transfinite_rec_eq_on_kleeneO`,
  `TauCeti.KleeneO.exists_code_transfinite_rec`: effective transfinite recursion along `<_O`.
* `TauCeti.KleeneO.primrec₂_add`, `TauCeti.KleeneO.computable₂_add`,
  `TauCeti.KleeneO.primrec₂_addLimIndex`: totality and primitive recursiveness of `add` and
  `addLimIndex`.
* `TauCeti.KleeneO.add_one`, `TauCeti.KleeneO.add_two_pow`,
  `TauCeti.KleeneO.add_three_mul_five_pow`, `TauCeti.KleeneO.add_of_malformed`: defining
  equations of `add`.
* `TauCeti.KleeneO.Denotes.add`, `TauCeti.KleeneO.ordinalOf_add`,
  `TauCeti.KleeneO.starLT_add`, `TauCeti.KleeneO.add_starLT_add_of_starLT`: ordinal addition and
  monotonicity.
* `TauCeti.KleeneO.add_left_cancel_of_kleeneO`, `TauCeti.KleeneO.starLT_of_add_starLT_add`,
  `TauCeti.KleeneO.kleeneO_add_iff`, `TauCeti.KleeneO.denotes_of_denotes_add`,
  `TauCeti.KleeneO.kleeneO_right_of_kleeneO_add`,
  `TauCeti.KleeneO.ordinalOf_le_ordinalOf_add`: cancellation and inversion.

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
  Code.comp e (Code.restrictId (predCode a))

/-- `restrictStarLT` is primitive recursive in both the program and the bound. -/
theorem primrec₂_restrictStarLT : Primrec₂ restrictStarLT :=
  Code.primrec₂_comp.comp Primrec.fst
    (Code.primrec_restrictId.comp (primrec_predCode.comp Primrec.snd))

/-- Evaluation of `restrictStarLT e a` relative to `Y.oracle` runs `e` when `b <* a` and diverges
otherwise. -/
@[simp]
theorem eval_restrictStarLT (Y : Set ℕ) (e : Code) (a b : ℕ) :
    Code.eval Y.oracle (restrictStarLT e a) b =
      Part.assert (StarLT Y b a) fun _ => Code.eval Y.oracle e b := by
  rw [restrictStarLT, Code.eval_comp, Code.eval_restrictId]
  refine (Part.bind_map _ _ _).trans ?_
  refine Part.ext fun y => ?_
  simp [Part.mem_bind_iff, Part.mem_assert_iff, exists_and_right, ← Part.dom_iff_mem]

/-- `restrictStarLT e a` computes `PFun.res G {b | StarLT Y b a}` relative to `Y.oracle` if and
only if `e` computes `G` on the `<*`-predecessors of `a`. -/
theorem eval_restrictStarLT_eq_res_iff {Y : Set ℕ} {G : ℕ → ℕ} {e : Code} {a : ℕ} :
    Code.eval Y.oracle (restrictStarLT e a) = PFun.res G {b | StarLT Y b a} ↔
      ∀ b, StarLT Y b a → Code.eval Y.oracle e b = Part.some (G b) := by
  rw [PFun.ext_iff]
  simp only [eval_restrictStarLT, PFun.mem_res, Part.mem_assert_iff, Set.mem_ofPred_eq,
    Part.ext_iff, Part.mem_some_iff]
  exact ⟨fun h b hba y =>
      ⟨fun hy => ((h b y).mp ⟨hba, hy⟩).2.symm, fun hy => ((h b y).mpr ⟨hba, hy.symm⟩).2⟩,
    fun h b y =>
      ⟨fun ⟨hba, hy⟩ => ⟨hba, ((h b hba y).mp hy).symm⟩,
       fun ⟨hba, hy⟩ => ⟨hba, (h b hba y).mpr hy.symm⟩⟩⟩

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
    fun Y a => eval_restrictStarLT_eq_res_iff.mpr fun b _ => hG_eval Y.oracle b⟩

/-- Uniqueness on `O^Y` for a function satisfying an effective transfinite recursion equation on
`O^Y`: if for every `a ∈ O^Y` there is a program `e` computing `PFun.res G {b | StarLT Y b a}`
with `G a = F a e`, and `F a e` returns `H a` whenever `e` computes
`PFun.res H {b | StarLT Y b a}`, then `G` agrees with `H` on `KleeneO Y`. -/
theorem transfinite_rec_eq_on_kleeneO {Y : Set ℕ} {F : ℕ → Code → ℕ} {G H : ℕ → ℕ}
    (hG : ∀ a, KleeneO Y a →
      ∃ e : Code, G a = F a e ∧ Code.eval Y.oracle e = PFun.res G {b | StarLT Y b a})
    (hH : ∀ a, KleeneO Y a → ∀ e : Code,
      Code.eval Y.oracle e = PFun.res H {b | StarLT Y b a} → F a e = H a) :
    ∀ a, KleeneO Y a → G a = H a := by
  intro a
  refine (wellFounded_ltO (Y := Y)).induction (C := fun a => KleeneO Y a → G a = H a) a
    fun a ih ha => ?_
  obtain ⟨e, hGe, hres⟩ := hG a ha
  rw [hGe]
  refine hH a ha e ?_
  rw [hres]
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

/-! ### Construction of notation addition `+_O` -/

/-- The limit-index compiler parameterized by `self`. -/
private noncomputable def addLimIdx (self : Code) (a e : ℕ) : ℕ :=
  encode (Code.comp (self.curry a) (ofNat Code e))

private theorem primrec_addLimIdx : Primrec fun p : Code × ℕ × ℕ => addLimIdx p.1 p.2.1 p.2.2 :=
  Primrec.encode.comp <|
    Code.primrec₂_comp.comp
      (Code.primrec₂_curry.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      ((Primrec.ofNat Code).comp (Primrec.snd.comp Primrec.snd))

private theorem addLimIdx_inj {self : Code} {a₁ e₁ a₂ e₂ : ℕ} :
    addLimIdx self a₁ e₁ = addLimIdx self a₂ e₂ ↔ a₁ = a₂ ∧ e₁ = e₂ := by
  simp only [addLimIdx, encode_inj, Code.comp.injEq, Code.curry_inj, true_and]
  exact and_congr_right fun _ =>
    ⟨fun h => by simpa [encode_ofNat] using congrArg encode h, congrArg _⟩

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
      nat_pow.comp (const 2) ((Primrec.list_getD 0).comp (hL.comp fst) snd)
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

private theorem exists_code_addWith :
    ∃ c : Code, ∀ (O : ℕ →. ℕ) (self : Code) (a b : ℕ),
      Code.eval O c (Nat.pair (encode self) (Nat.pair a b)) = Part.some (addWith self a b) := by
  obtain ⟨c, hc⟩ := Code.exists_code_of_computable₂
    (f := fun (self : Code) (p : ℕ × ℕ) => addWith self p.1 p.2)
    (primrec_addWith.to_comp.comp
      ((Computable.fst.pair (Computable.fst.comp Computable.snd)).pair
        (Computable.snd.comp Computable.snd)))
  refine ⟨c, fun O self a b => ?_⟩
  simpa [encode_prod_val] using hc O self (a, b)

private noncomputable def cAddWith : Code :=
  exists_code_addWith.choose

private theorem eval_cAddWith (O : ℕ →. ℕ) (self : Code) (a b : ℕ) :
    Code.eval O cAddWith (Nat.pair (encode self) (Nat.pair a b)) =
      Part.some (addWith self a b) :=
  exists_code_addWith.choose_spec O self a b

private noncomputable def addCode : Code :=
  Code.fixedPoint cAddWith

/-- Kleene notation addition `a +_O b`. The equations apply by the outer code shape of `b`,
regardless of validity: `add a 1 = a`, `add a (2 ^ c) = 2 ^ add a c` (`c ≥ 1`), and
`add a (3 * 5 ^ e) = 3 * 5 ^ addLimIndex a e`, falling back to the fixed non-notation `7` only
when `b` matches none of those three shapes. -/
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
  conv_lhs => rw [addCode, Code.eval_fixedPoint, eval_cAddWith, ← addCode]

/-- `addLimIndex` is primitive recursive in both arguments. -/
theorem primrec₂_addLimIndex : Primrec₂ addLimIndex :=
  primrec_addLimIdx.comp ((Primrec.const addCode).pair Primrec.id)

/-- `addLimIndex` is jointly injective in both arguments. -/
@[simp]
theorem addLimIndex_inj {a₁ e₁ a₂ e₂ : ℕ} :
    addLimIndex a₁ e₁ = addLimIndex a₂ e₂ ↔ a₁ = a₂ ∧ e₁ = e₂ :=
  addLimIdx_inj

/-- Relative to every partial oracle `O`, the program `addLimIndex a e` computes
`n ↦ add a (φ^O_e n)`. -/
@[simp]
theorem eval_addLimIndex (O : ℕ →. ℕ) (a e n : ℕ) :
    Code.eval O (ofNat Code (addLimIndex a e)) n =
      (Code.eval O (ofNat Code e) n).map (add a) := by
  rw [addLimIndex, addLimIdx, ofNat_encode, Code.eval_comp]
  exact (congrArg (Part.bind _) (funext fun m => by
    rw [Code.eval_curry, eval_addCode])).trans (Part.bind_some_eq_map (add a) _)

/-- Adding the zero notation `1` on the right leaves the first operand unchanged. -/
@[simp]
theorem add_one (a : ℕ) : add a 1 = a := by
  unfold add
  rw [addWith]
  simp

/-- Adding a successor code `2 ^ c` (`c ≥ 1`) gives `2 ^ add a c`. -/
@[simp]
theorem add_two_pow {c : ℕ} (hc : 1 ≤ c) (a : ℕ) : add a (2 ^ c) = 2 ^ add a c := by
  unfold add
  rw [addWith]
  have hne : 2 ^ c ≠ 1 := (Nat.one_lt_two_pow (by omega)).ne'
  have hlog : powTwoLog (2 ^ c) = some c := powTwoLog_two_pow hc
  simp only [hne, ↓reduceIte]
  split
  · next c' h' =>
    have : c' = c := Option.some.inj (h'.symm.trans hlog)
    subst this
    rfl
  · next h' => exact absurd (h'.symm.trans hlog) (by simp)

/-- Adding a limit code `3 * 5 ^ e` produces the limit code `3 * 5 ^ addLimIndex a e`. -/
@[simp]
theorem add_three_mul_five_pow (a e : ℕ) : add a (3 * 5 ^ e) = 3 * 5 ^ addLimIndex a e := by
  unfold add
  rw [addWith]
  have hne : 3 * 5 ^ e ≠ 1 := three_mul_five_pow_ne_one e
  simp only [hne, ↓reduceIte, limCodeOf_three_mul_five_pow, addLimIndex]
  split
  · next c h' => exact absurd (h'.symm.trans (powTwoLog_three_mul_five_pow e)) (by simp)
  · rfl

/-- Any second operand `b` matching none of the three outer code shapes (`1`, `2 ^ c` with
`c ≥ 1`, or `3 * 5 ^ e`) yields the fixed non-notation `7`. -/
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

/-- Four-way shape case split on the second operand `b` of `add a b`. -/
private theorem add_shape_cases (a b : ℕ) :
    b = 1 ∨ (∃ c, 1 ≤ c ∧ b = 2 ^ c) ∨ (∃ e, b = 3 * 5 ^ e) ∨ (b ≠ 1 ∧ add a b = 7) := by
  by_cases h1 : b = 1
  · exact Or.inl h1
  · cases hp : powTwoLog b with
    | some c => exact Or.inr (Or.inl ⟨c, powTwoLog_eq_some_iff.mp hp⟩)
    | none =>
      cases hl : limCodeOf b with
      | some e => exact Or.inr (Or.inr (Or.inl ⟨e, limCodeOf_eq_some_iff.mp hl⟩))
      | none => exact Or.inr (Or.inr (Or.inr ⟨h1, add_eq_seven_of_none h1 hp hl⟩))

/-- Adding any code to a positive code produces a positive code. -/
theorem one_le_add {a : ℕ} (ha : 1 ≤ a) (b : ℕ) : 1 ≤ add a b := by
  rcases add_shape_cases a b with rfl | ⟨c, hc, rfl⟩ | ⟨e, rfl⟩ | ⟨-, h7⟩
  · rwa [add_one]
  · rw [add_two_pow hc]
    exact Nat.one_le_two_pow
  · rw [add_three_mul_five_pow]
    have := Nat.one_le_pow (addLimIndex a e) 5 (by omega)
    omega
  · rw [h7]
    omega

/-- Adding a code different from `1` to a positive code yields a code at least `2`. -/
theorem two_le_add_of_ne_one {a b : ℕ} (ha : 1 ≤ a) (hb : b ≠ 1) : 2 ≤ add a b := by
  rcases add_shape_cases a b with rfl | ⟨c, hc, rfl⟩ | ⟨e, rfl⟩ | ⟨-, h7⟩
  · exact absurd rfl hb
  · rw [add_two_pow hc]
    have := one_le_add ha c
    exact Nat.succ_le_of_lt (Nat.one_lt_two_pow (by omega))
  · rw [add_three_mul_five_pow]
    have := Nat.one_le_pow (addLimIndex a e) 5 (by omega)
    omega
  · rw [h7]
    omega

private theorem add_eq_two_pow_cases {a b c : ℕ} (hc : 1 ≤ c) (h : add a b = 2 ^ c) :
    (b = 1 ∧ a = 2 ^ c) ∨ ∃ u, 1 ≤ u ∧ b = 2 ^ u ∧ add a u = c := by
  rcases add_shape_cases a b with rfl | ⟨u, hu, rfl⟩ | ⟨e, rfl⟩ | ⟨-, h7⟩
  · exact Or.inl ⟨rfl, by simpa only [add_one] using h⟩
  · rw [add_two_pow hu] at h
    exact Or.inr ⟨u, hu, rfl, Nat.pow_right_injective le_rfl h⟩
  · rw [add_three_mul_five_pow] at h
    exact absurd h.symm (two_pow_ne_three_mul_five_pow _ _)
  · have : 2 ∣ 7 := (h.symm.trans h7) ▸ dvd_pow_self 2 (by omega)
    omega

private theorem add_eq_three_mul_five_pow_cases {a b e' : ℕ} (h : add a b = 3 * 5 ^ e') :
    (b = 1 ∧ a = 3 * 5 ^ e') ∨ ∃ e, b = 3 * 5 ^ e ∧ addLimIndex a e = e' := by
  rcases add_shape_cases a b with rfl | ⟨u, hu, rfl⟩ | ⟨e, rfl⟩ | ⟨-, h7⟩
  · exact Or.inl ⟨rfl, by simpa only [add_one] using h⟩
  · rw [add_two_pow hu] at h
    exact absurd h (two_pow_ne_three_mul_five_pow _ _)
  · rw [add_three_mul_five_pow] at h
    exact Or.inr ⟨e, rfl, three_mul_five_pow_inj.mp h⟩
  · have : 3 ∣ 7 := (h.symm.trans h7) ▸ dvd_mul_right 3 (5 ^ e')
    omega

private theorem add_zero_left_eq_zero_iff {b : ℕ} : add 0 b = 0 ↔ b = 1 := by
  constructor
  · intro h
    rcases add_shape_cases 0 b with rfl | ⟨c, hc, rfl⟩ | ⟨e, rfl⟩ | ⟨-, h7⟩
    · rfl
    · rw [add_two_pow hc] at h
      have := Nat.one_le_two_pow (n := add 0 c)
      omega
    · rw [add_three_mul_five_pow] at h
      have := Nat.one_le_pow (addLimIndex 0 e) 5 (by omega)
      omega
    · omega
  · rintro rfl
    exact add_one 0

private theorem add_zero_left_eq_one_iff {b : ℕ} : add 0 b = 1 ↔ b = 2 := by
  constructor
  · intro h
    rcases add_shape_cases 0 b with rfl | ⟨c, hc, rfl⟩ | ⟨e, rfl⟩ | ⟨-, h7⟩
    · simp at h
    · rw [add_two_pow hc] at h
      have h0 : add 0 c = 0 := by
        by_contra hne
        have := Nat.one_lt_two_pow hne
        omega
      rw [add_zero_left_eq_zero_iff.mp h0]
      rfl
    · rw [add_three_mul_five_pow] at h
      exact absurd h (three_mul_five_pow_ne_one _)
    · omega
  · rintro rfl
    rw [show (2 : ℕ) = 2 ^ 1 from rfl, add_two_pow le_rfl, add_one]
    rfl

/-! ### Ordinal addition, monotonicity, cancellation, and inversion -/

variable {Y : Set ℕ}

/-- Left notation addition strictly preserves `<*` below valid notations for any positive left
operand `a ≥ 1`. -/
theorem add_starLT_add_of_starLT {a x b : ℕ} (ha : 1 ≤ a) (hb : KleeneO Y b)
    (hxb : StarLT Y x b) : StarLT Y (add a x) (add a b) := by
  obtain ⟨β, hb'⟩ := kleeneO_iff.mp hb
  clear hb
  induction hb' generalizing x with
  | one => exact absurd hxb (not_starLT_one x)
  | @succ b β hb ih =>
    have heq : add a (2 ^ b) = 2 ^ add a b := add_two_pow hb.one_le a
    have hstep : StarLT Y (add a b) (add a (2 ^ b)) :=
      heq.symm ▸ StarLT.single (StarGen.succ (one_le_add ha b))
    rcases (starLT_two_pow_iff hb.one_le x).mp hxb with rfl | hxb'
    · exact hstep
    · exact (ih hxb').trans hstep
  | @lim e f _ hf _ hstep ih =>
    have heq := add_three_mul_five_pow a e
    have hfe : ∀ n, add a (f n) ∈ Code.eval Y.oracle (ofNat Code (addLimIndex a e)) n := by
      intro n
      rw [eval_addLimIndex]
      exact (Part.mem_map_iff _).mpr ⟨f n, hf n, rfl⟩
    have hstep' : ∀ n, StarLT Y (add a (f n)) (add a (f (n + 1))) :=
      fun n => ih (n + 1) (hstep n)
    obtain ⟨n, hxn⟩ := (starLT_lim_iff_exists hf hstep x).mp hxb
    rw [heq, starLT_lim_iff_exists hfe hstep']
    exact ⟨n, ih n hxn⟩

/-- Adding a nonzero valid notation `b ∈ O^Y` to a positive code `a ≥ 1` moves strictly
`<*`-up. -/
theorem starLT_add {a b : ℕ} (ha : 1 ≤ a) (hb : KleeneO Y b) (hb1 : b ≠ 1) :
    StarLT Y a (add a b) := by
  simpa only [add_one] using
    add_starLT_add_of_starLT ha hb (StarLT.single (StarGen.zero (by have := hb.one_le; omega)))

/-- Notation addition adds the denoted ordinals, uniformly for every oracle `Y`. -/
theorem Denotes.add {a b : ℕ} {α β : Ordinal.{0}} (ha : Denotes Y a α) (hb : Denotes Y b β) :
    Denotes Y (add a b) (α + β) := by
  induction hb with
  | one => simpa [add_one] using ha
  | @succ b β hb ih =>
    rw [add_two_pow hb.one_le a, Order.succ_eq_add_one, ← add_assoc, ← Order.succ_eq_add_one]
    exact Denotes.succ ih
  | @lim e f β hf hd hstep ih =>
    have hfe : ∀ n, KleeneO.add a (f n) ∈ Code.eval Y.oracle (ofNat Code (addLimIndex a e)) n := by
      intro n
      rw [eval_addLimIndex]
      exact (Part.mem_map_iff _).mpr ⟨f n, hf n, rfl⟩
    have hstep' : ∀ n, StarLT Y (KleeneO.add a (f n)) (KleeneO.add a (f (n + 1))) :=
      fun n => add_starLT_add_of_starLT ha.one_le (hd (n + 1)).kleeneO (hstep n)
    rw [add_three_mul_five_pow, Ordinal.add_iSup]
    exact Denotes.lim hfe ih hstep'

/-- `KleeneO Y` is closed under notation addition. -/
theorem kleeneO_add {a b : ℕ} (ha : KleeneO Y a) (hb : KleeneO Y b) : KleeneO Y (add a b) :=
  (Denotes.add (denotes_ordinalOf ha) (denotes_ordinalOf hb)).kleeneO

/-- On valid notations, `ordinalOf` commutes with `add`. -/
@[simp]
theorem ordinalOf_add {a b : ℕ} (ha : KleeneO Y a) (hb : KleeneO Y b) :
    ordinalOf Y (add a b) = ordinalOf Y a + ordinalOf Y b :=
  (Denotes.add (denotes_ordinalOf ha) (denotes_ordinalOf hb)).ordinalOf_eq

/-- If `a ∈ O^Y`, `z ∈ O^Y`, and `add a z = a`, then `z = 1`. -/
private theorem eq_one_of_add_eq_left {a z : ℕ} (ha : KleeneO Y a) (hz : KleeneO Y z)
    (h : add a z = a) : z = 1 := by
  by_contra hz1
  have hlt := starLT_add ha.one_le hz hz1
  rw [h] at hlt
  exact not_starLT_self ha hlt

private theorem add_left_cancel_of_kleeneO_aux {a x y : ℕ} (ha : KleeneO Y a) (hx : KleeneO Y x)
    (hy : KleeneO Y y) (h : add a x = add a y) : x = y := by
  obtain ⟨ξ, hx'⟩ := kleeneO_iff.mp hx
  obtain ⟨η, hy'⟩ := kleeneO_iff.mp hy
  clear hx hy
  induction hx' generalizing y η with
  | one =>
    rw [add_one] at h
    exact (eq_one_of_add_eq_left ha hy'.kleeneO h.symm).symm
  | @succ x ξ hx ih =>
    cases hy' with
    | one =>
      rw [add_one] at h
      exact eq_one_of_add_eq_left ha (Denotes.succ hx).kleeneO h
    | @succ y η hy =>
      rw [add_two_pow hx.one_le, add_two_pow hy.one_le] at h
      congr 1
      exact ih (Nat.pow_right_injective le_rfl h) η hy
    | @lim e f η _ _ _ =>
      rw [add_two_pow hx.one_le, add_three_mul_five_pow] at h
      exact absurd h (two_pow_ne_three_mul_five_pow _ _)
  | @lim e f ξ hf hd hstep _ =>
    cases hy' with
    | one =>
      rw [add_one] at h
      exact eq_one_of_add_eq_left ha (Denotes.lim hf hd hstep).kleeneO h
    | @succ y η hy =>
      rw [add_three_mul_five_pow, add_two_pow hy.one_le] at h
      exact absurd h.symm (two_pow_ne_three_mul_five_pow _ _)
    | @lim e' g η _ _ _ =>
      rw [add_three_mul_five_pow, add_three_mul_five_pow] at h
      have heq : addLimIndex a e = addLimIndex a e' := three_mul_five_pow_inj.mp h
      rw [(addLimIndex_inj.mp heq).2]

private theorem starLT_of_add_starLT_add_aux {a x y : ℕ} (ha : KleeneO Y a) (hx : KleeneO Y x)
    (hy : KleeneO Y y) (h : StarLT Y (add a x) (add a y)) : StarLT Y x y := by
  obtain ⟨η, hy'⟩ := kleeneO_iff.mp hy
  clear hy
  induction hy' generalizing x with
  | one =>
    rw [add_one] at h
    by_cases hx1 : x = 1
    · rw [hx1, add_one] at h
      exact absurd h (not_starLT_self ha)
    · exact absurd ((starLT_add ha.one_le hx hx1).trans h) (not_starLT_self ha)
  | @succ y η hy ih =>
    rw [add_two_pow hy.one_le] at h
    rcases (starLT_two_pow_iff (one_le_add ha.one_le y) (add a x)).mp h with heq | hlt
    · rw [add_left_cancel_of_kleeneO_aux ha hx hy.kleeneO heq]
      exact StarLT.single (StarGen.succ hy.one_le)
    · exact (ih hx hlt).trans (StarLT.single (StarGen.succ hy.one_le))
  | @lim e f η hf hd hstep ih =>
    have hfe : ∀ n, add a (f n) ∈ Code.eval Y.oracle (ofNat Code (addLimIndex a e)) n :=
      fun n => by
        rw [eval_addLimIndex]
        exact (Part.mem_map_iff _).mpr ⟨f n, hf n, rfl⟩
    have hstep' : ∀ n, StarLT Y (KleeneO.add a (f n)) (KleeneO.add a (f (n + 1))) :=
      fun n => add_starLT_add_of_starLT ha.one_le (hd (n + 1)).kleeneO (hstep n)
    rw [add_three_mul_five_pow, starLT_lim_iff_exists hfe hstep'] at h
    obtain ⟨n, hn⟩ := h
    exact (starLT_lim_iff_exists hf hstep x).mpr ⟨n, ih n hx hn⟩

private theorem exists_seq_of_eval_addLimIndex {a e : ℕ} {g : ℕ → ℕ}
    (hg : ∀ n, g n ∈ Code.eval Y.oracle (ofNat Code (addLimIndex a e)) n) :
    ∃ f : ℕ → ℕ, (∀ n, f n ∈ Code.eval Y.oracle (ofNat Code e) n) ∧
      ∀ n, add a (f n) = g n := by
  have hmem : ∀ n, ∃ u, u ∈ Code.eval Y.oracle (ofNat Code e) n ∧ add a u = g n := fun n => by
    simpa only [eval_addLimIndex, Part.mem_map_iff] using hg n
  exact ⟨fun n => (hmem n).choose, fun n => (hmem n).choose_spec.1,
    fun n => (hmem n).choose_spec.2⟩

/-- For every positive left operand `a ≥ 1`, `add a b ∈ O^Y` if and only if both `a ∈ O^Y` and
`b ∈ O^Y`. -/
@[simp]
theorem kleeneO_add_iff {a b : ℕ} (ha : 1 ≤ a) :
    KleeneO Y (add a b) ↔ KleeneO Y a ∧ KleeneO Y b := by
  refine ⟨fun hab => ?_, fun ⟨haO, hbO⟩ => kleeneO_add haO hbO⟩
  obtain ⟨γ, hg⟩ := kleeneO_iff.mp hab
  clear hab
  generalize hceq : add a b = c at hg
  induction hg generalizing b with
  | one =>
    by_cases h1 : b = 1
    · subst h1
      rw [add_one] at hceq
      exact ⟨hceq ▸ one, one⟩
    · have := two_le_add_of_ne_one ha h1
      omega
  | @succ c γ hc ih =>
    rcases add_eq_two_pow_cases hc.one_le hceq with ⟨rfl, rfl⟩ | ⟨u, hu, rfl, h⟩
    · exact ⟨(Denotes.succ hc).kleeneO, one⟩
    · exact ⟨(ih h).1, (two_pow_iff hu).mpr (ih h).2⟩
  | @lim e' g γ hg' hd hstep ih =>
    rcases add_eq_three_mul_five_pow_cases hceq with ⟨rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · exact ⟨(Denotes.lim hg' hd hstep).kleeneO, one⟩
    · obtain ⟨f, hf, hfg⟩ := exists_seq_of_eval_addLimIndex hg'
      have haO : KleeneO Y a := (ih 0 (hfg 0)).1
      have hfk : ∀ n, KleeneO Y (f n) := fun n => (ih n (hfg n)).2
      have hf_step : ∀ n, StarLT Y (f n) (f (n + 1)) := fun n =>
        starLT_of_add_starLT_add_aux haO (hfk n) (hfk (n + 1))
          (by rw [hfg n, hfg (n + 1)]; exact hstep n)
      exact ⟨haO, three_mul_five_pow_iff.mpr ⟨f, hf, hfk, hf_step⟩⟩

private theorem add_zero_left_spec {c : ℕ} {γ : Ordinal.{0}} (hg : Denotes Y c γ) :
    (∀ b, add 0 b = c → KleeneO Y b) ∧
    (∀ x y, add 0 x = c → add 0 y = c → x = y) ∧
    (∀ x y, add 0 y = c → StarLT Y (add 0 x) c → StarLT Y x y) := by
  induction hg with
  | one =>
    exact ⟨fun b hb => (add_zero_left_eq_one_iff.mp hb) ▸ denotes_two.kleeneO,
      fun x y hx hy => (add_zero_left_eq_one_iff.mp hx).trans
        (add_zero_left_eq_one_iff.mp hy).symm,
      fun x _ _ hlt => absurd hlt (not_starLT_one _)⟩
  | @succ c' γ' hc' ih =>
    have hpow {z : ℕ} (hz : add 0 z = 2 ^ c') :
        ∃ u, 1 ≤ u ∧ z = 2 ^ u ∧ add 0 u = c' :=
      (add_eq_two_pow_cases hc'.one_le hz).resolve_left fun ⟨_, _⟩ => by
        have := Nat.one_le_two_pow (n := c')
        omega
    refine ⟨fun b hb => ?_, fun x y hx hy => ?_, fun x y hy hlt => ?_⟩
    · obtain ⟨u, hu, rfl, h⟩ := hpow hb
      exact (two_pow_iff hu).mpr (ih.1 u h)
    · obtain ⟨u, -, rfl, hu⟩ := hpow hx
      obtain ⟨v, -, rfl, hv⟩ := hpow hy
      rw [ih.2.1 u v hu hv]
    · obtain ⟨u, hu, rfl, h⟩ := hpow hy
      rcases (starLT_two_pow_iff hc'.one_le _).mp hlt with heq | hlt'
      · rw [ih.2.1 x u heq h]
        exact StarLT.single (StarGen.succ hu)
      · exact (ih.2.2 x u h hlt').trans (StarLT.single (StarGen.succ hu))
  | @lim e' g _ hg' _ hstep ih =>
    have hlim {z : ℕ} (hz : add 0 z = 3 * 5 ^ e') :
        ∃ e, z = 3 * 5 ^ e ∧ addLimIndex 0 e = e' :=
      (add_eq_three_mul_five_pow_cases hz).resolve_left fun ⟨_, _⟩ => by
        have := Nat.one_le_pow e' 5 (by omega)
        omega
    refine ⟨fun b hb => ?_, fun x y hx hy => ?_, fun x y hy hlt => ?_⟩
    · obtain ⟨e, rfl, rfl⟩ := hlim hb
      obtain ⟨f, hf, hfg⟩ := exists_seq_of_eval_addLimIndex hg'
      have hfk : ∀ n, KleeneO Y (f n) := fun n => (ih n).1 (f n) (hfg n)
      have hf_step : ∀ n, StarLT Y (f n) (f (n + 1)) := fun n =>
        (ih (n + 1)).2.2 (f n) (f (n + 1)) (hfg (n + 1)) (by rw [hfg n]; exact hstep n)
      exact three_mul_five_pow_iff.mpr ⟨f, hf, hfk, hf_step⟩
    · obtain ⟨ex, rfl, hex⟩ := hlim hx
      obtain ⟨ey, rfl, hey⟩ := hlim hy
      rw [(addLimIndex_inj.mp (hex.trans hey.symm)).2]
    · obtain ⟨e, rfl, rfl⟩ := hlim hy
      obtain ⟨n, hn⟩ := (starLT_lim_iff_exists hg' hstep _).mp hlt
      obtain ⟨u, hu, hgu⟩ :=
        (Part.mem_map_iff _).mp (by simpa only [eval_addLimIndex] using hg' n)
      exact ((ih n).2.2 x u hgu hn).trans
        (StarLT.single (StarGen.lim hu ((ih n).1 u hgu).one_le))

/-- If `add a b ∈ O^Y`, then `b ∈ O^Y` (for every `a : ℕ`, including `a = 0`). -/
theorem kleeneO_right_of_kleeneO_add {a b : ℕ} (hab : KleeneO Y (add a b)) : KleeneO Y b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · obtain ⟨γ, hg⟩ := kleeneO_iff.mp hab
    exact (add_zero_left_spec hg).1 b rfl
  · exact ((kleeneO_add_iff ha).mp hab).2

/-- **Left cancellation** of notation addition: if `add a y ∈ O^Y`, then `add a x = add a y`
implies `x = y` (for every `a : ℕ`, including `a = 0`). -/
theorem add_left_cancel_of_kleeneO {a x y : ℕ} (hay : KleeneO Y (add a y))
    (h : add a x = add a y) : x = y := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · obtain ⟨γ, hg⟩ := kleeneO_iff.mp hay
    exact (add_zero_left_spec hg).2.1 x y h rfl
  · obtain ⟨haO, hyO⟩ := (kleeneO_add_iff ha).mp hay
    exact add_left_cancel_of_kleeneO_aux haO ((kleeneO_add_iff ha).mp (h ▸ hay)).2 hyO h

/-- **Left cancellation** for notation addition under `<*`: if `add a y ∈ O^Y`, then
`add a x <* add a y` implies `x <* y` (for every `a : ℕ`, including `a = 0`). -/
theorem starLT_of_add_starLT_add {a x y : ℕ} (hay : KleeneO Y (add a y))
    (h : StarLT Y (add a x) (add a y)) : StarLT Y x y := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · obtain ⟨γ, hg⟩ := kleeneO_iff.mp hay
    exact (add_zero_left_spec hg).2.2 x y rfl h
  · obtain ⟨haO, hyO⟩ := (kleeneO_add_iff ha).mp hay
    exact starLT_of_add_starLT_add_aux haO
      ((kleeneO_add_iff ha).mp (of_starLT hay h)).2 hyO h

/-- If `a ∈ O^Y`, then `ordinalOf Y b ≤ ordinalOf Y (add a b)` for every code `b`. -/
theorem ordinalOf_le_ordinalOf_add {a b : ℕ} (ha : KleeneO Y a) :
    ordinalOf Y b ≤ ordinalOf Y (add a b) := by
  by_cases hb : KleeneO Y b
  · rw [ordinalOf_add ha hb]
    exact le_add_self
  · rw [ordinalOf_of_not_kleeneO hb]
    exact bot_le

/-- **Inversion** for notation addition: if `a ≥ 1` and `add a b` denotes `γ`, then `b` denotes
some ordinal `β ≤ γ`. -/
theorem denotes_of_denotes_add {a b : ℕ} {γ : Ordinal.{0}} (ha : 1 ≤ a)
    (hg : Denotes Y (add a b) γ) : ∃ β ≤ γ, Denotes Y b β := by
  obtain ⟨haO, hbO⟩ := (kleeneO_add_iff ha).mp hg.kleeneO
  exact ⟨ordinalOf Y b, hg.ordinalOf_eq ▸ ordinalOf_le_ordinalOf_add haO,
    denotes_ordinalOf hbO⟩

/-! ### Sanity checks -/

/-- `add a 2 = 2 ^ a`. -/
@[simp]
theorem add_two (a : ℕ) : add a 2 = 2 ^ a := by
  simpa using add_two_pow (c := 1) le_rfl a

/-- Adding the zero notation `1` on the left preserves `ordinalOf` for every code `b`. -/
@[simp]
theorem ordinalOf_one_add (b : ℕ) : ordinalOf Y (add 1 b) = ordinalOf Y b := by
  by_cases hb : KleeneO Y b
  · rw [ordinalOf_add one hb, ordinalOf_one, zero_add]
  · have h1b : ¬ KleeneO Y (add 1 b) := fun h => hb (kleeneO_right_of_kleeneO_add h)
    rw [ordinalOf_of_not_kleeneO h1b, ordinalOf_of_not_kleeneO hb]

/-- Strict increase fails for `b = 1` on valid notations `a ∈ O^Y`: `a` is not `<*`-below
`add a 1 = a`. -/
theorem not_starLT_add_one {a : ℕ} (ha : KleeneO Y a) : ¬ StarLT Y a (add a 1) := by
  simpa only [add_one] using not_starLT_self ha

/-- With fallback `7`, `add 1 128 = add 1 (2 ^ 7) = 2 ^ 7 = 128`. -/
theorem one_add_128 : add 1 128 = 128 := by
  have h128 : (128 : ℕ) = 2 ^ 7 := rfl
  have h7 : add 1 7 = 7 := add_of_malformed (by omega)
    (fun c hc h => by
      have : 2 ∣ 7 := h ▸ dvd_pow_self 2 (by omega)
      omega)
    (fun e h => by
      have : 3 ∣ 7 := h ▸ dvd_mul_right 3 (5 ^ e)
      omega)
  rw [h128, add_two_pow (by omega : 1 ≤ 7), h7]

/-- `128 = 2 ^ 7` is not a valid notation. -/
theorem not_kleeneO_128 (Y : Set ℕ) : ¬ KleeneO Y 128 := by
  rw [show (128 : ℕ) = 2 ^ 7 from rfl, two_pow_iff (by omega : 1 ≤ 7)]
  exact not_kleeneO_seven Y

end TauCeti.KleeneO
