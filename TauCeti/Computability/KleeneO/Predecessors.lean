/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.KleeneO.Basic
public import TauCeti.Computability.RE
import TauCeti.Computability.Enumeration.Domain
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.SingleOracle.Primrec
import TauCeti.Computability.SingleOracle.Staged.Search

/-!
# Uniform c.e. enumeration of `<*`-predecessors

This file shows that the predecessor relation `TauCeti.KleeneO.StarLT Y` (`<*`) is uniformly
c.e. in the oracle `Y`: a single oracle program `TauCeti.KleeneO.starLTCode` halts on
`Nat.pair a b` relative to `Y.oracle` exactly when `b <* a`. Specializing its first input yields
a primitive recursive family of programs `TauCeti.KleeneO.predCode a` whose domain relative to
`Y.oracle` is `{b | StarLT Y b a}`.

Specializing to the empty oracle `∅` gives `REPred` for `StarLT ∅` and a primitive recursive
function producing ordinary Mathlib program indices for the predecessor sets `{b | StarLT ∅ b a}`.

## Main definitions

* `TauCeti.KleeneO.starLTCode`: a single oracle program recognizing `StarLT Y b a` on
  `Nat.pair a b`, uniformly for every oracle `Y`.
* `TauCeti.KleeneO.predCode`: the primitive recursive family of oracle programs whose domain
  relative to `Y.oracle` is `{b | StarLT Y b a}`.

## Main results

* `TauCeti.KleeneO.exists_code_starLT`, `TauCeti.KleeneO.dom_eval_starLTCode`: uniform
  semidecidability of `StarLT Y` across all oracles `Y`.
* `TauCeti.KleeneO.primrec_predCode`, `TauCeti.KleeneO.dom_eval_predCode`: primitive
  recursiveness and domain characterization of `predCode`.
* `TauCeti.KleeneO.rePred_starLT`: `StarLT ∅` is c.e.
* `TauCeti.KleeneO.exists_primrec_predecessor_index`: a primitive recursive index function for
  ordinary Mathlib codes enumerating `{b | StarLT ∅ b a}`.
* `TauCeti.KleeneO.setOf_dom_eval_predCode_one`,
  `TauCeti.KleeneO.setOf_dom_eval_predCode_two_pow`: predecessor sets at `1` and `2 ^ a`.

## References

* E. P. Astor, D. D. Dzhafarov, A. Montalbán, R. Solomon, and L. B. Westrick, *The determined
  property of Baire in reverse math*, arXiv:1809.03940v3, Section 2.3.
-/

public section

open Encodable Denumerable TauCeti.Oracle.Single

namespace TauCeti.KleeneO

/-! ### Bounded verification of `<*`-chains -/

/-- Check at fuel `k` against the finite oracle prefix `l` whether `u` is a generator predecessor
of `v`. -/
private def starGenStep (l : List ℕ) (k u v : ℕ) : Bool :=
  decide (u = 1 ∧ 2 ≤ v) ||
    decide (1 ≤ u ∧ v = 2 ^ u) ||
    (decide (1 ≤ u) &&
      (List.range (v + 1)).any fun e =>
        decide (v = 3 * 5 ^ e) &&
        (List.range (k + 1)).any fun n =>
          (Code.evaln (fun z => l[z]?) k (ofNat Code e) n).map Code.Halt.output == some u)

private theorem primrec_starGenStep :
    Primrec fun p : List ℕ × ℕ × ℕ × ℕ => starGenStep p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  open Primrec in
  let Q := List ℕ × ℕ × ℕ × ℕ
  have hl : Primrec (fun p : Q => p.1) := fst
  have hk : Primrec (fun p : Q => p.2.1) := fst.comp snd
  have hu : Primrec (fun p : Q => p.2.2.1) := fst.comp (snd.comp snd)
  have hv : Primrec (fun p : Q => p.2.2.2) := snd.comp (snd.comp snd)
  have hzero : Primrec (fun p : Q => decide (p.2.2.1 = 1 ∧ 2 ≤ p.2.2.2)) :=
    ((Primrec.eq.comp hu (const 1)).and (nat_le.comp (const 2) hv)).decide
  have hsucc : Primrec (fun p : Q => decide (1 ≤ p.2.2.1 ∧ p.2.2.2 = 2 ^ p.2.2.1)) :=
    ((nat_le.comp (const 1) hu).and (Primrec.eq.comp hv (nat_pow.comp (const 2) hu))).decide
  have hlim_n : Primrec₂ fun (qe : Q × ℕ) (n : ℕ) =>
      (Code.evaln (fun z => qe.1.1[z]?) qe.1.2.1 (ofNat Code qe.2) n).map Code.Halt.output ==
        some qe.1.2.2.1 :=
    ((Primrec.eq.comp (option_map (Code.primrec_evaln_list.comp <|
      (hl.comp (fst.comp fst)).pair <| (hk.comp (fst.comp fst)).pair <|
        ((Primrec.ofNat Code).comp (snd.comp fst)).pair snd)
      (Code.Halt.primrec_output.comp snd).to₂)
      (option_some.comp (hu.comp (fst.comp fst)))).decide).to₂.of_eq fun _ _ =>
        Bool.eq_iff_iff.mpr (by simp)
  have hlim_e : Primrec₂ fun (p : Q) (e : ℕ) =>
      decide (p.2.2.2 = 3 * 5 ^ e) &&
        (List.range (p.2.1 + 1)).any fun n =>
          (Code.evaln (fun z => p.1[z]?) p.2.1 (ofNat Code e) n).map Code.Halt.output ==
            some p.2.2.1 :=
    Primrec.and.comp
      ((Primrec.eq.comp (hv.comp fst) (nat_mul.comp (const 3) (nat_pow.comp (const 5) snd))).decide)
      (list_any (list_range.comp (Primrec.succ.comp (hk.comp fst))) hlim_n)
  have hlim : Primrec (fun p : Q =>
      decide (1 ≤ p.2.2.1) &&
        (List.range (p.2.2.2 + 1)).any fun e =>
          decide (p.2.2.2 = 3 * 5 ^ e) &&
          (List.range (p.2.1 + 1)).any fun n =>
            (Code.evaln (fun z => p.1[z]?) p.2.1 (ofNat Code e) n).map Code.Halt.output ==
              some p.2.2.1) :=
    Primrec.and.comp ((nat_le.comp (const 1) hu).decide)
      (list_any (list_range.comp (Primrec.succ.comp hv)) hlim_e)
  exact Primrec.or.comp (Primrec.or.comp hzero hsucc) hlim

private theorem starGenStep_sound (Y : Set ℕ) {k u v : ℕ}
    (h : starGenStep ((List.range k).map (Y.indicator 1)) k u v = true) : StarGen Y u v := by
  simp only [starGenStep, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, List.mem_range, beq_iff_eq, Option.map_eq_some_iff] at h
  rcases h with (⟨rfl, hv⟩ | ⟨hu, rfl⟩) | ⟨hu, e, -, rfl, n, -, d, hd, hdu⟩
  · exact StarGen.zero hv
  · exact StarGen.succ hu
  · rw [Code.evaln_range_map] at hd
    have hmem : u ∈ Code.eval Y.oracle (ofNat Code e) n :=
      (Code.mem_eval_iff_exists_evaln (O := Y.oracle)
        (σ := fun z => some (Y.indicator 1 z)) (by simp [Set.oracle_apply, eq_comm])).mpr
        ⟨k, d, hd, hdu⟩
    exact StarGen.lim hmem hu

private theorem starGenStep_mono (Y : Set ℕ) {k₁ k₂ u v : ℕ} (hk : k₁ ≤ k₂)
    (h : starGenStep ((List.range k₁).map (Y.indicator 1)) k₁ u v = true) :
    starGenStep ((List.range k₂).map (Y.indicator 1)) k₂ u v = true := by
  simp only [starGenStep, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, List.mem_range, beq_iff_eq, Option.map_eq_some_iff] at h ⊢
  rcases h with (hz | hs) | ⟨hu, e, he, hv, n, hn, d, hd, hdu⟩
  · exact Or.inl (Or.inl hz)
  · exact Or.inl (Or.inr hs)
  · rw [Code.evaln_range_map] at hd
    refine Or.inr ⟨hu, e, he, hv, n, by omega, d, ?_, hdu⟩
    rw [Code.evaln_range_map]
    exact Code.evaln_mono hk hd

private theorem exists_starGenStep (Y : Set ℕ) {u v : ℕ} (h : StarGen Y u v) :
    ∃ k, starGenStep ((List.range k).map (Y.indicator 1)) k u v = true := by
  cases h with
  | zero hv =>
    exact ⟨0, by simp [starGenStep, hv]⟩
  | succ hu =>
    exact ⟨0, by simp [starGenStep, hu]⟩
  | @lim e n _ hm hu =>
    obtain ⟨k, d, hd, hdu⟩ :=
      (Code.mem_eval_iff_exists_evaln (O := Y.oracle)
        (σ := fun z => some (Y.indicator 1 z)) (by simp [Set.oracle_apply, eq_comm])).mp hm
    have hn : n < k := Code.evaln_bound hd
    have he : e < 3 * 5 ^ e + 1 := by
      have h1 : e < 5 ^ e := by
        simpa using Nat.pow_lt_pow_right (a := 5) (by omega : 1 < 5) (Nat.lt_succ_self e) |>
          fun _ => Nat.lt_pow_self (by omega : 1 < 5)
      omega
    refine ⟨k, ?_⟩
    simp only [starGenStep, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true, List.mem_range, beq_iff_eq, Option.map_eq_some_iff]
    refine Or.inr ⟨hu, e, he, rfl, n, by omega, d, ?_, hdu⟩
    rwa [Code.evaln_range_map]

/-- Check at fuel `k` against the finite oracle prefix `l` whether `b :: (cs ++ [a])` is a chain
of `StarGen` steps from `b` to `a`. -/
private def starChainCheck (l : List ℕ) (k b a : ℕ) (cs : List ℕ) : Bool :=
  let nodes := b :: (cs ++ [a])
  (List.range (cs.length + 1)).all fun i =>
    starGenStep l k (nodes.getD i 0) (nodes.getD (i + 1) 0)

private theorem primrec_starChainCheck :
    Primrec fun p : List ℕ × ℕ × ℕ × ℕ × List ℕ =>
      starChainCheck p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  open Primrec in
  let Q := List ℕ × ℕ × ℕ × ℕ × List ℕ
  have hl : Primrec (fun p : Q => p.1) := fst
  have hk : Primrec (fun p : Q => p.2.1) := fst.comp snd
  have hb : Primrec (fun p : Q => p.2.2.1) := fst.comp (snd.comp snd)
  have ha : Primrec (fun p : Q => p.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have hcs : Primrec (fun p : Q => p.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have hnodes : Primrec (fun p : Q => p.2.2.1 :: (p.2.2.2.2 ++ [p.2.2.2.1])) :=
    list_cons.comp hb (list_append.comp hcs (list_cons.comp ha (const [])))
  have hget (f : Q × ℕ → ℕ) (hf : Primrec f) :
      Primrec fun qi : Q × ℕ => (qi.1.2.2.1 :: (qi.1.2.2.2.2 ++ [qi.1.2.2.2.1])).getD (f qi) 0 :=
    (option_getD.comp (list_getElem?.comp (hnodes.comp fst) hf) (const 0)).of_eq fun _ => by
      simp [List.getD_eq_getElem?_getD]
  have hstep : Primrec₂ fun (p : Q) (i : ℕ) =>
      starGenStep p.1 p.2.1
        ((p.2.2.1 :: (p.2.2.2.2 ++ [p.2.2.2.1])).getD i 0)
        ((p.2.2.1 :: (p.2.2.2.2 ++ [p.2.2.2.1])).getD (i + 1) 0) :=
    primrec_starGenStep.comp <| (hl.comp fst).pair <| (hk.comp fst).pair <|
      (hget _ snd).pair (hget _ (Primrec.succ.comp snd))
  exact list_all (list_range.comp (Primrec.succ.comp (list_length.comp hcs))) hstep

private theorem starChainCheck_sound (Y : Set ℕ) {k a : ℕ} :
    ∀ {b : ℕ} {cs : List ℕ},
      starChainCheck ((List.range k).map (Y.indicator 1)) k b a cs = true → StarLT Y b a
  | b, [], h => by
    simp only [starChainCheck, List.nil_append, List.length_nil, Nat.zero_add, List.range_one,
      List.all_cons, List.all_nil, Bool.and_true, List.getD_cons_zero, List.getD_cons_succ] at h
    exact StarLT.single (starGenStep_sound Y h)
  | b, c :: cs, h => by
    simp only [starChainCheck, List.cons_append, List.length_cons, List.all_eq_true,
      List.mem_range] at h
    have h0 : starGenStep ((List.range k).map (Y.indicator 1)) k b c = true := by
      simpa using h 0 (Nat.succ_pos _)
    have htail : starChainCheck ((List.range k).map (Y.indicator 1)) k c a cs = true := by
      simp only [starChainCheck, List.all_eq_true, List.mem_range]
      intro i hi
      simpa [Nat.succ_eq_add_one] using h (i + 1) (Nat.succ_lt_succ hi)
    exact (StarLT.single (starGenStep_sound Y h0)).trans (starChainCheck_sound Y htail)

private theorem exists_starChainCheck (Y : Set ℕ) {b a : ℕ} (h : StarLT Y b a) :
    ∃ k cs, starChainCheck ((List.range k).map (Y.indicator 1)) k b a cs = true := by
  induction h using StarLT.head_induction_on with
  | single h =>
    obtain ⟨k, hk⟩ := exists_starGenStep Y h
    exact ⟨k, [], by simpa [starChainCheck] using hk⟩
  | @head b c _ hbc _ ih =>
    obtain ⟨k₁, hk₁⟩ := exists_starGenStep Y hbc
    obtain ⟨k₂, cs, hcs⟩ := ih
    let k := max k₁ k₂
    refine ⟨k, c :: cs, ?_⟩
    simp only [starChainCheck, List.cons_append, List.length_cons, List.all_eq_true,
      List.mem_range] at hcs ⊢
    intro i hi
    cases i with
    | zero => exact starGenStep_mono Y (le_max_left k₁ k₂) hk₁
    | succ i =>
      exact starGenStep_mono Y (le_max_right k₁ k₂) (hcs i (Nat.lt_of_succ_lt_succ hi))

/-- Witness predicate fed to `Code.exists_code_dom_iff_exists_answers`: input `x` codes
`Nat.pair a b`, and step `k` encodes both the fuel `k` and the intermediate chain
`ofNat (List ℕ) k.unpair.2`. -/
private def starLTWitness (q : ℕ × ℕ × List ℕ) : Bool :=
  starChainCheck q.2.2 q.2.1 q.1.unpair.2 q.1.unpair.1 (ofNat (List ℕ) q.2.1.unpair.2)

private theorem primrec_starLTWitness : Primrec starLTWitness := by
  open Primrec in
  exact primrec_starChainCheck.comp <| (snd.comp snd).pair <| (fst.comp snd).pair <|
    (snd.comp (Primrec.unpair.comp fst)).pair <|
      (fst.comp (Primrec.unpair.comp fst)).pair <|
        (Primrec.ofNat (List ℕ)).comp (snd.comp (Primrec.unpair.comp (fst.comp snd)))

/-! ### Uniform predecessor programs -/

/-- A single oracle program semidecides `StarLT Y b a` on `Nat.pair a b`, uniformly for every
oracle `Y : Set ℕ`. -/
theorem exists_code_starLT :
    ∃ c : Code, ∀ (Y : Set ℕ) (a b : ℕ),
      (Code.eval Y.oracle c (Nat.pair a b)).Dom ↔ StarLT Y b a := by
  obtain ⟨c, hc⟩ := Code.exists_code_dom_iff_exists_answers primrec_starLTWitness
  refine ⟨c, fun Y a b => ?_⟩
  rw [Set.oracle_eq_indicator, hc (Y.indicator 1) (Nat.pair a b)]
  simp only [starLTWitness, Nat.unpair_pair]
  constructor
  · rintro ⟨k, hk⟩
    exact starChainCheck_sound Y hk
  · intro h
    obtain ⟨k₀, cs, hcs⟩ := exists_starChainCheck Y h
    let k := Nat.pair k₀ (encode cs)
    refine ⟨k, ?_⟩
    simp only [k, Nat.unpair_pair, ofNat_encode]
    simp only [starChainCheck, List.all_eq_true, List.mem_range] at hcs ⊢
    intro i hi
    exact starGenStep_mono Y (Nat.left_le_pair k₀ (encode cs)) (hcs i hi)

/-- A fixed oracle program whose domain on `Nat.pair a b` relative to `Y.oracle` is
`StarLT Y b a`. -/
noncomputable def starLTCode : Code :=
  exists_code_starLT.choose

/-- `starLTCode` halts on `Nat.pair a b` relative to `Y.oracle` exactly when `b <* a`. -/
@[simp]
theorem dom_eval_starLTCode (Y : Set ℕ) (a b : ℕ) :
    (Code.eval Y.oracle starLTCode (Nat.pair a b)).Dom ↔ StarLT Y b a :=
  exists_code_starLT.choose_spec Y a b

/-- A primitive recursive family of oracle programs whose domain relative to `Y.oracle` is
`{b | StarLT Y b a}`. -/
noncomputable def predCode (a : ℕ) : Code :=
  starLTCode.curry a

/-- `predCode` is primitive recursive. -/
theorem primrec_predCode : Primrec predCode :=
  Code.primrec₂_curry.comp (Primrec.const starLTCode) Primrec.id

/-- Relative to every oracle `Y`, `predCode a` halts on `b` exactly when `b <* a`. -/
@[simp]
theorem dom_eval_predCode (Y : Set ℕ) (a b : ℕ) :
    (Code.eval Y.oracle (predCode a) b).Dom ↔ StarLT Y b a := by
  simp [predCode]

/-- The unrelativized relation `<*` is c.e. -/
theorem rePred_starLT : REPred fun p : ℕ × ℕ => StarLT ∅ p.1 p.2 := by
  have hcode : (starLTCode.toPartrecCode).eval =
      Code.eval (∅ : Set ℕ).oracle starLTCode := by
    rw [Code.eval_toPartrecCode (fun n => by simp)]
  have hre : REPred fun p : ℕ × ℕ => (starLTCode.toPartrecCode.eval (Nat.pair p.2 p.1)).Dom :=
    (Nat.Partrec.Code.rePred_dom_eval starLTCode.toPartrecCode).comp
      (Primrec₂.natPair.to_comp.comp Computable.snd Computable.fst)
  refine hre.of_eq fun p => ?_
  rw [hcode, dom_eval_starLTCode]

/-- There is a primitive recursive function `p` assigning to each `a : ℕ` the index of an ordinary
Mathlib program whose domain is `{b | StarLT ∅ b a}`. -/
theorem exists_primrec_predecessor_index :
    ∃ p : ℕ → ℕ, Primrec p ∧ ∀ a b,
      ((ofNat Nat.Partrec.Code (p a)).eval b).Dom ↔ StarLT ∅ b a := by
  refine ⟨fun a => encode (predCode a).toPartrecCode,
    Primrec.encode.comp (Code.primrec_toPartrecCode.comp primrec_predCode), fun a b => ?_⟩
  rw [ofNat_encode, ← Code.eval_toPartrecCode (O := (∅ : Set ℕ).oracle) (fun n => by simp),
    dom_eval_predCode]

/-! ### Predecessor sets at zero and successors -/

/-- The predecessor set enumerated by `predCode 1` is empty for every oracle `Y`. -/
theorem setOf_dom_eval_predCode_one (Y : Set ℕ) :
    {b | (Code.eval Y.oracle (predCode 1) b).Dom} = ∅ := by
  ext b
  simp

/-- For `a ≥ 1`, the predecessor set enumerated by `predCode (2 ^ a)` adds `a` to that of
`predCode a`. -/
theorem setOf_dom_eval_predCode_two_pow (Y : Set ℕ) {a : ℕ} (ha : 1 ≤ a) :
    {b | (Code.eval Y.oracle (predCode (2 ^ a)) b).Dom} =
      {b | (Code.eval Y.oracle (predCode a) b).Dom} ∪ {a} := by
  ext b
  simp [starLT_two_pow_iff ha]

end TauCeti.KleeneO
