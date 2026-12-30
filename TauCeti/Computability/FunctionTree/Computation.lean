/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.FunctionTree.Splitting
import TauCeti.Computability.Primrec.Basic
import TauCeti.Computability.SingleOracle.Relative
import TauCeti.Data.PFun.Basic

/-!
# Computability along paths of binary function trees

This file proves the two computability theorems of Shore §9.2 for paths through a `C`-recursive
binary function tree:

1. **No-splits lemma** (`computableIn_of_noSplits`, `turingReducible_of_noSplits`): if no two
   outputs of a `C`-recursive tree `T` `c`-split relative to `C`, then any total function
   computed by `c` from `C ⊕ G` along a path `G` of `T` is already computable in `C`.
2. **The Computation Lemma** (`computableIn_indicator_of_isSplittingTree`,
   `turingReducible_of_isSplittingTree`, `turingReducible_join_of_isSplittingTree`,
   `turingReducible_of_isSplittingTree_empty`): if `G` is a path through a `C`-recursive
   `c`-splitting binary function tree and `c` computes a total function `f` from `C ⊕ G`, then
   `G` is computable in any oracle computing both `C` and `f`.

## Main results

* `TauCeti.FunctionTree.computableIn_of_noSplits`,
  `TauCeti.FunctionTree.turingReducible_of_noSplits`: Lemma 9.2.16 of Shore.
* `TauCeti.FunctionTree.computableIn_indicator_of_isSplittingTree`,
  `TauCeti.FunctionTree.turingReducible_of_isSplittingTree`,
  `TauCeti.FunctionTree.turingReducible_join_of_isSplittingTree`,
  `TauCeti.FunctionTree.turingReducible_of_isSplittingTree_empty`: Lemma 9.2.19 of Shore
  (the Computation Lemma).

## References

* R. A. Shore, *The Turing Degrees: Global and Local Structure*, draft, 2015, §9.2
  (Lemmas 9.2.16 and 9.2.19, pp. 119–121).
-/

public section

open Encodable TauCeti.Oracle.Single

namespace TauCeti.FunctionTree

/-! ### Bounded evaluation against finite join strings -/

/-- A bounded computation against `setAnswers (C.join G)` with fuel at most `ρ.length` already
succeeds against `bitAnswers (oracleJoinBits C ρ)` whenever `G.ExtendsBits ρ`. -/
private theorem evaln_bitAnswers_joinBits_of_le {C G : Set ℕ} {ρ : List Bool} {c : Code}
    {x k : ℕ} {d : Code.Halt} (hG : G.ExtendsBits ρ) (hk : k ≤ ρ.length)
    (hd : Code.evaln (Code.setAnswers (C.join G)) k c x = some d) :
    Code.evaln (Code.bitAnswers (oracleJoinBits C ρ)) k c x = some d := by
  refine Code.evaln_eq_some_of_eqOn hd fun z hz => ?_
  have hlen : z < (oracleJoinBits C ρ).length := by
    have huse := Code.evaln_use_le hd
    rw [length_oracleJoinBits]
    have := Set.mem_Iio.1 hz
    omega
  exact Code.setAnswers_eq_bitAnswers_of_extendsBits (extendsBits_join_oracleJoinBits hG) hlen

/-- If `y ∈ eval (C.join G).oracle c x` and `G` is a path through `T`, some output of `T`
extended by `G` certifies `y` via bounded evaluation against `oracleJoinBits C ρ`. -/
private theorem exists_mem_evaln_joinBits_of_isPath {C G : Set ℕ} {c : Code}
    {T : List Bool →. List Bool} (hG : IsPath T G) {x y : ℕ}
    (hy : y ∈ Code.eval (C.join G).oracle c x) :
    ∃ (σ ρ : List Bool) (k : ℕ) (d : Code.Halt),
      ρ ∈ T σ ∧ G.ExtendsBits ρ ∧
        Code.evaln (Code.bitAnswers (oracleJoinBits C ρ)) k c x = some d ∧ d.output = y := by
  obtain ⟨k, d, hd, rfl⟩ := Code.exists_evaln_eq_some_of_mem_eval
    (σ := Code.setAnswers (C.join G)) (by simp) hy
  obtain ⟨σ, ρ, hρ, he, hlen⟩ := (isPath_def T G).1 hG k
  exact ⟨σ, ρ, k, d, hρ, he, evaln_bitAnswers_joinBits_of_le he hlen hd, rfl⟩

/-! ### Shared relative computability helpers -/

/-- Relative computability of running `evaln (setAnswers C)` on a primitive recursive fuel and
string input. -/
private theorem computableIn_evaln_tree {α : Type*} [Primcodable α] {C : Set ℕ}
    {O : Set (ℕ →. ℕ)} (hC : ComputableIn O (C.indicator 1 : ℕ → ℕ)) (t : Code)
    {fuel : α → ℕ} (hfuel : Primrec fuel) {node : α → List Bool} (hnode : Primrec node) :
    ComputableIn O fun a : α => Code.evaln (Code.setAnswers C) (fuel a) t (encode (node a)) := by
  have hC2 : ComputableIn₂ O (fun (_ : ℕ) z => C.indicator 1 z) :=
    hC.comp ComputableIn.snd
  have hargs : Primrec fun a : α => (0, fuel a, t, encode (node a)) :=
    (Primrec.const 0).pair <| hfuel.pair <| (Primrec.const t).pair (Primrec.encode.comp hnode)
  have hev := (Code.computableIn_evaln hC2).comp hargs.computableIn
  refine hev.of_eq fun a => ?_
  have heq : (fun z => some (C.indicator 1 z)) = Code.setAnswers C :=
    (funext (Code.setAnswers_apply C)).symm
  rw [heq]

/-- Relative computability of running `evaln (bitAnswers (oracleJoinBits C ρ))` on a primitive
recursive fuel and input. -/
private theorem computableIn_evaln_joinBits {α : Type*} [Primcodable α] {C : Set ℕ}
    {O : Set (ℕ →. ℕ)} (hC : ComputableIn O (C.indicator 1 : ℕ → ℕ)) (c : Code)
    {fuel : α → ℕ} (hfuel : Primrec fuel) {inp : α → ℕ} (hinp : Primrec inp) :
    ComputableIn₂ O fun (a : α) (ρ : List Bool) =>
      Code.evaln (Code.bitAnswers (oracleJoinBits C ρ)) (fuel a) c (inp a) := by
  have hjb : ComputableIn O (oracleJoinBits C) :=
    (computableIn_oracleJoinBits C).subst fun g hg => by
      simp only [Set.mem_singleton_iff] at hg
      subst hg
      exact hC.recursiveIn.of_eq fun z => by rw [Set.oracle_apply]
  have hargs : ComputableIn O fun q : α × List Bool =>
      (oracleJoinBits C q.2, fuel q.1, c, inp q.1) :=
    (hjb.comp ComputableIn.snd).pair <|
      ((hfuel.comp Primrec.fst).pair <| (Primrec.const c).pair (hinp.comp Primrec.fst)).computableIn
  exact Code.primrec_evaln_bitAnswers.computableIn.comp hargs

/-- Relative computability of decoding `h.output` as a binary string. -/
private theorem computableIn_decode_output {α : Type*} [Primcodable α] {O : Set (ℕ →. ℕ)} :
    ComputableIn₂ O fun (_ : α) (h : Code.Halt) => decode (α := List Bool) h.output :=
  ((Primrec.decode (α := List Bool)).comp (Code.Halt.primrec_output.comp Primrec.snd)).computableIn

/-- Relative computability of `if a ≠ b then o else none`. -/
private theorem computableIn_ite_ne_none {α β : Type*} [Primcodable α] [Primcodable β]
    {O : Set (ℕ →. ℕ)} {u v : α → ℕ} {o : α → Option β}
    (hu : ComputableIn O u) (hv : ComputableIn O v) (ho : ComputableIn O o) :
    ComputableIn O fun a => if u a ≠ v a then o a else none := by
  have hne : Primrec fun p : ℕ × ℕ => decide (p.1 ≠ p.2) :=
    (Primrec.not.comp (Primrec.beq.comp Primrec.fst Primrec.snd)).of_eq fun p => by
      by_cases h : p.1 = p.2 <;> simp [h]
  have hcond : Primrec fun x : Bool × Option β => cond x.1 x.2 none :=
    Primrec.cond Primrec.fst Primrec.snd (Primrec.const none)
  refine (hcond.computableIn.comp ((hne.computableIn.comp (hu.pair hv)).pair ho)).of_eq fun a => ?_
  by_cases h : u a = v a <;> simp [h]

/-! ### No `c`-splits implies computability in `C` (Shore, Lemma 9.2.16) -/

/-- Check a candidate `(σ, s, k)` for computing `c x` on some output of `evalTree C t`. -/
private noncomputable def noSplitsTest (C : Set ℕ) (t c : Code) (x : ℕ)
    (w : List Bool × ℕ × ℕ) : Option ℕ :=
  (Code.evaln (Code.setAnswers C) w.2.1 t (encode w.1)).bind fun h =>
    (decode (α := List Bool) h.output).bind fun ρ =>
      (Code.evaln (Code.bitAnswers (oracleJoinBits C ρ)) w.2.2 c x).map Code.Halt.output

/-- Argument tuple for `noSplitsTest`. -/
private abbrev NoSplitsArg := ℕ × (List Bool × ℕ × ℕ)

/-- Inner step of `noSplitsTest`: run bounded evaluation of `c x` against `oracleJoinBits C ρ`
and extract the output. -/
private noncomputable def noSplitsInner (C : Set ℕ) (c : Code) (p : NoSplitsArg × List Bool) :
    Option ℕ :=
  (Code.evaln (Code.bitAnswers (oracleJoinBits C p.2)) p.1.2.2.2 c p.1.1).map Code.Halt.output

private theorem computableIn_noSplitsInner {C : Set ℕ} {c : Code} {O : Set (ℕ →. ℕ)}
    (hC : ComputableIn O (C.indicator 1 : ℕ → ℕ)) :
    ComputableIn O (noSplitsInner C c) := by
  have hev : ComputableIn O fun q : NoSplitsArg × List Bool =>
      Code.evaln (Code.bitAnswers (oracleJoinBits C q.2)) q.1.2.2.2 c q.1.1 :=
    computableIn_evaln_joinBits (α := NoSplitsArg) hC c
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst
  have hmap : Primrec fun o : Option Code.Halt => o.map Code.Halt.output :=
    Primrec.option_map Primrec.id (Code.Halt.primrec_output.comp Primrec.snd).to₂
  exact hmap.computableIn.comp hev

/-- Middle step of `noSplitsTest`: decode a binary string from `h.output` and run
`noSplitsInner`. -/
private noncomputable def noSplitsMid (C : Set ℕ) (c : Code) (q : NoSplitsArg × Code.Halt) :
    Option ℕ :=
  (decode (α := List Bool) q.2.output).bind fun ρ => noSplitsInner C c (q.1, ρ)

private theorem computableIn_noSplitsMid {C : Set ℕ} {c : Code} {O : Set (ℕ →. ℕ)}
    (hC : ComputableIn O (C.indicator 1 : ℕ → ℕ)) :
    ComputableIn O (noSplitsMid C c) := by
  have hdec : ComputableIn O fun q : NoSplitsArg × Code.Halt =>
      decode (α := List Bool) q.2.output :=
    computableIn_decode_output (α := NoSplitsArg)
  have hproj : Primrec fun r : (NoSplitsArg × Code.Halt) × List Bool => (r.1.1, r.2) :=
    (Primrec.fst.comp Primrec.fst).pair Primrec.snd
  have hinner2 : ComputableIn₂ O fun (q : NoSplitsArg × Code.Halt) (ρ : List Bool) =>
      noSplitsInner C c (q.1, ρ) :=
    ((computableIn_noSplitsInner (c := c) hC).comp hproj.computableIn).of_eq fun _ => rfl
  exact (hdec.option_bind hinner2).of_eq fun _ => rfl

private theorem computableIn₂_noSplitsTest {C : Set ℕ} {t c : Code} {O : Set (ℕ →. ℕ)}
    (hC : ComputableIn O (C.indicator 1 : ℕ → ℕ)) :
    ComputableIn₂ O (noSplitsTest C t c) := by
  unfold ComputableIn₂
  have h1 : ComputableIn O fun p : NoSplitsArg =>
      Code.evaln (Code.setAnswers C) p.2.2.1 t (encode p.2.1) :=
    computableIn_evaln_tree (α := NoSplitsArg) hC t
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.fst.comp Primrec.snd)
  have hmid : ComputableIn₂ O fun (p : NoSplitsArg) (h : Code.Halt) =>
      noSplitsMid C c (p, h) :=
    (computableIn_noSplitsMid (c := c) hC).of_eq fun _ => rfl
  refine (h1.option_bind hmid).of_eq fun p => ?_
  simp only [noSplitsTest, noSplitsMid, noSplitsInner]

/-- **No-splits lemma** (Shore, Lemma 9.2.16): if no two outputs of a `C`-recursive tree `T`
`c`-split relative to `C`, then every total function computed by `c` from `C ⊕ G` along a path
`G` of `T` is computable in `C`. -/
theorem computableIn_of_noSplits {C G : Set ℕ} {c : Code} {T : List Bool →. List Bool}
    {f : ℕ → ℕ} (hT : RecursiveIn {C.oracle} T) (hno : NoSplits C c T) (hG : IsPath T G)
    (hf : ∀ x, Code.eval (C.join G).oracle c x = Part.some (f x)) :
    ComputableIn {C.oracle} f := by
  obtain ⟨t, rfl⟩ := exists_code_evalTree hT
  let cand (n : ℕ) : List Bool × ℕ × ℕ := (decode n).getD ([], 0, 0)
  have hcand : Primrec cand :=
    Primrec.option_getD.comp (Primrec.decode (α := List Bool × ℕ × ℕ)) (Primrec.const ([], 0, 0))
  have htest : ComputableIn₂ {C.oracle} fun x n => noSplitsTest C t c x (cand n) :=
    (computableIn₂_noSplitsTest (t := t) (c := c) C.computableIn_indicator).comp
      (ComputableIn.fst.pair (hcand.computableIn.comp ComputableIn.snd))
  have hrf : RecursiveIn {C.oracle} fun x => Nat.rfindOpt fun n => noSplitsTest C t c x (cand n) :=
    RecursiveIn.rfindOpt htest
  refine hrf.of_eq_tot fun x => ?_
  have hfx : f x ∈ Code.eval (C.join G).oracle c x := by
    rw [hf x]; exact Part.mem_some (f x)
  obtain ⟨σ₀, ρ₀, k₀, d₀, hρ₀, -, hd₀, hout₀⟩ := exists_mem_evaln_joinBits_of_isPath hG hfx
  obtain ⟨s₀, h₀, hh₀, hdec₀⟩ := exists_evaln_of_mem_evalTree hρ₀
  have hy : noSplitsTest C t c x (cand (encode (σ₀, s₀, k₀))) = some d₀.output := by
    simp only [cand, Encodable.encodek, Option.getD_some, noSplitsTest, hh₀, Option.bind_some,
      hdec₀, hd₀, Option.map_some]
  obtain ⟨v, hv⟩ := Part.dom_iff_mem.1
    ((Nat.rfindOpt_dom (f := fun n => noSplitsTest C t c x (cand n))).2 ⟨_, d₀.output, hy⟩)
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hv
  generalize cand n = w at hn
  simp only [Option.mem_def, noSplitsTest, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hn
  obtain ⟨h, hh, ρ, hdec, d, hd, rfl⟩ := hn
  have hρ : ρ ∈ evalTree C t w.1 := mem_evalTree_of_evaln hh hdec
  have heq : d.output = d₀.output := by
    by_contra hne
    exact (noSplits_def C c (evalTree C t)).1 hno hρ hρ₀
      ((eSplits_def C c ρ ρ₀).2 ⟨x, w.2.2, k₀, d, d₀, hd, hd₀, hne⟩)
  rw [heq, hout₀] at hv
  exact hv

/-- Set version of the no-splits lemma: if `c` computes `X.oracle` from `C ⊕ G` along a path `G`
of a `C`-recursive tree with no `c`-splits, then `X ≤_T C`. -/
theorem turingReducible_of_noSplits {C G X : Set ℕ} {c : Code} {T : List Bool →. List Bool}
    (hT : RecursiveIn {C.oracle} T) (hno : NoSplits C c T) (hG : IsPath T G)
    (hX : Code.eval (C.join G).oracle c = X.oracle) :
    TuringReducible X.oracle C.oracle := by
  have hf : ComputableIn {C.oracle} (X.indicator 1 : ℕ → ℕ) :=
    computableIn_of_noSplits hT hno hG fun x => by
      rw [hX, Set.oracle_apply]
  exact hf.recursiveIn.of_eq fun x => by rw [Set.oracle_apply]

/-! ### The Computation Lemma (Shore, Lemma 9.2.19) -/

/-- Input tuple for a single search step of the Computation Lemma: `(σ, (b', s₀, s₁, x, k))`. -/
private abbrev CompArg := List Bool × (Bool × ℕ × ℕ × ℕ × ℕ)

/-- Evaluate the sibling branch `σ ++ [!b']` at fuel `s₁` and pair it with `σ ++ [!b']`. -/
private noncomputable def compStepBranch (C : Set ℕ) (t : Code) (p : CompArg) :
    Option (List Bool × List Bool) :=
  (Code.evaln (Code.setAnswers C) p.2.2.2.1 t (encode (p.1 ++ [!p.2.1]))).bind fun h₁ =>
    (decode (α := List Bool) h₁.output).map fun ρ₁ => (p.1 ++ [!p.2.1], ρ₁)

private theorem computableIn_compStepBranch {C : Set ℕ} {t : Code} {O : Set (ℕ →. ℕ)}
    (hC : ComputableIn O (C.indicator 1 : ℕ → ℕ)) :
    ComputableIn O (compStepBranch C t) := by
  have hcat₁ : Primrec fun p : CompArg => p.1 ++ [!p.2.1] :=
    Primrec.list_concat.comp Primrec.fst (Primrec.not.comp (Primrec.fst.comp Primrec.snd))
  have hev₁ := computableIn_evaln_tree (α := CompArg) hC t
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) hcat₁
  have hdec₁ : ComputableIn₂ O fun (p : CompArg) (h₁ : Code.Halt) =>
      (decode (α := List Bool) h₁.output).map fun ρ₁ => (p.1 ++ [!p.2.1], ρ₁) :=
    (Primrec.option_map
      ((Primrec.decode (α := List Bool)).comp (Code.Halt.primrec_output.comp Primrec.snd))
      ((hcat₁.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd).to₂).computableIn
  exact ComputableIn.option_bind hev₁ hdec₁

/-- Test a candidate `(b', s₀, s₁, x, k)` for the Computation Lemma: if `evalTree C t (σ ++ [b'])`
yields a string `ρ₀` on which `c x` disagrees with `f x`, return the result of
`compStepBranch`. -/
private noncomputable def compStepTest (C : Set ℕ) (t c : Code) (f : ℕ → ℕ)
    (σ : List Bool) (w : Bool × ℕ × ℕ × ℕ × ℕ) : Option (List Bool × List Bool) :=
  (Code.evaln (Code.setAnswers C) w.2.1 t (encode (σ ++ [w.1]))).bind fun h₀ =>
    (decode (α := List Bool) h₀.output).bind fun ρ₀ =>
      (Code.evaln (Code.bitAnswers (oracleJoinBits C ρ₀)) w.2.2.2.2 c w.2.2.2.1).bind fun d =>
        if d.output ≠ f w.2.2.2.1 then compStepBranch C t (σ, w) else none

private theorem computableIn₂_compStepGuard {C : Set ℕ} {t : Code} {f : ℕ → ℕ}
    {O : Set (ℕ →. ℕ)} (hC : ComputableIn O (C.indicator 1 : ℕ → ℕ)) (hf : ComputableIn O f) :
    ComputableIn O fun r : (CompArg × List Bool) × Code.Halt =>
      if r.2.output ≠ f r.1.1.2.2.2.2.1 then compStepBranch C t r.1.1 else none := by
  let R := (CompArg × List Bool) × Code.Halt
  have hgetx : Primrec fun r : R => r.1.1.2.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))
  exact computableIn_ite_ne_none
    (Code.Halt.primrec_output.comp Primrec.snd).computableIn
    (hf.comp hgetx.computableIn)
    ((computableIn_compStepBranch (t := t) hC).comp (ComputableIn.fst.comp ComputableIn.fst))

private theorem computableIn₂_compStepTest {C : Set ℕ} {t c : Code} {f : ℕ → ℕ}
    {O : Set (ℕ →. ℕ)} (hC : ComputableIn O (C.indicator 1 : ℕ → ℕ)) (hf : ComputableIn O f) :
    ComputableIn₂ O (compStepTest C t c f) := by
  unfold ComputableIn₂ compStepTest
  have hcat₀ : Primrec fun p : CompArg => p.1 ++ [p.2.1] :=
    Primrec.list_concat.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have h0 : ComputableIn O fun p : CompArg =>
      Code.evaln (Code.setAnswers C) p.2.2.1 t (encode (p.1 ++ [p.2.1])) :=
    computableIn_evaln_tree (α := CompArg) hC t
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) hcat₀
  have hgetx : Primrec fun p : CompArg => p.2.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hgetk : Primrec fun p : CompArg => p.2.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hev : ComputableIn O fun q : CompArg × List Bool =>
      Code.evaln (Code.bitAnswers (oracleJoinBits C q.2)) q.1.2.2.2.2.2 c q.1.2.2.2.2.1 :=
    computableIn_evaln_joinBits (α := CompArg) hC c hgetk hgetx
  have hguard : ComputableIn₂ O fun (q : CompArg × List Bool) (d : Code.Halt) =>
      if d.output ≠ f q.1.2.2.2.2.1 then compStepBranch C t q.1 else none :=
    (computableIn₂_compStepGuard (t := t) hC hf).of_eq fun _ => rfl
  have hinner : ComputableIn O fun q : CompArg × List Bool =>
      (Code.evaln (Code.bitAnswers (oracleJoinBits C q.2)) q.1.2.2.2.2.2 c q.1.2.2.2.2.1).bind
        fun d => if d.output ≠ f q.1.2.2.2.2.1 then compStepBranch C t q.1 else none :=
    hev.option_bind hguard
  have hproj : Primrec fun r : (CompArg × Code.Halt) × List Bool => (r.1.1, r.2) :=
    (Primrec.fst.comp Primrec.fst).pair Primrec.snd
  have hinner2 : ComputableIn₂ O fun (q : CompArg × Code.Halt) (ρ₀ : List Bool) =>
      (Code.evaln (Code.bitAnswers (oracleJoinBits C ρ₀)) q.1.2.2.2.2.2 c q.1.2.2.2.2.1).bind
        fun d => if d.output ≠ f q.1.2.2.2.2.1 then compStepBranch C t q.1 else none :=
    (hinner.comp hproj.computableIn).of_eq fun _ => rfl
  have hdec : ComputableIn O fun q : CompArg × Code.Halt => decode (α := List Bool) q.2.output :=
    computableIn_decode_output (α := CompArg)
  have hmid : ComputableIn₂ O fun (p : CompArg) (h₀ : Code.Halt) =>
      (decode (α := List Bool) h₀.output).bind fun ρ₀ =>
        (Code.evaln (Code.bitAnswers (oracleJoinBits C ρ₀)) p.2.2.2.2.2 c p.2.2.2.2.1).bind
          fun d => if d.output ≠ f p.2.2.2.2.1 then compStepBranch C t p else none :=
    (hdec.option_bind hinner2).of_eq fun _ => rfl
  exact (h0.option_bind hmid).of_eq fun _ => rfl

/-- Completeness of one search step in the Computation Lemma: there exists a branch `b` extending
along `G` and a witness proving `rfindOpt` converges. -/
private theorem compStep_dom {C G : Set ℕ} {t c : Code} {f : ℕ → ℕ}
    (hS_tree : IsFunctionTree (evalTree C t)) (hS_split : IsSplittingTree C c (evalTree C t))
    (hG : IsPath (evalTree C t) G)
    (hf_eval : ∀ x, Code.eval (C.join G).oracle c x = Part.some (f x))
    {σ ρ : List Bool} (hρ : ρ ∈ evalTree C t σ) (he : G.ExtendsBits ρ) :
    let cand (n : ℕ) : Bool × ℕ × ℕ × ℕ × ℕ := (decode n).getD (false, 0, 0, 0, 0)
    ∃ (b : Bool) (ρ_good : List Bool),
      ρ_good ∈ evalTree C t (σ ++ [b]) ∧ G.ExtendsBits ρ_good ∧
        (Nat.rfindOpt fun n => compStepTest C t c f σ (cand n)).Dom := by
  intro cand
  obtain ⟨b, ρ_good, hρ_good, he_good⟩ := hS_tree.exists_concat_of_isPath hG hρ he
  have hsp' := (isSplittingTree_def C c (evalTree C t)).1 hS_split σ
  have hdom_bad : (evalTree C t (σ ++ [!b])).Dom := by
    cases b
    · exact hsp'.1.1 (Part.dom_iff_mem.2 ⟨ρ_good, hρ_good⟩)
    · exact hsp'.1.2 (Part.dom_iff_mem.2 ⟨ρ_good, hρ_good⟩)
  obtain ⟨ρ_bad, hρ_bad⟩ := Part.dom_iff_mem.1 hdom_bad
  have hsp : ESplits C c ρ_bad ρ_good := by
    cases b
    · exact (hsp'.2 hρ_good hρ_bad).symm
    · exact hsp'.2 hρ_bad hρ_good
  obtain ⟨x, k_bad, _, d_bad, d_good, hd_bad, hd_good, hne⟩ := (eSplits_def C c _ _).1 hsp
  have hgood_eq : d_good.output = f x := by
    have hm := Code.mem_eval_oracle_of_evaln_bitAnswers
      (extendsBits_join_oracleJoinBits he_good) hd_good
    rw [hf_eval x, Part.mem_some_iff] at hm
    exact hm
  have hbad_ne : d_bad.output ≠ f x := hgood_eq ▸ hne
  obtain ⟨s₀, _, hh₀, hdec₀⟩ := exists_evaln_of_mem_evalTree hρ_bad
  obtain ⟨s₁, _, hh₁, hdec₁⟩ := exists_evaln_of_mem_evalTree hρ_good
  have hhit : compStepTest C t c f σ (cand (encode (!b, s₀, s₁, x, k_bad))) =
      some (σ ++ [b], ρ_good) := by
    simp only [cand, Encodable.encodek, Option.getD_some, compStepTest, compStepBranch, hh₀,
      Option.bind_some, hdec₀, hd_bad, hbad_ne, ne_eq, not_false_eq_true, ↓reduceIte,
      Bool.not_not, hh₁, hdec₁, Option.map_some]
  exact ⟨b, ρ_good, hρ_good, he_good,
    (Nat.rfindOpt_dom (f := fun n => compStepTest C t c f σ (cand n))).2
      ⟨_, (σ ++ [b], ρ_good), hhit⟩⟩

/-- Soundness and completeness of one search step in the Computation Lemma. -/
private theorem compStep_spec {C G : Set ℕ} {t c : Code} {f : ℕ → ℕ}
    (hS_tree : IsFunctionTree (evalTree C t)) (hS_split : IsSplittingTree C c (evalTree C t))
    (hG : IsPath (evalTree C t) G)
    (hf_eval : ∀ x, Code.eval (C.join G).oracle c x = Part.some (f x))
    {σ ρ : List Bool} (hρ : ρ ∈ evalTree C t σ) (he : G.ExtendsBits ρ) :
    let cand (n : ℕ) : Bool × ℕ × ℕ × ℕ × ℕ := (decode n).getD (false, 0, 0, 0, 0)
    ∃ (b : Bool) (ρ' : List Bool),
      ρ' ∈ evalTree C t (σ ++ [b]) ∧ G.ExtendsBits ρ' ∧
        (σ ++ [b], ρ') ∈ Nat.rfindOpt fun n => compStepTest C t c f σ (cand n) := by
  intro cand
  obtain ⟨b, ρ_good, hρ_good, he_good, hdom⟩ := compStep_dom hS_tree hS_split hG hf_eval hρ he
  obtain ⟨⟨σ', ρ'⟩, hv⟩ := Part.dom_iff_mem.1 hdom
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hv
  set w : Bool × ℕ × ℕ × ℕ × ℕ := cand n
  change (σ', ρ') ∈ compStepTest C t c f σ w at hn
  simp only [Option.mem_def, compStepTest, compStepBranch, Option.bind_eq_some_iff] at hn
  obtain ⟨h₀, hh₀, ρ₀, hdec₀, d, hd, hif⟩ := hn
  split_ifs at hif with hne
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hif
  obtain ⟨h₁, hh₁, ρ₁, hdec₁, heq⟩ := hif
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  have hρ₀ : ρ₀ ∈ evalTree C t (σ ++ [w.1]) := mem_evalTree_of_evaln hh₀ hdec₀
  have hρ₁ : ρ₁ ∈ evalTree C t (σ ++ [!w.1]) := mem_evalTree_of_evaln hh₁ hdec₁
  have hbw : (!w.1) = b := by
    have hw_ne : w.1 ≠ b := by
      intro hw1
      rw [hw1] at hρ₀
      obtain rfl : ρ₀ = ρ_good := Part.mem_unique hρ₀ hρ_good
      have hm := Code.mem_eval_oracle_of_evaln_bitAnswers
        (extendsBits_join_oracleJoinBits he_good) hd
      rw [hf_eval w.2.2.2.1, Part.mem_some_iff] at hm
      exact hne hm
    cases hw : w.1 <;> cases hb : b <;> first | rfl | exact absurd (hw.trans hb.symm) hw_ne
  obtain rfl : ρ₁ = ρ_good := Part.mem_unique (by rw [← hbw]; exact hρ₁) hρ_good
  exact ⟨!w.1, ρ₁, hρ₁, he_good, hv⟩

/-- Iterating a partial step function on encoded pairs is `Nat.RecursiveIn` in the same oracle. -/
private theorem recursiveIn_iter_step {O : Set (ℕ →. ℕ)}
    {step : List Bool → Part (List Bool × List Bool)} (hstep : RecursiveIn O step)
    (init : List Bool × List Bool) :
    Nat.RecursiveIn O fun n =>
      Nat.rec (motive := fun _ => Part ℕ) (Part.some (encode init))
        (fun _ ih => ih.bind fun prev =>
          (decode (α := List Bool × List Bool) prev : Part (List Bool × List Bool)).bind
            fun p => (step p.1).map encode) n := by
  have hvalid : Nat.RecursiveIn O fun q : ℕ =>
      ((decode (α := List Bool × List Bool) q.unpair.2.unpair.2).map (fun p => encode p.1) :
        Part ℕ) :=
    (Partrec.nat_iff.1 (Computable.ofOption
      (Primrec.option_map
        ((Primrec.decode (α := List Bool × List Bool)).comp
          (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))
        (Primrec.encode.comp (Primrec.fst.comp Primrec.snd)).to₂).to_comp)).recursiveIn
  have hstep_nat : Nat.RecursiveIn O fun q : ℕ =>
      (decode (α := List Bool × List Bool) q.unpair.2.unpair.2 : Part (List Bool × List Bool)).bind
        fun p => (step p.1).map encode := by
    refine (Nat.RecursiveIn.comp hstep hvalid).of_eq fun q => ?_
    cases decode (α := List Bool × List Bool) q.unpair.2.unpair.2 with
    | none =>
      simp only [Option.map_none, Part.coe_none, Part.bind_eq_bind, Part.bind_none]
    | some p =>
      rw [Option.map_some, Part.coe_some]
      simp only [Part.bind_eq_bind, Part.bind_some, Encodable.encodek, Part.coe_some]
  have hrec := (Nat.RecursiveIn.prec (Nat.Primrec.const (encode init)).recursiveIn
    hstep_nat).comp_primrec (Primrec.nat_iff.1 (Primrec₂.natPair.comp (Primrec.const 0) Primrec.id))
  refine hrec.of_eq fun n => ?_
  simp only [Nat.unpair_pair, id_eq]
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun p : Part ℕ => p.bind fun prev =>
      (decode (α := List Bool × List Bool) prev : Part (List Bool × List Bool)).bind
        fun p => (step p.1).map encode) ih

/-- Iterated step sequence used in the Computation Lemma. -/
private noncomputable def compIter (C : Set ℕ) (t c : Code) (f : ℕ → ℕ) (ρ₀ : List Bool)
    (n : ℕ) : Part ℕ :=
  let cand (k : ℕ) : Bool × ℕ × ℕ × ℕ × ℕ := (decode k).getD (false, 0, 0, 0, 0)
  let step (σ : List Bool) : Part (List Bool × List Bool) :=
    Nat.rfindOpt fun k => compStepTest C t c f σ (cand k)
  Nat.rec (motive := fun _ => Part ℕ) (Part.some (encode (([] : List Bool), ρ₀)))
    (fun _ ih => ih.bind fun prev =>
      (decode (α := List Bool × List Bool) prev : Part (List Bool × List Bool)).bind
        fun p => (step p.1).map encode) n

/-- Specification of `compIter`: step `n` converges to an encoded pair `(σ, ρ)` with
`σ.length = n`, `ρ ∈ evalTree C t σ`, and `G.ExtendsBits ρ`. -/
private theorem compIter_spec {C G : Set ℕ} {t c : Code} {f : ℕ → ℕ} {ρ₀ : List Bool}
    (hS_tree : IsFunctionTree (evalTree C t)) (hS_split : IsSplittingTree C c (evalTree C t))
    (hG : IsPath (evalTree C t) G)
    (hf_eval : ∀ x, Code.eval (C.join G).oracle c x = Part.some (f x))
    (hρ₀ : ρ₀ ∈ evalTree C t []) (he₀ : G.ExtendsBits ρ₀) (n : ℕ) :
    ∃ σ ρ : List Bool,
      compIter C t c f ρ₀ n = Part.some (encode (σ, ρ)) ∧
        σ.length = n ∧ ρ ∈ evalTree C t σ ∧ G.ExtendsBits ρ := by
  induction n with
  | zero => exact ⟨[], ρ₀, rfl, rfl, hρ₀, he₀⟩
  | succ n ih =>
    obtain ⟨σ, ρ, heq, hlen, hρ, he⟩ := ih
    obtain ⟨b, ρ', hρ', he', hst⟩ := compStep_spec hS_tree hS_split hG hf_eval hρ he
    refine ⟨σ ++ [b], ρ', ?_, by simp [hlen], hρ', he'⟩
    have hst' := Part.eq_some_iff.2 hst
    change (compIter C t c f ρ₀ n).bind (fun prev =>
      (decode (α := List Bool × List Bool) prev : Part (List Bool × List Bool)).bind
        fun p => (Nat.rfindOpt fun k =>
          compStepTest C t c f p.1 ((decode k).getD (false, 0, 0, 0, 0))).map encode) =
      Part.some (encode (σ ++ [b], ρ'))
    rw [heq, Part.bind_some, Encodable.encodek, Part.coe_some, Part.bind_some, hst',
      Part.map_some]

/-- **The Computation Lemma** (Shore, Lemma 9.2.19): if `G` is a path through a `C`-recursive
`c`-splitting binary function tree and `c` computes a total function `f` from `C ⊕ G`, then the
characteristic function of `G` is computable in any oracle computing both `C` and `f`. -/
theorem computableIn_indicator_of_isSplittingTree {C G : Set ℕ} {c : Code}
    {S : List Bool →. List Bool} {f : ℕ → ℕ} {O : Set (ℕ →. ℕ)}
    (hS_tree : IsFunctionTree S) (hS_comp : RecursiveIn {C.oracle} S)
    (hS_split : IsSplittingTree C c S) (hG : IsPath S G)
    (hf_eval : ∀ x, Code.eval (C.join G).oracle c x = Part.some (f x))
    (hC : ComputableIn O (C.indicator 1 : ℕ → ℕ)) (hf : ComputableIn O f) :
    ComputableIn O (G.indicator 1 : ℕ → ℕ) := by
  obtain ⟨t, rfl⟩ := exists_code_evalTree hS_comp
  obtain ⟨ρ₀, hρ₀, he₀⟩ := hS_tree.exists_mem_nil_of_isPath hG
  have hcand : Primrec fun k : ℕ =>
      (decode (α := Bool × ℕ × ℕ × ℕ × ℕ) k).getD (false, 0, 0, 0, 0) :=
    Primrec.option_getD.comp (Primrec.decode (α := Bool × ℕ × ℕ × ℕ × ℕ))
      (Primrec.const (false, 0, 0, 0, 0))
  have hstep : RecursiveIn O fun σ : List Bool =>
      Nat.rfindOpt fun k => compStepTest C t c f σ
        ((decode (α := Bool × ℕ × ℕ × ℕ × ℕ) k).getD (false, 0, 0, 0, 0)) :=
    RecursiveIn.rfindOpt ((computableIn₂_compStepTest hC hf).comp
      (ComputableIn.fst.pair (hcand.computableIn.comp ComputableIn.snd)))
  have hiter_rec : Nat.RecursiveIn O (compIter C t c f ρ₀) :=
    recursiveIn_iter_step hstep ([], ρ₀)
  have hread : Primrec fun p : ℕ × ℕ =>
      (((decode (α := List Bool × List Bool) p.2).getD ([], [])).2.getD p.1 false).toNat :=
    Primrec.bool_toNat.comp <| (Primrec.list_getD false).comp
      (Primrec.snd.comp (Primrec.option_getD.comp
        ((Primrec.decode (α := List Bool × List Bool)).comp Primrec.snd)
        (Primrec.const ([], []))))
      Primrec.fst
  have hcomp : Nat.RecursiveIn O fun x => Part.some (G.indicator 1 x) :=
    ((Nat.RecursiveIn.pair (Nat.Primrec.id.recursiveIn (O := O))
      (hiter_rec.comp_primrec Nat.Primrec.succ)).map_primrec (Primrec.nat_iff.1
        (hread.comp Primrec.unpair))).of_eq fun x => by
      obtain ⟨σ, ρ, heq, hlen, hρ, he⟩ :=
        compIter_spec hS_tree hS_split hG hf_eval hρ₀ he₀ (x + 1)
      have hx : x < ρ.length := by
        have := hS_tree.length_le_of_equiconvergent hS_split.equiconvergent hρ
        omega
      have hpair_eq : (Nat.pair <$> Part.some x <*> compIter C t c f ρ₀ (x + 1)) =
          Part.some (Nat.pair x (encode (σ, ρ))) := by
        rw [heq]; ext z; simp [Seq.seq, Part.map_some]
      rw [show (id : ℕ → ℕ) x = x from rfl]
      change Part.map _ (Nat.pair <$> Part.some x <*> compIter C t c f ρ₀ (x + 1)) =
        Part.some (G.indicator 1 x)
      rw [hpair_eq, Part.map_some]
      simp only [Nat.unpair_pair, Encodable.encodek, Option.getD_some, Part.some_inj,
        List.getD, List.getElem?_eq_getElem hx]
      exact (he.indicator_eq_toNat (List.getElem?_eq_getElem hx)).symm
  exact hcomp.of_eq fun _ => by simp

/-- Set-oracle form of the Computation Lemma: if `G` is a path through a `C`-recursive
`c`-splitting binary function tree and `c` computes `X.oracle` from `C ⊕ G`, then `G ≤_T C ⊕ X`. -/
theorem turingReducible_of_isSplittingTree {C G X : Set ℕ} {c : Code}
    {S : List Bool →. List Bool}
    (hS_tree : IsFunctionTree S) (hS_comp : RecursiveIn {C.oracle} S)
    (hS_split : IsSplittingTree C c S) (hG : IsPath S G)
    (hX : Code.eval (C.join G).oracle c = X.oracle) :
    TuringReducible G.oracle (C.join X).oracle := by
  have hC : ComputableIn {(C.join X).oracle} (C.indicator 1 : ℕ → ℕ) :=
    C.computableIn_indicator.subst fun g hg => by
      simp only [Set.mem_singleton_iff] at hg
      subst hg
      exact Set.turingReducible_join_left
  have hf : ComputableIn {(C.join X).oracle} (X.indicator 1 : ℕ → ℕ) :=
    X.computableIn_indicator.subst fun g hg => by
      simp only [Set.mem_singleton_iff] at hg
      subst hg
      exact Set.turingReducible_join_right
  have hGind := computableIn_indicator_of_isSplittingTree hS_tree hS_comp hS_split hG
    (fun x => by rw [hX, Set.oracle_apply]) hC hf
  exact hGind.recursiveIn.of_eq fun x => by rw [Set.oracle_apply]

/-- Join form of the Computation Lemma (Shore, Lemma 9.2.19): under the same hypotheses,
`C ⊕ G ≤_T C ⊕ X`. -/
theorem turingReducible_join_of_isSplittingTree {C G X : Set ℕ} {c : Code}
    {S : List Bool →. List Bool}
    (hS_tree : IsFunctionTree S) (hS_comp : RecursiveIn {C.oracle} S)
    (hS_split : IsSplittingTree C c S) (hG : IsPath S G)
    (hX : Code.eval (C.join G).oracle c = X.oracle) :
    TuringReducible (C.join G).oracle (C.join X).oracle :=
  Set.join_turingReducible
    Set.turingReducible_join_left
    (turingReducible_of_isSplittingTree hS_tree hS_comp hS_split hG hX)

/-- Unrelativized Computation Lemma: when `C = ∅`, `G ≤_T f`. -/
theorem turingReducible_of_isSplittingTree_empty {G : Set ℕ} {c : Code}
    {S : List Bool →. List Bool} {f : ℕ → ℕ}
    (hS_tree : IsFunctionTree S) (hS_comp : RecursiveIn {(∅ : Set ℕ).oracle} S)
    (hS_split : IsSplittingTree ∅ c S) (hG : IsPath S G)
    (hf_eval : ∀ x, Code.eval ((∅ : Set ℕ).join G).oracle c x = Part.some (f x)) :
    TuringReducible G.oracle (fun x => Part.some (f x)) := by
  have hC : ComputableIn {(fun x => Part.some (f x) : ℕ →. ℕ)} ((∅ : Set ℕ).indicator 1 : ℕ → ℕ) :=
    (Computable.const 0).computableIn.of_eq fun _ => by simp
  have hf : ComputableIn {(fun x => Part.some (f x) : ℕ →. ℕ)} f :=
    (Nat.RecursiveIn.oracle (fun x => Part.some (f x)) (Set.mem_singleton _)).of_eq fun _ => by
      simp
  have hGind := computableIn_indicator_of_isSplittingTree hS_tree hS_comp hS_split hG hf_eval hC hf
  exact hGind.recursiveIn.of_eq fun x => by rw [Set.oracle_apply]

end TauCeti.FunctionTree
