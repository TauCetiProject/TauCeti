/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Problem.Cohesive.JockuschStephan
public import TauCeti.Computability.Problem.KonigLemma
public import TauCeti.Computability.Problem.Preservation
import TauCeti.Computability.Jump.Decide
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.SingleOracle.BitString
import TauCeti.SecondOrderArithmetic.OmegaModels.KleeneTree
import TauCeti.SecondOrderArithmetic.OmegaModels.ScottSet

/-!
# Incomparability of weak König's lemma and cohesiveness

This file establishes full `ω`-model and computable incomparability between `Problem.wkl` and
`Problem.coh`:

* `COH ≰_ω WKL` (and hence `COH ≰_c WKL`): by `exists_low_scottSet` there is a Scott set `S`
  consisting entirely of low sets. It models `WKL`, yet cannot model `COH`, because by the
  Jockusch–Stephan characterization any `ω`-model of `COH` contains a set `X` with `X'` of PA
  degree over `∅'`, contradicting `X' ≤ᵀ ∅'`. The same argument shows that `COH` admits neither
  low solutions nor computable solutions.
* `WKL ≰_ω COH` (and hence `WKL ≰_c COH`): starting from any set `A` that is not of PA degree
  over `∅`, an `A''`-computable finite-extension construction — using an `A'`-computable
  avoidance step followed by coding one bit of `A''` at each stage — produces a set `X` such that
  `(X ⊕ A)'` computes `A''` (hence has PA degree over `A'`) while `X ⊕ A` still avoids computing
  any `2`-valued `∅`-DNC function (hence is not of PA degree over `∅`). By the Jockusch–Stephan
  characterization, `COH` therefore preserves `{X | ¬ IsPAOver X ∅}`, whereas `WKL` does not.
  The general `ω`-model separation theorem yields `WKL ≰_ω COH`.

## Main results

* `TauCeti.ReverseMathematics.Problem.coh_not_admitsLowSolutions`,
  `TauCeti.ReverseMathematics.Problem.coh_not_admitsComputableSolutions`: `COH` admits neither low
  nor computable solutions.
* `TauCeti.ReverseMathematics.coh_not_omegaModelReducible_wkl`,
  `TauCeti.ReverseMathematics.coh_not_computableReducible_wkl`: `COH ≰_ω WKL` and `COH ≰_c WKL`.
* `TauCeti.ReverseMathematics.exists_isPAOver_jump_join_not_isPAOver`: jump-PA extension avoiding
  PA degrees over `∅`.
* `TauCeti.ReverseMathematics.Problem.coh_admitsPreservation_not_isPAOver`,
  `TauCeti.ReverseMathematics.Problem.not_wkl_admitsPreservation_not_isPAOver`: `COH` preserves
  avoidance of PA degrees over `∅`, whereas `WKL` does not.
* `TauCeti.ReverseMathematics.wkl_not_omegaModelReducible_coh`,
  `TauCeti.ReverseMathematics.wkl_not_computableReducible_coh`: `WKL ≰_ω COH` and `WKL ≰_c COH`.

## References

* C. G. Jockusch and F. Stephan, *A cohesive set which is not high*, Math. Log. Q. 39 (1993),
  515–530.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, Corollaries 4.2.7, 4.5.6, and 4.6.15,
  Theorem 8.4.13, Corollary 8.4.14, and Proposition 8.6.3.
-/

public section

open TauCeti.Oracle.Single TauCeti.SecondOrderArithmetic
open scoped Computability

namespace TauCeti.ReverseMathematics

/-! ### `COH` admits no low solutions and does not reduce to `WKL` -/

namespace Problem

/-- Cohesiveness does not admit low solutions: any solution to `universalCohInst ∅` satisfies
`IsPAOver (G ⊕ ∅)' ∅'`, so `(G ⊕ ∅)' ≰ᵀ ∅'`. -/
theorem coh_not_admitsLowSolutions : ¬ coh.AdmitsLowSolutions := by
  intro hlow
  obtain ⟨G, hG, hGlow⟩ := admitsLowSolutions_iff.1 hlow ∅ (universalCohInst ∅)
    (by simp [instances_coh]) (turingReducible_universalCohInst ∅)
  exact (isPAOver_jump_join_of_mem_solutions_universalCohInst hG).not_turingReducible hGlow

/-- Cohesiveness does not admit computable solutions. -/
theorem coh_not_admitsComputableSolutions : ¬ coh.AdmitsComputableSolutions :=
  fun h => coh_not_admitsLowSolutions h.admitsLowSolutions

end Problem

/-- Cohesiveness is not `ω`-model reducible to weak König's lemma: a low Scott set models `WKL`
but fails `COH` by the Jockusch–Stephan characterization. -/
theorem coh_not_omegaModelReducible_wkl : ¬ Problem.coh ≤_ω Problem.wkl := by
  intro hred
  obtain ⟨S, hS, hlow⟩ := exists_low_scottSet
  have hwkl : ModelsProblem S Problem.wkl := modelsProblem_iff.2 fun X hX hXS => by
    obtain ⟨T, hT, rfl⟩ := Problem.mem_instances_wkl.1 hX
    obtain ⟨f, hf, hfS⟩ := hS.has_path hT hXS
    exact ⟨pathSet f, Problem.pathSet_mem_solutions_wkl.2 ⟨hT, hf⟩, hfS⟩
  have hcoh := omegaModelReducible_iff.1 hred S hS.toIsTuringIdeal hwkl
  obtain ⟨X, hXS, hPA⟩ := (modelsProblem_coh_iff hS.toIsTuringIdeal).1 hcoh ∅ hS.empty_mem
  exact hPA.not_turingReducible (Set.low_iff_jump_turingReducible.1 (hlow X hXS))

/-- Cohesiveness is not computably reducible to weak König's lemma. -/
theorem coh_not_computableReducible_wkl : ¬ Problem.coh ≤_c Problem.wkl :=
  fun h => coh_not_omegaModelReducible_wkl h.omegaModelReducible

/-! ### Finite-extension PA avoidance and `WKL ≰_ω COH` -/

private def dncAvoidTest (r : (Code × List Bool) × (List Bool × Code × ℕ)) (d : Code.Halt) : Bool :=
  decide (2 ≤ d.output) ||
    decide (Code.AgreesAt (fun _ => some 0) r.2.2.2 r.2.2.1 (fun _ => d.output) r.2.2.1.encodeCode)

private theorem primrec₂_dncAvoidTest : Primrec₂ dncAvoidTest := by
  have henc : Primrec Code.encodeCode := by
    simpa [Code.encodeCode_eq] using (Primrec.encode : Primrec (Encodable.encode : Code → ℕ))
  have h1 : Primrec fun s :
      ((Code × List Bool) × (List Bool × Code × ℕ)) × Code.Halt => decide (2 ≤ s.2.output) :=
    Primrec.nat_le.decide.comp (Primrec.const 2) (Code.Halt.primrec_output.comp Primrec.snd)
  have h2 : Primrec fun s :
      ((Code × List Bool) × (List Bool × Code × ℕ)) × Code.Halt =>
      decide (Code.AgreesAt (fun _ => some 0) s.1.2.2.2 s.1.2.2.1
        (fun _ => s.2.output) s.1.2.2.1.encodeCode) :=
    (Code.primrecPred_agreesAt (α := ℕ) (σ := fun _ _ => some 0) (g := fun y _ => y)
      (Primrec₂.const (some 0)) Primrec.fst).decide.comp <|
      ((Code.Halt.primrec_output.comp Primrec.snd).pair
        ((Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))).pair
      (henc.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  exact (Primrec.or.comp h1 h2).of_eq fun _ => rfl

private theorem dncAvoidTest_eq_true_iff (r : (Code × List Bool) × (List Bool × Code × ℕ))
    (d : Code.Halt) :
    dncAvoidTest r d = true ↔
      2 ≤ d.output ∨
        Code.AgreesAt (fun _ => some 0) r.2.2.2 r.2.2.1 (fun _ => d.output) r.2.2.1.encodeCode := by
  simp [dncAvoidTest, Bool.or_eq_true, decide_eq_true_eq]

private noncomputable def dncAvoidBody (A : Set ℕ)
    (r : (Code × List Bool) × (List Bool × Code × ℕ)) : Option (List Bool) :=
  (Code.evaln (Code.bitAnswers (A.joinBits r.2.1)) r.2.2.2 r.1.1 r.2.2.1.encodeCode).bind fun d =>
    cond (dncAvoidTest r d) (some r.2.1) none

private noncomputable def dncAvoidMid (A : Set ℕ)
    (p : Code × List Bool) (q : List Bool × Code × ℕ) : Option (List Bool) :=
  cond (decide (p.2 <+: q.1)) (dncAvoidBody A (p, q)) none

/-- Search probe for breaking a candidate `DNC₂(∅)` program `e` on a finite extension `τ` of `σ`:
succeeds when `e` outputs either a non-Boolean value `≥ 2` or agrees with `Code.eval ∅.oracle c` on
`c.encodeCode` within fuel `t`. -/
private noncomputable def dncAvoidProbe (A : Set ℕ) (p : Code × List Bool) (u : ℕ) :
    Option (List Bool) :=
  (Encodable.decode (α := List Bool × Code × ℕ) u).bind (dncAvoidMid A p)

private theorem dncAvoidProbe_eq_some_iff (A : Set ℕ) (e : Code) (σ τ : List Bool) (u : ℕ) :
    dncAvoidProbe A (e, σ) u = some τ ↔
      ∃ (c : Code) (t : ℕ) (d : Code.Halt),
        Encodable.decode (α := List Bool × Code × ℕ) u = some (τ, c, t) ∧
        σ <+: τ ∧
        Code.evaln (Code.bitAnswers (A.joinBits τ)) t e c.encodeCode = some d ∧
        (2 ≤ d.output ∨
          Code.AgreesAt (fun _ => some 0) t c (fun _ => d.output) c.encodeCode) := by
  simp only [dncAvoidProbe, dncAvoidMid, dncAvoidBody, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨τ', c, t⟩, hdec, hmid⟩
    by_cases hp : σ <+: τ'
    · simp only [hp, decide_true, Bool.cond_true] at hmid
      obtain ⟨d, hrun, hd⟩ := Option.bind_eq_some_iff.1 hmid
      by_cases ht : dncAvoidTest ((e, σ), (τ', c, t)) d = true
      · rw [ht, Bool.cond_true] at hd
        obtain rfl : τ' = τ := Option.some.inj hd
        exact ⟨c, t, d, hdec, hp, hrun, (dncAvoidTest_eq_true_iff _ _).1 ht⟩
      · simp [Bool.eq_false_iff.2 ht] at hd
    · simp [hp] at hmid
  · rintro ⟨c, t, d, hdec, hp, hrun, hor⟩
    refine ⟨(τ, c, t), hdec, ?_⟩
    simp only [hp, decide_true, Bool.cond_true, hrun, Option.bind_some,
      (dncAvoidTest_eq_true_iff ((e, σ), (τ, c, t)) d).2 hor]

private theorem computableIn_dncAvoidBody (A : Set ℕ) :
    ComputableIn {A.oracle} (dncAvoidBody A) := by
  have henc : Primrec Code.encodeCode := by
    simpa [Code.encodeCode_eq] using (Primrec.encode : Primrec (Encodable.encode : Code → ℕ))
  have hargs : ComputableIn {A.oracle} fun r : (Code × List Bool) × (List Bool × Code × ℕ) =>
      (A.joinBits r.2.1, r.2.2.2, r.1.1, r.2.2.1.encodeCode) :=
    (A.computableIn_joinBits.comp (ComputableIn.fst.comp ComputableIn.snd)).pair <|
      ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).pair <|
        (Primrec.fst.comp Primrec.fst).pair <|
        henc.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).computableIn
  have hrunApp : ComputableIn {A.oracle} fun r : (Code × List Bool) × (List Bool × Code × ℕ) =>
      Code.evaln (Code.bitAnswers (A.joinBits r.2.1)) r.2.2.2 r.1.1 r.2.2.1.encodeCode :=
    Code.primrec_evaln_bitAnswers.computableIn.comp hargs
  have hinner : Primrec₂ fun (r : (Code × List Bool) × (List Bool × Code × ℕ)) (d : Code.Halt) =>
      cond (dncAvoidTest r d) (some r.2.1) none :=
    Primrec.cond primrec₂_dncAvoidTest
      (Primrec.option_some.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.const none)
  exact hrunApp.option_bind hinner.computableIn

private theorem computableIn₂_dncAvoidMid (A : Set ℕ) :
    ComputableIn₂ {A.oracle} (dncAvoidMid A) := by
  have hpref : Primrec fun r : (Code × List Bool) × (List Bool × Code × ℕ) =>
      decide (r.1.2 <+: r.2.1) :=
    (List.primrecRel_isPrefix.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd)).decide
  have hcond : Primrec fun p : Bool × Option (List Bool) => cond p.1 p.2 none :=
    Primrec.cond Primrec.fst Primrec.snd (Primrec.const none)
  exact ComputableIn.comp
    (f := fun x : Bool × Option (List Bool) => cond x.1 x.2 none)
    (g := fun r : (Code × List Bool) × (List Bool × Code × ℕ) =>
      (decide (r.1.2 <+: r.2.1), dncAvoidBody A r))
    hcond.computableIn (hpref.computableIn.pair (computableIn_dncAvoidBody A))

private theorem computableIn₂_dncAvoidProbe (A : Set ℕ) :
    ComputableIn₂ {A.oracle} (dncAvoidProbe A) := by
  have hdec : ComputableIn {A.oracle} fun r : (Code × List Bool) × ℕ =>
      Encodable.decode (α := List Bool × Code × ℕ) r.2 :=
    ComputableIn.comp
      (f := fun u : ℕ => Encodable.decode (α := List Bool × Code × ℕ) u)
      (g := Prod.snd) Primrec.decode.computableIn ComputableIn.snd
  have hmid : ComputableIn₂ {A.oracle}
      fun (r : (Code × List Bool) × ℕ) (q : List Bool × Code × ℕ) => dncAvoidMid A r.1 q :=
    ComputableIn.comp
      (f := fun p : (Code × List Bool) × (List Bool × Code × ℕ) => dncAvoidMid A p.1 p.2)
      (g := fun r : ((Code × List Bool) × ℕ) × (List Bool × Code × ℕ) => (r.1.1, r.2))
      (computableIn₂_dncAvoidMid A)
      ((Primrec.fst.comp Primrec.fst).pair Primrec.snd).computableIn
  exact hdec.option_bind hmid

private noncomputable def dncAvoidSearch (A : Set ℕ) (p : Code × List Bool) : Part (List Bool) :=
  Nat.rfindOpt (dncAvoidProbe A p)

private theorem recursiveIn_dncAvoidSearch (A : Set ℕ) :
    RecursiveIn {A.oracle} (dncAvoidSearch A) :=
  RecursiveIn.rfindOpt (computableIn₂_dncAvoidProbe A)

private noncomputable def dncAvoidStep (A : Set ℕ) (s : ℕ) (σ : List Bool) : List Bool :=
  open Classical in (dncAvoidSearch A (Code.ofNatCode s, σ)).toOption.getD σ

private theorem prefix_dncAvoidStep (A : Set ℕ) (s : ℕ) (σ : List Bool) :
    σ <+: dncAvoidStep A s σ := by
  classical
  unfold dncAvoidStep
  by_cases hdom : (dncAvoidSearch A (Code.ofNatCode s, σ)).Dom
  · obtain ⟨τ, hτ⟩ := Part.dom_iff_mem.1 hdom
    rw [Part.toOption_eq_some_iff.2 hτ, Option.getD_some]
    obtain ⟨u, hu⟩ := Nat.rfindOpt_spec hτ
    obtain ⟨_, _, _, -, hp, -, -⟩ := (dncAvoidProbe_eq_some_iff _ _ _ _ _).1 hu
    exact hp
  · simp [Part.toOption_eq_none_iff.2 hdom]

private theorem computableIn₂_dncAvoidStep (A : Set ℕ) :
    ComputableIn₂ {A.jump.oracle} (dncAvoidStep A) := by
  classical
  have hofNat : Primrec Code.ofNatCode := Code.ofNatCode_eq ▸ Primrec.ofNat Code
  exact Primrec.option_getD.computableIn.comp <|
    (((recursiveIn_dncAvoidSearch A).computableIn_jump_toOption).comp
      ((hofNat.comp Primrec.fst).pair Primrec.snd).computableIn).pair ComputableIn.snd

private theorem isPAOver_jump_join_bitLimit_dncAvoidStage (A : Set ℕ) :
    IsPAOver ((TauCeti.bitLimit (TauCeti.bitCodingStage (dncAvoidStep A) A.jump.jump)).join A).jump
      A.jump := by
  set X := TauCeti.bitLimit (TauCeti.bitCodingStage (dncAvoidStep A) A.jump.jump)
  set O := (X.join A).jump.oracle
  have hAj : A.jump.oracle ≤ᵀ O :=
    Set.turingReducible_jump_jump Set.turingReducible_join_right
  have hXO : X.oracle ≤ᵀ O :=
    Set.turingReducible_join_left.trans (Set.turingReducible_jump (X.join A))
  have hstepO : ComputableIn₂ {O} (dncAvoidStep A) :=
    RecursiveIn.subst (computableIn₂_dncAvoidStep A) fun _ h =>
      (Set.mem_singleton_iff.1 h) ▸ hAj
  exact (isPAOver_jump A.jump).mono
    (TauCeti.turingReducible_of_bitCodingStage (prefix_dncAvoidStep A) hstepO hXO)
    (TuringReducible.refl _)

private noncomputable def dncEvalProbe (A : Set ℕ) (e : Code) (σ : List Bool)
    (n u : ℕ) : Option Bool :=
  (Encodable.decode (α := List Bool × ℕ) u).bind fun q =>
    cond (decide (σ <+: q.1))
      ((Code.evaln (Code.bitAnswers (A.joinBits q.1)) q.2 e n).map fun d => decide (d.output = 1))
      none

private theorem computableIn₂_dncEvalProbe (A : Set ℕ) (e : Code) (σ : List Bool) :
    ComputableIn₂ {A.oracle} (dncEvalProbe A e σ) := by
  have hpref : Primrec fun q : List Bool × ℕ => decide (σ <+: q.1) :=
    (List.primrecRel_isPrefix.comp (Primrec.const σ) Primrec.fst).decide
  have hargs : ComputableIn {A.oracle} fun r : (ℕ × ℕ) × (List Bool × ℕ) =>
      (A.joinBits r.2.1, r.2.2, e, r.1.1) :=
    (A.computableIn_joinBits.comp (ComputableIn.fst.comp ComputableIn.snd)).pair <|
      (ComputableIn.snd.comp ComputableIn.snd).pair <|
        (ComputableIn.const e).pair (ComputableIn.fst.comp ComputableIn.fst)
  have hmap : Primrec fun o : Option Code.Halt => o.map fun d => decide (d.output = 1) :=
    Primrec.option_map Primrec.id
      ((Primrec.eq.decide.comp (Code.Halt.primrec_output.comp Primrec.snd)
        (Primrec.const 1)).to₂)
  have hcond : Primrec fun r : Bool × Option Bool => cond r.1 r.2 none :=
    Primrec.cond Primrec.fst Primrec.snd (Primrec.const none)
  exact (Primrec.decode.computableIn.comp ComputableIn.snd).option_bind <|
    hcond.computableIn.comp <|
      (hpref.computableIn.comp ComputableIn.snd).pair
        (hmap.computableIn.comp (Code.primrec_evaln_bitAnswers.computableIn.comp hargs))

private theorem exists_isDNC2_of_not_dom_dncAvoidSearch {A X : Set ℕ} {e : Code} {σ : List Bool}
    {g : ℕ → Bool} (hge : ∀ n, (g n).toNat ∈ Code.eval (X.join A).oracle e n)
    (hX : X.ExtendsBits σ) (hnotdom : ¬ (dncAvoidSearch A (e, σ)).Dom) :
    ∃ h : ℕ → Bool, ComputableIn {A.oracle} h ∧ IsDNC2 ∅ h := by
  classical
  have hdom : ∀ n, (Nat.rfindOpt (dncEvalProbe A e σ n)).Dom := fun n => by
    obtain ⟨δ, t, d, hδ, hd, -⟩ :=
      Code.exists_append_evaln_bitAnswers_of_mem_eval_oracle hX.join_joinBits (hge n)
    let m := max σ.length (A.joinBits σ ++ δ).length
    let τ := (List.range m).map fun z => decide (z ∈ X)
    have hστ : σ <+: τ := hX.prefix_map_range (le_max_left _ _)
    have hpre : A.joinBits σ ++ δ <+: A.joinBits τ :=
      hδ.prefix_of_length_le (Set.extendsBits_map_range X m).join_joinBits (by simp [τ, m]; omega)
    have hrun := Code.evaln_bitAnswers_of_prefix hpre hd
    exact Nat.rfindOpt_dom.2 ⟨Encodable.encode (τ, t), decide (d.output = 1), by
      simp [dncEvalProbe, Encodable.encodek, hστ, hrun]⟩
  let h : ℕ → Bool := fun n => (Nat.rfindOpt (dncEvalProbe A e σ n)).get (hdom n)
  have hhC : ComputableIn {A.oracle} h :=
    (RecursiveIn.rfindOpt (computableIn₂_dncEvalProbe A e σ)).of_eq_tot fun n =>
      Part.get_mem (hdom n)
  refine ⟨h, hhC, isDNC2_iff.2 fun c hc => ?_⟩
  obtain ⟨u, hu⟩ := Nat.rfindOpt_spec (Part.get_mem (hdom c.encodeCode))
  obtain ⟨q, -, hq⟩ := Option.bind_eq_some_iff.1 hu
  by_cases hσq : σ <+: q.1
  · simp only [hσq, decide_true, Bool.cond_true] at hq
    obtain ⟨d, hrun, hhb⟩ := Option.map_eq_some_iff.1 hq
    have hno_probe (t : ℕ) (ht : q.2 ≤ t) :
        ¬ (2 ≤ d.output ∨
          Code.AgreesAt (fun _ => some 0) t c (fun _ => d.output) c.encodeCode) := fun hor =>
      hnotdom (Nat.rfindOpt_dom.2 ⟨Encodable.encode (q.1, c, t), q.1,
        (dncAvoidProbe_eq_some_iff _ _ _ _ _).2
          ⟨c, t, d, Encodable.encodek _, hσq, Code.evaln_mono ht hrun, hor⟩⟩)
    have hdlt : d.output < 2 := Nat.lt_of_not_ge fun hge2 => hno_probe q.2 le_rfl (Or.inl hge2)
    have hbeq : (decide (d.output = 1)).toNat = d.output := by
      match _ : d.output, hdlt with | 0, _ => simp | 1, _ => simp
    dsimp only [h] at hc
    rw [← hhb, hbeq] at hc
    obtain ⟨t₁, d₁, hd₁, hd₁out⟩ := Code.exists_evaln_eq_some_of_mem_eval (σ := fun _ => some 0)
      (by simp) (hc ▸ Part.mem_some d.output)
    exact hno_probe (max q.2 t₁) (le_max_left _ _) (Or.inr <|
      Code.agreesAt_iff.2 ⟨d₁, Code.evaln_mono (le_max_right q.2 t₁) hd₁, hd₁out⟩)
  · simp [hσq] at hq

private theorem not_isPAOver_join_bitLimit_dncAvoidStage {A : Set ℕ} (hA : ¬ IsPAOver A ∅) :
    ¬ IsPAOver
      ((TauCeti.bitLimit (TauCeti.bitCodingStage (dncAvoidStep A) A.jump.jump)).join A) ∅ := by
  classical
  intro hPA
  set stage := TauCeti.bitCodingStage (dncAvoidStep A) A.jump.jump
  set X := TauCeti.bitLimit stage
  have hpref : ∀ s, stage s <+: stage (s + 1) :=
    TauCeti.bitCodingStage_prefix_succ (prefix_dncAvoidStep A) A.jump.jump
  obtain ⟨g, hgC, hgDNC⟩ := (isPAOver_iff_exists_computableIn_DNC2 _ _).1 hPA
  obtain ⟨e, he⟩ := Code.turingReducible_iff_exists_code.1
    ((turingReducible_pathSet_iff_computableIn g (X.join A)).2 hgC)
  have hge : ∀ n, (g n).toNat ∈ Code.eval (X.join A).oracle e n := fun n => by
    have hval := congrFun he n
    rw [Set.oracle_apply] at hval
    have hind : (pathSet g).indicator 1 n = (g n).toNat := by cases hgn : g n <;> simp [hgn]
    exact (hind ▸ hval) ▸ Part.mem_some _
  let s := e.encodeCode
  let σ := stage s
  have hXσ : X.ExtendsBits σ := TauCeti.extendsBits_bitLimit hpref s
  by_cases hdom : (dncAvoidSearch A (e, σ)).Dom
  · obtain ⟨τ, hτ⟩ := Part.dom_iff_mem.1 hdom
    have hstep_eq : dncAvoidStep A s σ = τ := by
      simp [dncAvoidStep, s, Code.ofNatCode_encodeCode, Part.toOption_eq_some_iff.2 hτ]
    have hXτ : X.ExtendsBits τ :=
      (TauCeti.extendsBits_bitLimit hpref (s + 1)).of_prefix
        (hstep_eq ▸ TauCeti.prefix_bitCodingStage_succ (dncAvoidStep A) A.jump.jump s)
    obtain ⟨u, hu⟩ := Nat.rfindOpt_spec hτ
    obtain ⟨c, t, d, -, -, hrun, hor⟩ := (dncAvoidProbe_eq_some_iff _ _ _ _ _).1 hu
    have hdeq : d.output = (g c.encodeCode).toNat :=
      Part.mem_unique (Code.mem_eval_oracle_of_evaln_bitAnswers hXτ.join_joinBits hrun)
        (hge c.encodeCode)
    have hlt2 : d.output < 2 := by rw [hdeq]; cases g c.encodeCode <;> decide
    obtain ⟨d₁, hd₁, hd₁out⟩ := Code.agreesAt_iff.1 (hor.resolve_left (not_le_of_gt hlt2))
    have hsound : d₁.output ∈ Code.eval (∅ : Set ℕ).oracle c c.encodeCode :=
      Code.evaln_sound hd₁ fun z _ y hy => by simp [Set.oracle_apply, Option.some.inj hy]
    exact isDNC2_iff.1 hgDNC c (Part.eq_some_iff.2 (by rwa [hd₁out, hdeq] at hsound))
  · obtain ⟨h, hhC, hhDNC⟩ := exists_isDNC2_of_not_dom_dncAvoidSearch hge hXσ hdom
    exact hA ((isPAOver_iff_exists_computableIn_DNC2 A ∅).2 ⟨h, hhC, hhDNC⟩)

/-- **Jump-PA extension avoiding PA degrees over `∅`**: every set `A` not of PA degree over `∅`
admits a set `X` such that `(X ⊕ A)'` has PA degree over `A'` while `X ⊕ A` is still not of PA
degree over `∅`. -/
theorem exists_isPAOver_jump_join_not_isPAOver {A : Set ℕ} (hA : ¬ IsPAOver A ∅) :
    ∃ X : Set ℕ, IsPAOver (X.join A).jump A.jump ∧ ¬ IsPAOver (X.join A) ∅ :=
  ⟨TauCeti.bitLimit (TauCeti.bitCodingStage (dncAvoidStep A) A.jump.jump),
    isPAOver_jump_join_bitLimit_dncAvoidStage A,
    not_isPAOver_join_bitLimit_dncAvoidStage hA⟩

namespace Problem

/-- **PA avoidance of `COH`** (Dzhafarov–Mummert, Proposition 8.6.3): `COH` preserves the class of
sets that are not of PA degree over `∅`. -/
theorem coh_admitsPreservation_not_isPAOver :
    coh.AdmitsPreservation {X : Set ℕ | ¬ IsPAOver X ∅} := by
  refine admitsPreservation_iff.2 fun A hA R _ hRA => ?_
  obtain ⟨X, hPA, hnot⟩ := exists_isPAOver_jump_join_not_isPAOver hA
  obtain ⟨G, hG, hGred⟩ := exists_mem_solutions_coh_of_isPAOver_jump hPA hRA
    (hRA.trans Set.turingReducible_join_right)
  exact ⟨G, hG, fun hGPA =>
    hnot (hGPA.mono (Set.join_turingReducible hGred Set.turingReducible_join_right)
      (TuringReducible.refl _))⟩

/-- Weak König's lemma does not preserve avoidance of PA degrees over `∅`. -/
theorem not_wkl_admitsPreservation_not_isPAOver :
    ¬ wkl.AdmitsPreservation {X : Set ℕ | ¬ IsPAOver X ∅} := by
  intro hpres
  obtain ⟨T, hinf, hred, hbr⟩ :=
    exists_turingReducible_infinite_tree_bool_isBranch_iff_eval_ne ∅
  have hT : IsInfiniteBinaryTree (T : Set (List Bool)) :=
    isInfiniteTree_iff.2 ⟨isTree_def.2 T.prop, hinf⟩
  have h0 : ¬ IsPAOver (∅ : Set ℕ) ∅ := fun h => h.not_turingReducible (TuringReducible.refl _)
  obtain ⟨Y, hY, hnot⟩ := admitsPreservation_iff.1 hpres ∅ h0 (encodeTree (T : Set (List Bool)))
    (encodeTree_mem_instances_wkl.2 hT) (by rwa [encodeTree_def])
  obtain ⟨T', -, hT'eq, f, hf, rfl⟩ := mem_solutions_wkl.1 hY
  obtain rfl := encodeTree_injective hT'eq
  have hdnc : IsDNC2 ∅ f :=
    isDNC2_iff.2 ((hbr f).1 ((isPath_iff_isBranch (isTree_def.2 T.prop)).1 hf))
  have hfC : ComputableIn {((pathSet f).join ∅).oracle} f :=
    (turingReducible_pathSet_iff_computableIn f _).1 Set.turingReducible_join_left
  exact hnot ((isPAOver_iff_exists_computableIn_DNC2 _ _).2 ⟨f, hfC, hdnc⟩)

end Problem

/-- Weak König's lemma is not `ω`-model reducible to cohesiveness (Dzhafarov–Mummert,
Corollary 4.6.15 and Proposition 8.6.3). -/
theorem wkl_not_omegaModelReducible_coh : ¬ Problem.wkl ≤_ω Problem.coh :=
  not_omegaModelReducible_of_admitsPreservation (C := {X : Set ℕ | ¬ IsPAOver X ∅})
    (fun _ _ hY hle hX => hY (IsPAOver.mono hX hle (TuringReducible.refl _)))
    Problem.coh_admitsPreservation_not_isPAOver
    Problem.not_wkl_admitsPreservation_not_isPAOver

/-- Weak König's lemma is not computably reducible to cohesiveness (Dzhafarov–Mummert,
Corollary 4.2.7). -/
theorem wkl_not_computableReducible_coh : ¬ Problem.wkl ≤_c Problem.coh :=
  fun h => wkl_not_omegaModelReducible_coh h.omegaModelReducible

end TauCeti.ReverseMathematics
