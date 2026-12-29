/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Problem.KonigLemma
public import TauCeti.Computability.Problem.Preservation
public import TauCeti.Computability.SingleOracle.Code
public import TauCeti.SecondOrderArithmetic.OmegaModels.Tree
import Mathlib.Computability.Primrec.List
import TauCeti.Computability.Approximation.Jump
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.Hierarchy.Post
import TauCeti.Computability.SingleOracle.BitString
import TauCeti.Computability.SingleOracle.Limit
import TauCeti.Computability.SingleOracle.Relative
import TauCeti.SecondOrderArithmetic.OmegaModels.KleeneTree
import TauCeti.SecondOrderArithmetic.OmegaModels.ScottSet

/-!
# Cohesiveness, weak König's lemma, and incomparability

This file establishes the `ω`-model and computable incomparability of weak König's lemma (`WKL`)
and cohesiveness (`COH`):

* **`WKL ≰_ω COH` and `WKL ≰_c COH`.** Using Mathias-style forcing with finite binary prefixes
  and infinite `A`-computable reservoirs, every sequence of `A`-computable sets has a cohesive set
  `G` such that `G ⊕ A` computes no infinite path through a binary tree `T` that already has no
  `A`-computable infinite path (`exists_isCohesive_forall_isPath_not_turingReducible_join`). Thus
  `COH` preserves the class of oracles computing no path through `T`, and applying the general
  `ω`-model separation theorem to a computable Kleene tree yields `¬ Problem.wkl ≤_ω Problem.coh`
  and `¬ Problem.wkl ≤_c Problem.coh`.
* **`COH ≰_ω WKL` and `COH ≰_c WKL`.** For any set `G` cohesive for the columns `R_i` of `R`, the
  set `{i | (G \ R_i).Finite}` is `Δ⁰₂(G ⊕ R)` and hence computable in `(G ⊕ R)'`. Given any base
  oracle `A`, running bounded diagonal computations against `A.jumpApproximation` produces an
  `A`-computable `COH` instance `R` such that for every solution `G`, `(G ⊕ A)'` computes a
  2-valued diagonally non-computable function over `A'`
  (`exists_turingReducible_coh_forall_isCohesive_eval_ne`). Consequently
  `¬ (G ⊕ A)' ≤_T A'`, so `COH` does not admit low solutions, and a low Scott set yields
  `¬ Problem.coh ≤_ω Problem.wkl` and `¬ Problem.coh ≤_c Problem.wkl`.

## Main results

* `TauCeti.ReverseMathematics.exists_isCohesive_forall_isPath_not_turingReducible_join`:
  cohesive avoidance of infinite paths through a binary tree relative to a base oracle.
* `TauCeti.ReverseMathematics.Problem.coh_admitsPreservation_forall_isPath_not_turingReducible`:
  `COH` preserves the class of oracles computing no path through a given binary tree.
* `TauCeti.ReverseMathematics.wkl_not_omegaModelReducible_coh`,
  `TauCeti.ReverseMathematics.wkl_not_computableReducible_coh`: `WKL ≰_ω COH` and `WKL ≰_c COH`.
* `TauCeti.ReverseMathematics.turingReducible_setOf_finite_sdiff_jump_join`: the index set of
  columns almost containing a cohesive set `G` is computable in `(G ⊕ R)'`.
* `TauCeti.ReverseMathematics.exists_turingReducible_coh_forall_isCohesive_eval_ne`: Jockusch–
  Stephan diagonalizing `COH` instance over any oracle `A`.
* `TauCeti.ReverseMathematics.exists_turingReducible_coh_not_jump_turingReducible`: every
  solution to the diagonalizing `COH` instance is non-low over `A`.
* `TauCeti.ReverseMathematics.Problem.coh_not_admitsLowSolutions`,
  `TauCeti.ReverseMathematics.Problem.coh_not_admitsComputableSolutions`: `COH` admits neither
  low nor computable solutions.
* `TauCeti.ReverseMathematics.coh_not_omegaModelReducible_wkl`,
  `TauCeti.ReverseMathematics.coh_not_computableReducible_wkl`: `COH ≰_ω WKL` and `COH ≰_c WKL`.

## References

* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, Corollaries 4.2.7, 4.5.6, and 4.6.15,
  Theorem 8.4.13, Corollary 8.4.14, and Proposition 8.6.3.
* C. G. Jockusch and F. Stephan, *A cohesive set which is not high*, Math. Logic Quart. 39
  (1993), 515–530.
-/

public section

open TauCeti.SecondOrderArithmetic TauCeti.Oracle.Single TauCeti.ArithmeticalHierarchy

namespace TauCeti.ReverseMathematics

/-! ### Part A: Binary-tree path avoidance for cohesiveness -/

section PathAvoidance

/-- A Mathias-style forcing condition relative to `A`: a committed binary prefix `bits` and an
infinite `A`-computable reservoir of candidates above `bits.length`. -/
private structure CohesiveCond (A : Set ℕ) where
  bits : List Bool
  reservoir : Set ℕ
  infinite : reservoir.Infinite
  turingReducible : TuringReducible reservoir.oracle A.oracle
  ge_length : ∀ x ∈ reservoir, bits.length ≤ x

/-- `G` is compatible with a condition when it extends `bits` and only takes new elements from
`reservoir`. -/
private def CohesiveCond.Compat {A : Set ℕ} (c : CohesiveCond A) (G : Set ℕ) : Prop :=
  G.ExtendsBits c.bits ∧ ∀ x, c.bits.length ≤ x → x ∈ G → x ∈ c.reservoir

/-- A finite binary suffix `δ` appended to `w` is valid for reservoir `E` when every `true` bit
in `δ` lands at an index belonging to `E`. -/
private def ValidSuffix (w : List Bool) (E : Set ℕ) (δ : List Bool) : Prop :=
  ∀ i < δ.length, δ.getD i false = true → w.length + i ∈ E

private theorem validSuffix_nil (w : List Bool) (E : Set ℕ) : ValidSuffix w E [] :=
  fun _ hi => by simp at hi

private theorem validSuffix_append {w : List Bool} {E : Set ℕ} {δ₁ δ₂ : List Bool}
    (h₁ : ValidSuffix w E δ₁) (h₂ : ValidSuffix (w ++ δ₁) E δ₂) :
    ValidSuffix w E (δ₁ ++ δ₂) := by
  intro i hi htrue
  rw [List.getD_eq_getElem?_getD] at htrue
  by_cases hlt : i < δ₁.length
  · rw [List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD] at htrue
    exact h₁ i hlt htrue
  · have hle : δ₁.length ≤ i := Nat.le_of_not_lt hlt
    rw [List.getElem?_append_right hle, ← List.getD_eq_getElem?_getD] at htrue
    have hi₂ : i - δ₁.length < δ₂.length := by rw [List.length_append] at hi; omega
    have hmem := h₂ (i - δ₁.length) hi₂ htrue
    simpa [List.length_append, add_assoc, Nat.add_sub_cancel' hle] using hmem

private theorem validSuffix_of_getElem? {w : List Bool} {E : Set ℕ} {δ : List Bool}
    (h : ValidSuffix w E δ) {x : ℕ} (hlo : w.length ≤ x) (hhi : x < (w ++ δ).length)
    (hx : (w ++ δ)[x]? = some true) : x ∈ E := by
  have hi : x - w.length < δ.length := by rw [List.length_append] at hhi; omega
  rw [List.getElem?_append_right hlo, List.getElem?_eq_getElem hi, Option.some.injEq] at hx
  have hget : δ.getD (x - w.length) false = true := by
    simpa [List.getD_eq_getElem?_getD, hi] using hx
  have := h (x - w.length) hi hget
  rwa [Nat.add_sub_cancel' hlo] at this

private theorem isSigma_zero_validSuffix {A E : Set ℕ}
    (hEA : TuringReducible E.oracle A.oracle) :
    IsSigma A 0 fun p : List Bool × List Bool => ValidSuffix p.1 E p.2 := by
  have hbit : IsPi A 0 fun q : (List Bool × List Bool) × ℕ => q.1.2.getD q.2 false = true :=
    isPi_zero_iff.2 <| isSigma_zero_iff.2
      ⟨_, ((Primrec.list_getD false).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).computableIn,
        fun _ => Iff.rfl⟩
  have hmem : IsSigma A 0 fun q : (List Bool × List Bool) × ℕ => q.1.1.length + q.2 ∈ E :=
    (isSigma_zero_mem_iff_turingReducible.2 hEA).preimage
      ((Primrec.nat_add.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
        Primrec.snd).computableIn)
  have hlen : ComputableIn {A.oracle} fun p : List Bool × List Bool => p.2.length :=
    (Primrec.list_length.comp Primrec.snd).computableIn
  exact ((IsSigma.imp hbit hmem).forall_lt hlen).of_eq fun _ => Iff.rfl

/-- Truncating the reservoir of `c` to elements at or above `m`. -/
private def CohesiveCond.restrictGe {A : Set ℕ} (c : CohesiveCond A) (m : ℕ)
    (hm : c.bits.length ≤ m) :
    CohesiveCond A where
  bits := c.bits
  reservoir := c.reservoir ∩ Set.Ici m
  infinite := by
    have heq : c.reservoir ∩ Set.Ici m = c.reservoir \ Set.Iio m := by
      ext x
      simp [Set.mem_Ici, Set.mem_Iio, not_lt]
    rw [heq]
    exact c.infinite.sdiff (Set.finite_Iio m)
  turingReducible := by
    have hIci : TuringReducible (Set.Ici m : Set ℕ).oracle A.oracle :=
      isSigma_zero_mem_iff_turingReducible.1 <| isSigma_zero_iff.2
        ⟨fun x => decide (m ≤ x),
          (Primrec.nat_le.decide.comp (Primrec.const m) Primrec.id).computableIn,
          fun x => by simp⟩
    exact c.turingReducible.inter_oracle hIci
  ge_length _ hx := hm.trans hx.2

/-- Appending a suffix `δ` to `c.bits` and cutting the reservoir to `≥ (c.bits ++ δ).length`. -/
private def CohesiveCond.extendSuffix {A : Set ℕ} (c : CohesiveCond A) (δ : List Bool) :
    CohesiveCond A :=
  let c₁ := c.restrictGe (c.bits ++ δ).length (by simp)
  { bits := c.bits ++ δ
    reservoir := c₁.reservoir
    infinite := c₁.infinite
    turingReducible := c₁.turingReducible
    ge_length := fun _ hx => hx.2 }

private theorem CohesiveCond.extendSuffix_bits {A : Set ℕ} (c : CohesiveCond A) (δ : List Bool) :
    (c.extendSuffix δ).bits = c.bits ++ δ :=
  rfl

private theorem CohesiveCond.extendSuffix_reservoir_subset {A : Set ℕ} (c : CohesiveCond A)
    (δ : List Bool) : (c.extendSuffix δ).reservoir ⊆ c.reservoir :=
  Set.inter_subset_left

private theorem CohesiveCond.compat_of_extendSuffix {A : Set ℕ} {c : CohesiveCond A}
    {δ : List Bool} {G : Set ℕ} (hδ : ValidSuffix c.bits c.reservoir δ)
    (hG : (c.extendSuffix δ).Compat G) : c.Compat G := by
  refine ⟨hG.1.of_prefix (List.prefix_append _ _), fun x hlo hx => ?_⟩
  by_cases hhi : x < (c.bits ++ δ).length
  · have hget : (c.bits ++ δ)[x]? = some true := by
      rw [List.getElem?_eq_getElem hhi, Option.some.injEq]
      exact (hG.1.mem_iff_getElem hhi).1 hx
    exact validSuffix_of_getElem? hδ hlo hhi hget
  · exact (hG.2 x (Nat.le_of_not_lt hhi) hx).1

private theorem exists_validSuffix_evaln_of_mem_eval_join {A G : Set ℕ} {c : CohesiveCond A}
    (hG : c.Compat G) {e : Code} {n y : ℕ} (hy : y ∈ Code.eval (G.join A).oracle e n) :
    ∃ (δ : List Bool) (k : ℕ) (d : Code.Halt),
      ValidSuffix c.bits c.reservoir δ ∧
      Code.evaln (Code.bitAnswers (A.joinBits (c.bits ++ δ))) k e n = some d ∧ d.output = y := by
  classical
  obtain ⟨τ, k, d, hτext, hτeval, hτout⟩ :=
    Code.exists_append_evaln_bitAnswers_of_mem_eval_oracle (A := G.join A) (σ := [])
      (Set.extendsBits_nil _) hy
  rw [List.nil_append] at hτext hτeval
  let m := max c.bits.length τ.length
  let w' := (List.range m).map fun z => decide (z ∈ G)
  obtain ⟨δ, hδeq⟩ := hG.1.prefix_map_range (le_max_left c.bits.length τ.length)
  have hδeq' : c.bits ++ δ = w' := hδeq
  have hw'ext : G.ExtendsBits w' := Set.extendsBits_map_range G m
  have hvalid : ValidSuffix c.bits c.reservoir δ := by
    intro i hi htrue
    have hget : w'[c.bits.length + i]? = some true := by
      rw [← hδeq', List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      simpa [List.getD_eq_getElem?_getD, hi] using htrue
    exact hG.2 _ (Nat.le_add_right _ _) (hw'ext.mem_iff hget |>.2 rfl)
  have hpre : τ <+: A.joinBits w' :=
    hτext.prefix_of_length_le hw'ext.join_joinBits (by simp [w', m]; omega)
  refine ⟨δ, k, d, hvalid, ?_, hτout⟩
  rw [hδeq']
  exact Code.evaln_bitAnswers_of_prefix hpre hτeval

/-- One step of the computable search building an `A`-computable path when all three forcing
obstructions fail. -/
private def avoidStepPred (A : Set ℕ) (c : CohesiveCond A) (e : Code)
    (q : (List Bool × ℕ) × ℕ) (m : ℕ) : Prop :=
  ¬ValidSuffix c.bits c.reservoir q.1.1 ∨
    (Encodable.decode (α := List Bool × ℕ) m).elim False fun p =>
      ValidSuffix (c.bits ++ q.1.1) c.reservoir p.1 ∧ q.1.2 ≤ p.2 ∧
      (Code.evaln (Code.bitAnswers (A.joinBits (c.bits ++ q.1.1 ++ p.1))) p.2 e q.2).isSome

private theorem isSigma_zero_avoidStepInner (A : Set ℕ) (c : CohesiveCond A) (e : Code) :
    IsSigma A 0 fun s : (((List Bool × ℕ) × ℕ) × ℕ) × (List Bool × ℕ) =>
      ValidSuffix (c.bits ++ s.1.1.1.1) c.reservoir s.2.1 ∧ s.1.1.1.2 ≤ s.2.2 ∧
      (Code.evaln (Code.bitAnswers (A.joinBits (c.bits ++ s.1.1.1.1 ++ s.2.1))) s.2.2 e
        s.1.1.2).isSome := by
  have hpref : ComputableIn {A.oracle} fun s : (((List Bool × ℕ) × ℕ) × ℕ) × (List Bool × ℕ) =>
      c.bits ++ s.1.1.1.1 :=
    Primrec.list_append.computableIn.comp
      ((ComputableIn.const c.bits).pair
        (ComputableIn.fst.comp (ComputableIn.fst.comp (ComputableIn.fst.comp ComputableIn.fst))))
  have hvs : IsSigma A 0 fun s : (((List Bool × ℕ) × ℕ) × ℕ) × (List Bool × ℕ) =>
      ValidSuffix (c.bits ++ s.1.1.1.1) c.reservoir s.2.1 :=
    (isSigma_zero_validSuffix c.turingReducible).preimage
      (hpref.pair (ComputableIn.fst.comp ComputableIn.snd))
  have hle : IsSigma A 0 fun s : (((List Bool × ℕ) × ℕ) × ℕ) × (List Bool × ℕ) =>
      s.1.1.1.2 ≤ s.2.2 :=
    isSigma_zero_iff.2 ⟨_, Primrec.nat_le.decide.computableIn.comp
      ((ComputableIn.snd.comp (ComputableIn.fst.comp (ComputableIn.fst.comp ComputableIn.fst))).pair
        (ComputableIn.snd.comp ComputableIn.snd)), fun _ => decide_eq_true_iff⟩
  have hfull : ComputableIn {A.oracle} fun s : (((List Bool × ℕ) × ℕ) × ℕ) × (List Bool × ℕ) =>
      A.joinBits (c.bits ++ s.1.1.1.1 ++ s.2.1) :=
    A.computableIn_joinBits.comp
      (Primrec.list_append.computableIn.comp (hpref.pair (ComputableIn.fst.comp ComputableIn.snd)))
  have hrun : ComputableIn {A.oracle} fun s : (((List Bool × ℕ) × ℕ) × ℕ) × (List Bool × ℕ) =>
      (Code.evaln (Code.bitAnswers (A.joinBits (c.bits ++ s.1.1.1.1 ++ s.2.1))) s.2.2 e
        s.1.1.2).isSome :=
    Primrec.option_isSome.computableIn.comp
      (Code.primrec_evaln_bitAnswers.computableIn.comp
        (hfull.pair ((ComputableIn.snd.comp ComputableIn.snd).pair
          ((ComputableIn.const e).pair
            (ComputableIn.snd.comp (ComputableIn.fst.comp ComputableIn.fst))))))
  exact hvs.and (hle.and (isSigma_zero_iff.2 ⟨_, hrun, fun _ => Iff.rfl⟩))

private theorem isSigma_zero_avoidStepPred (A : Set ℕ) (c : CohesiveCond A) (e : Code) :
    IsSigma A 0 fun r : ((List Bool × ℕ) × ℕ) × ℕ => avoidStepPred A c e r.1 r.2 := by
  have hv₁ : IsSigma A 0 fun r : ((List Bool × ℕ) × ℕ) × ℕ =>
      ¬ValidSuffix c.bits c.reservoir r.1.1.1 :=
    isSigma_not_iff.2 (isPi_zero_iff.2
      ((isSigma_zero_validSuffix c.turingReducible).preimage
        ((ComputableIn.const c.bits).pair
          (ComputableIn.fst.comp (ComputableIn.fst.comp ComputableIn.fst)))))
  obtain ⟨bin, hbin, hbineq⟩ := isSigma_zero_iff.1 (isSigma_zero_avoidStepInner A c e)
  have hdec : ComputableIn {A.oracle} fun r : ((List Bool × ℕ) × ℕ) × ℕ =>
      Encodable.decode (α := List Bool × ℕ) r.2 :=
    (Primrec.decode.comp Primrec.snd).computableIn
  have hopt : ComputableIn {A.oracle} fun r : ((List Bool × ℕ) × ℕ) × ℕ =>
      ((Encodable.decode (α := List Bool × ℕ) r.2).map fun p => bin (r, p)).getD false :=
    (Primrec.option_getD.comp Primrec.id (Primrec.const false)).computableIn.comp
      (hdec.option_map hbin)
  have hopt_sigma : IsSigma A 0 fun r : ((List Bool × ℕ) × ℕ) × ℕ =>
      (Encodable.decode (α := List Bool × ℕ) r.2).elim False fun p =>
        ValidSuffix (c.bits ++ r.1.1.1) c.reservoir p.1 ∧ r.1.1.2 ≤ p.2 ∧
        (Code.evaln (Code.bitAnswers (A.joinBits (c.bits ++ r.1.1.1 ++ p.1))) p.2 e
          r.1.2).isSome :=
    isSigma_zero_iff.2 ⟨_, hopt, fun r => by
      cases h : Encodable.decode (α := List Bool × ℕ) r.2 with
      | none => simp
      | some p => simpa [List.append_assoc] using hbineq (r, p)⟩
  exact (hv₁.or hopt_sigma).of_eq fun _ => Iff.rfl

/-- Decode a candidate suffix/fuel pair `m` and append it to `s`, keeping `s` if decoding fails. -/
private def decodeAppendStep (s : List Bool × ℕ) (m : ℕ) : List Bool × ℕ :=
  ((Encodable.decode (α := List Bool × ℕ) m).map fun p => (s.1 ++ p.1, max s.2 p.2)).getD s

private theorem primrec_decodeAppendStep :
    Primrec fun r : (List Bool × ℕ) × ℕ => decodeAppendStep r.1 r.2 := by
  have hdec : Primrec fun r : (List Bool × ℕ) × ℕ => Encodable.decode (α := List Bool × ℕ) r.2 :=
    Primrec.decode.comp Primrec.snd
  have hupd : Primrec₂ fun (r : (List Bool × ℕ) × ℕ) (p : List Bool × ℕ) =>
      (r.1.1 ++ p.1, max r.1.2 p.2) :=
    ((Primrec.list_append.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.fst.comp Primrec.snd)).pair
      (Primrec.nat_max.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd))).to₂
  exact Primrec.option_getD.comp (Primrec.option_map hdec hupd) Primrec.fst

/-- Iterating a primitive-recursive state update parameterized by an oracle-computable step
function is oracle-computable. -/
private theorem computableIn_iterate_param {O : Set (ℕ →. ℕ)}
    {β : Type*} [Primcodable β] (init : β) (step : β → ℕ → β)
    (hstep : Primrec fun r : β × ℕ => step r.1 r.2)
    {f : (β × ℕ) → ℕ} (hf : ComputableIn O f) :
    ComputableIn O fun n =>
      Nat.rec (motive := fun _ => β) init (fun j s => step s (f (s, j))) n := by
  have hargs : ComputableIn O fun q : ℕ × (ℕ × β) => (q.2.2, q.2.1) :=
    (ComputableIn.snd.comp ComputableIn.snd).pair (ComputableIn.fst.comp ComputableIn.snd)
  have hrec : ComputableIn₂ O fun (_ : ℕ) (p : ℕ × β) => step p.2 (f (p.2, p.1)) :=
    (hstep.computableIn.comp
      ((ComputableIn.snd.comp ComputableIn.snd).pair (hf.comp hargs))).of_eq fun _ => rfl
  exact (ComputableIn.nat_rec ComputableIn.id (ComputableIn.const init) hrec).of_eq fun _ => rfl

private theorem exists_computable_seq_of_finder {A : Set ℕ}
    {b : ((List Bool × ℕ) × ℕ) → ℕ → Bool} (hb : ComputableIn₂ {A.oracle} b)
    (hex : ∀ q, ∃ m, b q m = true) :
    ∃ seq : ℕ → List Bool × ℕ, ComputableIn {A.oracle} seq ∧
      seq 0 = ([], 0) ∧
      ∀ n, seq (n + 1) = decodeAppendStep (seq n) (Nat.find (hex (seq n, n))) := by
  have hfind : ComputableIn {A.oracle} fun q => Nat.find (hex q) :=
    ComputableIn.find (P := fun q m => b q m = true) (hb.of_eq fun _ => by simp) hex
  exact ⟨_, computableIn_iterate_param ([], 0) decodeAppendStep primrec_decodeAppendStep hfind,
    rfl, fun _ => rfl⟩

private theorem avoidSeq_step_spec {A : Set ℕ} {c : CohesiveCond A} {e : Code}
    {s : List Bool × ℕ} {n m : ℕ}
    (hspec : avoidStepPred A c e (s, n) m)
    (ih : ValidSuffix c.bits c.reservoir s.1 ∧
      ∀ j < n, (Code.evaln (Code.bitAnswers (A.joinBits (c.bits ++ s.1))) s.2 e j).isSome) :
    let s' := decodeAppendStep s m
    ValidSuffix c.bits c.reservoir s'.1 ∧
      ∀ j < n + 1,
        (Code.evaln (Code.bitAnswers (A.joinBits (c.bits ++ s'.1))) s'.2 e j).isSome := by
  have hpos := hspec.resolve_left (not_not.2 ih.1)
  cases hdec : Encodable.decode (α := List Bool × ℕ) m with
  | none => simp [hdec] at hpos
  | some p =>
    simp only [hdec, Option.elim_some] at hpos
    dsimp only [decodeAppendStep]
    rw [hdec, Option.map_some, Option.getD_some]
    refine ⟨validSuffix_append ih.1 hpos.1, fun j hj => ?_⟩
    by_cases hjn : j < n
    · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (ih.2 j hjn)
      have hpre : A.joinBits (c.bits ++ s.1) <+: A.joinBits (c.bits ++ (s.1 ++ p.1)) :=
        Set.joinBits_prefix_joinBits (by rw [← List.append_assoc]; exact List.prefix_append _ _)
      exact Option.isSome_iff_exists.2 ⟨d, Code.evaln_mono (le_max_left _ _)
        (Code.evaln_bitAnswers_of_prefix hpre hd)⟩
    · obtain rfl : j = n := by omega
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hpos.2.2
      exact Option.isSome_iff_exists.2 ⟨d, Code.evaln_mono (le_max_right _ _)
        (by rwa [List.append_assoc] at hd)⟩

private theorem decodeAppendStep_mono (s : List Bool × ℕ) (m : ℕ) :
    s.1 <+: (decodeAppendStep s m).1 ∧ s.2 ≤ (decodeAppendStep s m).2 := by
  dsimp only [decodeAppendStep]
  cases Encodable.decode (α := List Bool × ℕ) m with
  | none => exact ⟨List.prefix_rfl, le_rfl⟩
  | some p => exact ⟨List.prefix_append _ _, le_max_left _ _⟩

/-- Construct a computable sequence of valid suffix/fuel extensions for `e` over `c`. -/
private theorem exists_computable_avoidSeq {A : Set ℕ} {c : CohesiveCond A} {e : Code}
    (hcont : ∀ δ n, ValidSuffix c.bits c.reservoir δ →
      ∃ δ' k', ValidSuffix (c.bits ++ δ) c.reservoir δ' ∧
        (Code.evaln (Code.bitAnswers (A.joinBits (c.bits ++ δ ++ δ'))) k' e n).isSome) :
    ∃ seq : ℕ → List Bool × ℕ, ComputableIn {A.oracle} seq ∧
      (∀ n, ValidSuffix c.bits c.reservoir (seq n).1 ∧
        ∀ j < n, (Code.evaln (Code.bitAnswers (A.joinBits (c.bits ++ (seq n).1)))
          (seq n).2 e j).isSome) ∧
      (∀ {m n}, m ≤ n → (seq m).1 <+: (seq n).1 ∧ (seq m).2 ≤ (seq n).2) := by
  obtain ⟨b, hb, hbeq⟩ := isSigma_zero_iff.1 (isSigma_zero_avoidStepPred A c e)
  have hex (q : (List Bool × ℕ) × ℕ) : ∃ m, b (q, m) = true := by
    by_cases hv : ValidSuffix c.bits c.reservoir q.1.1
    · obtain ⟨δ', k', hδ', hsome⟩ := hcont q.1.1 q.2 hv
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hsome
      refine ⟨Encodable.encode (δ', max q.1.2 k'), (hbeq _).2 (Or.inr ?_)⟩
      simp only [Encodable.encodek, Option.elim_some]
      exact ⟨hδ', le_max_left _ _, Option.isSome_iff_exists.2
        ⟨d, Code.evaln_mono (le_max_right q.1.2 k') hd⟩⟩
    · exact ⟨0, (hbeq _).2 (Or.inl hv)⟩
  obtain ⟨seq, hseq_comp, hseq_zero, hseq_succ⟩ :=
    exists_computable_seq_of_finder (b := fun q m => b (q, m)) hb hex
  refine ⟨seq, hseq_comp, fun n => ?_, fun {m n} hmn => ?_⟩
  · induction n with
    | zero => rw [hseq_zero]; exact ⟨validSuffix_nil _ _, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
    | succ n ih =>
      rw [hseq_succ n]
      exact avoidSeq_step_spec ((hbeq _).1 (Nat.find_spec (hex (seq n, n)))) ih
  · induction hmn with
    | refl => exact ⟨List.prefix_rfl, le_rfl⟩
    | @step n _ ih =>
      have hst := decodeAppendStep_mono (seq n) (Nat.find (hex (seq n, n)))
      rw [← hseq_succ n] at hst
      exact ⟨ih.1.trans hst.1, ih.2.trans hst.2⟩

/-- If `e` only outputs Booleans along valid suffixes of `c`, every finite tuple forced by `e`
along a valid suffix lies in `T`, and `e` can always be extended to halt on any input, then `T`
contains an `A`-computable infinite path. -/
private theorem exists_isPath_turingReducible_of_avoid_cases_fail {A : Set ℕ} {c : CohesiveCond A}
    {T : Set (List Bool)} {e : Code}
    (hbool : ∀ δ k n d, ValidSuffix c.bits c.reservoir δ →
      Code.evaln (Code.bitAnswers (A.joinBits (c.bits ++ δ))) k e n = some d →
      d.output = 0 ∨ d.output = 1)
    (htree : ∀ δ k (σ : List Bool), ValidSuffix c.bits c.reservoir δ →
      (∀ (j : ℕ) (hj : j < σ.length), ∃ d,
        Code.evaln (Code.bitAnswers (A.joinBits (c.bits ++ δ))) k e j = some d ∧
          d.output = (σ[j]'hj).toNat) → σ ∈ T)
    (hcont : ∀ δ n, ValidSuffix c.bits c.reservoir δ →
      ∃ δ' k', ValidSuffix (c.bits ++ δ) c.reservoir δ' ∧
        (Code.evaln (Code.bitAnswers (A.joinBits (c.bits ++ δ ++ δ'))) k' e n).isSome) :
    ∃ f : ℕ → Bool, IsPath f T ∧ TuringReducible (pathSet f).oracle A.oracle := by
  obtain ⟨seq, hseq_comp, hseq_spec, hseq_mono⟩ := exists_computable_avoidSeq hcont
  let f : ℕ → Bool := fun j =>
    ((Code.evaln (Code.bitAnswers (A.joinBits (c.bits ++ (seq (j + 1)).1)))
      (seq (j + 1)).2 e j).map fun d => decide (d.output = 1)).getD false
  have hf_comp : ComputableIn {A.oracle} f := by
    have hs := hseq_comp.comp Primrec.succ.computableIn
    have hbits : ComputableIn {A.oracle} fun j => A.joinBits (c.bits ++ (seq (j + 1)).1) :=
      A.computableIn_joinBits.comp
        (Primrec.list_append.computableIn.comp
          ((ComputableIn.const c.bits).pair (ComputableIn.fst.comp hs)))
    have hrun := Code.primrec_evaln_bitAnswers.computableIn.comp
      (hbits.pair ((ComputableIn.snd.comp hs).pair
        ((ComputableIn.const e).pair ComputableIn.id)))
    have hout : Primrec fun o : Option Code.Halt =>
        (o.map fun d => decide (d.output = 1)).getD false :=
      Primrec.option_getD.comp
        (Primrec.option_map Primrec.id
          (Primrec.eq.decide.comp (Code.Halt.primrec_output.comp Primrec.snd)
            (Primrec.const 1)).to₂) (Primrec.const false)
    exact hout.computableIn.comp hrun
  refine ⟨f, isPath_iff.2 fun n => ?_, (turingReducible_pathSet_iff_computableIn f A).2 hf_comp⟩
  refine htree (seq n).1 (seq n).2 (Descriptive.Tree.initialSegment f n) (hseq_spec n).1
    fun j hj => ?_
  rw [Descriptive.Tree.length_initialSegment] at hj
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 ((hseq_spec (j + 1)).2 j (Nat.lt_succ_self j))
  obtain ⟨hpre, hle⟩ := hseq_mono (Nat.succ_le_of_lt hj)
  have hpref_j : A.joinBits (c.bits ++ (seq (j + 1)).1) <+: A.joinBits (c.bits ++ (seq n).1) :=
    Set.joinBits_prefix_joinBits ((List.prefix_append_right_inj _).2 hpre)
  refine ⟨d, Code.evaln_mono hle (Code.evaln_bitAnswers_of_prefix hpref_j hd), ?_⟩
  rw [Descriptive.Tree.getElem_initialSegment]
  have hf_val : f j = decide (d.output = 1) := by simp [f, hd]
  rw [hf_val]
  rcases hbool _ _ _ _ (hseq_spec (j + 1)).1 hd with h0 | h1
  · simp [h0]
  · simp [h1]

private theorem eq_initialSegment_of_evaln {A G : Set ℕ} {c : CohesiveCond A}
    {δ : List Bool} {k : ℕ} {e : Code} {σ : List Bool} {f : ℕ → Bool}
    (hG : (c.extendSuffix δ).Compat G)
    (hσ : ∀ (j : ℕ) (hj : j < σ.length), ∃ d,
      Code.evaln (Code.bitAnswers (A.joinBits (c.bits ++ δ))) k e j = some d ∧
        d.output = (σ[j]'hj).toNat)
    (heq : Code.eval (G.join A).oracle e = (pathSet f).oracle) :
    σ = Descriptive.Tree.initialSegment f σ.length := by
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  obtain ⟨d, hd, hout⟩ := hσ j hj
  have hmem : d.output ∈ Code.eval (G.join A).oracle e j :=
    Code.mem_eval_oracle_of_evaln_bitAnswers hG.1.join_joinBits hd
  rw [heq, Set.oracle_apply, Part.mem_some_iff] at hmem
  rw [Descriptive.Tree.getElem_initialSegment]
  have hf' : (σ[j]'hj).toNat = (f j).toNat := by
    rw [← hout, hmem]
    cases hfj : f j <;> simp [mem_pathSet_iff, hfj]
  cases hσj : σ[j]'hj <;> cases hfj : f j <;> simp [hσj, hfj] at hf' ⊢

/-- Forcing step to prevent `Code.eval (G.join A).oracle e` from computing any infinite path
through `T` when `T` has no `A`-computable infinite path. -/
private theorem exists_avoidStep {A : Set ℕ} (c : CohesiveCond A) {T : Set (List Bool)}
    (hno : ∀ f : ℕ → Bool, IsPath f T → ¬TuringReducible (pathSet f).oracle A.oracle) (e : Code) :
    ∃ δ : List Bool, ValidSuffix c.bits c.reservoir δ ∧
      ∀ G : Set ℕ, (c.extendSuffix δ).Compat G →
        ∀ f : ℕ → Bool, IsPath f T → Code.eval (G.join A).oracle e ≠ (pathSet f).oracle := by
  by_cases hbool : ∀ δ k n d, ValidSuffix c.bits c.reservoir δ →
      Code.evaln (Code.bitAnswers (A.joinBits (c.bits ++ δ))) k e n = some d →
      d.output = 0 ∨ d.output = 1
  · by_cases htree : ∀ δ k (σ : List Bool), ValidSuffix c.bits c.reservoir δ →
        (∀ (j : ℕ) (hj : j < σ.length), ∃ d,
          Code.evaln (Code.bitAnswers (A.joinBits (c.bits ++ δ))) k e j = some d ∧
            d.output = (σ[j]'hj).toNat) → σ ∈ T
    · by_cases hcont : ∀ δ n, ValidSuffix c.bits c.reservoir δ →
          ∃ δ' k', ValidSuffix (c.bits ++ δ) c.reservoir δ' ∧
            (Code.evaln (Code.bitAnswers (A.joinBits (c.bits ++ δ ++ δ'))) k' e n).isSome
      · obtain ⟨f, hf, hfc⟩ :=
          exists_isPath_turingReducible_of_avoid_cases_fail hbool htree hcont
        exact (hno f hf hfc).elim
      · push Not at hcont
        obtain ⟨δ, n, hδ, hdiv⟩ := hcont
        refine ⟨δ, hδ, fun G hG f _ heq => ?_⟩
        have hmem : ((pathSet f).indicator 1 n) ∈ Code.eval (G.join A).oracle e n := by
          rw [heq, Set.oracle_apply]; exact Part.mem_some _
        obtain ⟨δ', k', d, hδ', hd, -⟩ := exists_validSuffix_evaln_of_mem_eval_join hG hmem
        rw [CohesiveCond.extendSuffix_bits] at hd hδ'
        exact hdiv δ' k' (fun i hi ht => (hδ' i hi ht).1)
          (Option.isSome_iff_exists.2 ⟨d, by simpa [List.append_assoc] using hd⟩)
    · push Not at htree
      obtain ⟨δ, k, σ, hδ, hσ, hnotT⟩ := htree
      exact ⟨δ, hδ, fun G hG f hf heq =>
        hnotT (eq_initialSegment_of_evaln hG hσ heq ▸ isPath_iff.1 hf σ.length)⟩
  · push Not at hbool
    obtain ⟨δ, k, n, d, hδ, hd, h0, h1⟩ := hbool
    refine ⟨δ, hδ, fun G hG f _ heq => ?_⟩
    have hmem : d.output ∈ Code.eval (G.join A).oracle e n :=
      Code.mem_eval_oracle_of_evaln_bitAnswers hG.1.join_joinBits hd
    rw [heq, Set.oracle_apply, Part.mem_some_iff] at hmem
    by_cases hn : n ∈ pathSet f <;> simp [hn] at hmem <;> contradiction

/-- Forcing step that adds one element to the committed prefix and restricts the reservoir to
either `S` or `Sᶜ`. -/
private theorem exists_cohesiveStep {A S : Set ℕ} (c : CohesiveCond A)
    (hSA : TuringReducible S.oracle A.oracle) :
    ∃ c' : CohesiveCond A,
      c.bits <+: c'.bits ∧
      (∃ m, c.bits.length ≤ m ∧ m < c'.bits.length ∧ c'.bits[m]? = some true) ∧
      (∀ G, c'.Compat G → c.Compat G) ∧
      (c'.reservoir ⊆ S ∨ c'.reservoir ⊆ Sᶜ) := by
  obtain ⟨m, hm⟩ := c.infinite.nonempty
  have hmlen : c.bits.length ≤ m := c.ge_length m hm
  let δ := List.replicate (m - c.bits.length) false ++ [true]
  have hδvalid : ValidSuffix c.bits c.reservoir δ := by
    intro i hi htrue
    rw [List.getD_eq_getElem?_getD] at htrue
    by_cases hlt : i < m - c.bits.length
    · rw [List.getElem?_append_left (by simp [hlt])] at htrue
      simp [hlt] at htrue
    · have hieq : i = m - c.bits.length := by simp [δ] at hi; omega
      simpa [hieq, Nat.add_sub_cancel' hmlen] using hm
  let c₁ := c.extendSuffix δ
  have hm_lt : m < c₁.bits.length := by
    simp [c₁, CohesiveCond.extendSuffix_bits, δ]; omega
  have hm_bit : c₁.bits[m]? = some true := by
    rw [CohesiveCond.extendSuffix_bits, List.getElem?_append_right hmlen]
    simp [δ]
  have hpart : c₁.reservoir = (c₁.reservoir ∩ S) ∪ (c₁.reservoir ∩ Sᶜ) := by
    ext x; simp
  have hinf_or : (c₁.reservoir ∩ S).Infinite ∨ (c₁.reservoir ∩ Sᶜ).Infinite := by
    by_contra h
    push Not at h
    exact c₁.infinite (hpart ▸ h.1.union h.2)
  rcases hinf_or with hinf | hinf
  · refine ⟨⟨c₁.bits, c₁.reservoir ∩ S, hinf, c₁.turingReducible.inter_oracle hSA,
      fun x hx => c₁.ge_length x hx.1⟩, List.prefix_append _ _, ⟨m, hmlen, hm_lt, hm_bit⟩,
      fun G hG => c.compat_of_extendSuffix hδvalid ⟨hG.1, fun x hx hG' => (hG.2 x hx hG').1⟩,
      Or.inl Set.inter_subset_right⟩
  · have hScA : TuringReducible Sᶜ.oracle A.oracle :=
      (S.oracle_compl_turingEquivalent).1.trans hSA
    refine ⟨⟨c₁.bits, c₁.reservoir ∩ Sᶜ, hinf, c₁.turingReducible.inter_oracle hScA,
      fun x hx => c₁.ge_length x hx.1⟩, List.prefix_append _ _, ⟨m, hmlen, hm_lt, hm_bit⟩,
      fun G hG => c.compat_of_extendSuffix hδvalid ⟨hG.1, fun x hx hG' => (hG.2 x hx hG').1⟩,
      Or.inr Set.inter_subset_right⟩

private noncomputable def avoidChainStep {A : Set ℕ} {R : ℕ → Set ℕ} {T : Set (List Bool)}
    (hR : ∀ i, TuringReducible (R i).oracle A.oracle)
    (hno : ∀ f : ℕ → Bool, IsPath f T → ¬TuringReducible (pathSet f).oracle A.oracle)
    (s : ℕ) (c : CohesiveCond A) : CohesiveCond A :=
  if s % 2 = 0 then (exists_cohesiveStep c (hR (s / 2))).choose
  else c.extendSuffix (exists_avoidStep c hno (Code.ofNatCode (s / 2))).choose

private noncomputable def avoidChain {A : Set ℕ} {R : ℕ → Set ℕ} {T : Set (List Bool)}
    (hR : ∀ i, TuringReducible (R i).oracle A.oracle)
    (hno : ∀ f : ℕ → Bool, IsPath f T → ¬TuringReducible (pathSet f).oracle A.oracle) :
    ℕ → CohesiveCond A
  | 0 => ⟨[], Set.univ, Set.infinite_univ,
      isSigma_zero_mem_iff_turingReducible.1
        (isSigma_zero_iff.2 ⟨fun _ => true, ComputableIn.const true, fun _ => by simp⟩),
      fun _ _ => Nat.zero_le _⟩
  | s + 1 => avoidChainStep hR hno s (avoidChain hR hno s)

private theorem avoidChain_prefix_succ {A : Set ℕ} {R : ℕ → Set ℕ} {T : Set (List Bool)}
    (hR : ∀ i, TuringReducible (R i).oracle A.oracle)
    (hno : ∀ f : ℕ → Bool, IsPath f T → ¬TuringReducible (pathSet f).oracle A.oracle) (s : ℕ) :
    (avoidChain hR hno s).bits <+: (avoidChain hR hno (s + 1)).bits := by
  dsimp only [avoidChain, avoidChainStep]
  split_ifs
  · exact (exists_cohesiveStep (avoidChain hR hno s) (hR (s / 2))).choose_spec.1
  · exact List.prefix_append _ _

private theorem avoidChain_bits_length_mono {A : Set ℕ} {R : ℕ → Set ℕ} {T : Set (List Bool)}
    (hR : ∀ i, TuringReducible (R i).oracle A.oracle)
    (hno : ∀ f : ℕ → Bool, IsPath f T → ¬TuringReducible (pathSet f).oracle A.oracle)
    {u v : ℕ} (huv : u ≤ v) :
    (avoidChain hR hno u).bits.length ≤ (avoidChain hR hno v).bits.length := by
  induction huv with
  | refl => exact le_rfl
  | @step v _ ih => exact ih.trans (avoidChain_prefix_succ hR hno v).length_le

private theorem avoidChain_step_compat {A : Set ℕ} {R : ℕ → Set ℕ} {T : Set (List Bool)}
    (hR : ∀ i, TuringReducible (R i).oracle A.oracle)
    (hno : ∀ f : ℕ → Bool, IsPath f T → ¬TuringReducible (pathSet f).oracle A.oracle) (s : ℕ) :
    ∀ G, (avoidChain hR hno (s + 1)).Compat G → (avoidChain hR hno s).Compat G := by
  dsimp only [avoidChain, avoidChainStep]
  split_ifs
  · exact (exists_cohesiveStep (avoidChain hR hno s) (hR (s / 2))).choose_spec.2.2.1
  · exact fun G hG => (avoidChain hR hno s).compat_of_extendSuffix
      (exists_avoidStep (avoidChain hR hno s) hno (Code.ofNatCode (s / 2))).choose_spec.1 hG

private theorem avoidChain_reservoir_subset_succ {A : Set ℕ} {R : ℕ → Set ℕ} {T : Set (List Bool)}
    (hR : ∀ i, TuringReducible (R i).oracle A.oracle)
    (hno : ∀ f : ℕ → Bool, IsPath f T → ¬TuringReducible (pathSet f).oracle A.oracle) (s : ℕ) :
    (avoidChain hR hno (s + 1)).reservoir ⊆ (avoidChain hR hno s).reservoir := by
  intro x hx
  let c₁ := avoidChain hR hno (s + 1)
  have hxge : c₁.bits.length ≤ x := c₁.ge_length x hx
  let G : Set ℕ := {z | c₁.bits[z]? = some true} ∪ {x}
  have hcomp : c₁.Compat G := by
    refine ⟨(Set.extendsBits_def G c₁.bits).2 fun z b hz => ?_, fun y hy hyG => ?_⟩
    · have hzlt : z < c₁.bits.length := (List.getElem?_eq_some_iff.1 hz).1
      have hne : z ≠ x := by omega
      simp [G, hz, hne]
    · rcases hyG with hyG | rfl
      · simp [List.getElem?_eq_none hy] at hyG
      · exact hx
  exact (avoidChain_step_compat hR hno s G hcomp).2 x
    ((avoidChain_prefix_succ hR hno s).length_le.trans hxge) (Or.inr rfl)

private theorem avoidChain_step_mem_reservoir {A : Set ℕ} {R : ℕ → Set ℕ} {T : Set (List Bool)}
    (hR : ∀ i, TuringReducible (R i).oracle A.oracle)
    (hno : ∀ f : ℕ → Bool, IsPath f T → ¬TuringReducible (pathSet f).oracle A.oracle)
    (s : ℕ) {x : ℕ} (hlo : (avoidChain hR hno s).bits.length ≤ x)
    (hx : (avoidChain hR hno (s + 1)).bits[x]? = some true) :
    x ∈ (avoidChain hR hno s).reservoir := by
  let G : Set ℕ := {z | (avoidChain hR hno (s + 1)).bits[z]? = some true}
  have hGcompat : (avoidChain hR hno (s + 1)).Compat G :=
    ⟨Set.extendsBits_setOf_getElem?_eq_some_true, fun y hy h => by
      simp [G, List.getElem?_eq_none hy] at h⟩
  exact (avoidChain_step_compat hR hno s G hGcompat).2 x hlo hx

private theorem avoidChain_length_ge {A : Set ℕ} {R : ℕ → Set ℕ} {T : Set (List Bool)}
    (hR : ∀ i, TuringReducible (R i).oracle A.oracle)
    (hno : ∀ f : ℕ → Bool, IsPath f T → ¬TuringReducible (pathSet f).oracle A.oracle) (s : ℕ) :
    (s + 1) / 2 ≤ (avoidChain hR hno s).bits.length := by
  induction s with
  | zero => simp
  | succ s ih =>
    by_cases hs : s % 2 = 0
    · have hspec : ∃ m, (avoidChain hR hno s).bits.length ≤ m ∧
          m < (avoidChain hR hno (s + 1)).bits.length ∧
          (avoidChain hR hno (s + 1)).bits[m]? = some true := by
        dsimp only [avoidChain, avoidChainStep]
        simp only [hs, ite_true]
        exact (exists_cohesiveStep (avoidChain hR hno s) (hR (s / 2))).choose_spec.2.1
      obtain ⟨m, hle, hlt, -⟩ := hspec
      omega
    · have hle := (avoidChain_prefix_succ hR hno s).length_le
      omega

private theorem avoidChain_compat_bitLimit {A : Set ℕ} {R : ℕ → Set ℕ} {T : Set (List Bool)}
    (hR : ∀ i, TuringReducible (R i).oracle A.oracle)
    (hno : ∀ f : ℕ → Bool, IsPath f T → ¬TuringReducible (pathSet f).oracle A.oracle) (s : ℕ) :
    (avoidChain hR hno s).Compat (TauCeti.bitLimit fun t => (avoidChain hR hno t).bits) := by
  have hpref := avoidChain_prefix_succ hR hno
  have hres_mono : ∀ {u v : ℕ}, u ≤ v →
      (avoidChain hR hno v).reservoir ⊆ (avoidChain hR hno u).reservoir := by
    intro u v huv
    induction huv with
    | refl => exact Set.Subset.rfl
    | @step v _ ih => exact (avoidChain_reservoir_subset_succ hR hno v).trans ih
  refine ⟨TauCeti.extendsBits_bitLimit hpref s, fun x hlo hx => ?_⟩
  obtain ⟨t, ht⟩ := TauCeti.mem_bitLimit.1 hx
  have hmem : ∀ u, s ≤ u → x < (avoidChain hR hno u).bits.length →
      (avoidChain hR hno u).bits[x]? = some true → x ∈ (avoidChain hR hno s).reservoir := by
    intro u
    induction u with
    | zero =>
      intro hsu hlt _
      have hs0 : s = 0 := by omega
      rw [hs0] at hlo
      omega
    | succ u ih =>
      intro hsu hlt hbit
      by_cases hprev : x < (avoidChain hR hno u).bits.length
      · have hbit_u : (avoidChain hR hno u).bits[x]? = some true := by
          have := List.prefix_iff_getElem?.1 (hpref u) x hprev
          rw [this] at hbit
          rw [List.getElem?_eq_getElem hprev]
          exact hbit
        have hs_le_u : s ≤ u := by
          by_contra hnot
          have hle_s := avoidChain_bits_length_mono hR hno (show u + 1 ≤ s by omega)
          omega
        exact ih hs_le_u hprev hbit_u
      · have hlo_u : (avoidChain hR hno u).bits.length ≤ x := Nat.le_of_not_lt hprev
        have hs_le_u : s ≤ u := by
          by_contra hnot
          have hle_s := avoidChain_bits_length_mono hR hno (show u + 1 ≤ s by omega)
          omega
        exact hres_mono hs_le_u (avoidChain_step_mem_reservoir hR hno u hlo_u hbit)
  by_cases hst : s ≤ t
  · exact hmem t hst (List.getElem?_eq_some_iff.1 ht).1 ht
  · have hlt_s : x < (avoidChain hR hno s).bits.length :=
      (List.getElem?_eq_some_iff.1 ht).1.trans_le
        (avoidChain_bits_length_mono hR hno (Nat.le_of_not_ge hst))
    omega

private theorem avoidChain_succ_even {A : Set ℕ} {R : ℕ → Set ℕ} {T : Set (List Bool)}
    (hR : ∀ i, TuringReducible (R i).oracle A.oracle)
    (hno : ∀ f : ℕ → Bool, IsPath f T → ¬TuringReducible (pathSet f).oracle A.oracle) (i : ℕ) :
    avoidChain hR hno (2 * i + 1) =
      (exists_cohesiveStep (avoidChain hR hno (2 * i)) (hR i)).choose := by
  simp [avoidChain, avoidChainStep]

private theorem avoidChain_succ_odd {A : Set ℕ} {R : ℕ → Set ℕ} {T : Set (List Bool)}
    (hR : ∀ i, TuringReducible (R i).oracle A.oracle)
    (hno : ∀ f : ℕ → Bool, IsPath f T → ¬TuringReducible (pathSet f).oracle A.oracle) (k : ℕ) :
    avoidChain hR hno (2 * k + 1 + 1) =
      (avoidChain hR hno (2 * k + 1)).extendSuffix
        (exists_avoidStep (avoidChain hR hno (2 * k + 1)) hno (Code.ofNatCode k)).choose := by
  simp only [avoidChain, avoidChainStep, show (2 * k + 1) % 2 = 1 by omega, one_ne_zero,
    ite_false, show (2 * k + 1) / 2 = k by omega]

/-- **Binary-tree path avoidance for cohesiveness.** If `R` is a sequence of `A`-computable sets
and the binary tree `T` has no `A`-computable infinite path, then `R` has a cohesive set `G` such
that `G ⊕ A` still computes no infinite path through `T`. -/
theorem exists_isCohesive_forall_isPath_not_turingReducible_join {A : Set ℕ} {R : ℕ → Set ℕ}
    {T : Set (List Bool)} (hR : ∀ i, TuringReducible (R i).oracle A.oracle)
    (hno : ∀ f : ℕ → Bool, IsPath f T → ¬TuringReducible (pathSet f).oracle A.oracle) :
    ∃ G : Set ℕ, G.IsCohesive R ∧
      ∀ f : ℕ → Bool, IsPath f T → ¬TuringReducible (pathSet f).oracle (G.join A).oracle := by
  let G := TauCeti.bitLimit fun s => (avoidChain hR hno s).bits
  have hcompat := avoidChain_compat_bitLimit hR hno
  refine ⟨G, Set.isCohesive_iff.2 ⟨Set.infinite_of_forall_exists_gt fun a => ?_, fun i => ?_⟩,
    fun f hf hfc => ?_⟩
  · have hspec :=
      (exists_cohesiveStep (avoidChain hR hno (2 * (a + 1))) (hR (a + 1))).choose_spec.2.1
    rw [← avoidChain_succ_even hR hno (a + 1)] at hspec
    obtain ⟨m, hle, -, hbit⟩ := hspec
    have hlen : a + 1 ≤ (avoidChain hR hno (2 * (a + 1))).bits.length := by
      simpa [show (2 * (a + 1) + 1) / 2 = a + 1 by omega] using
        avoidChain_length_ge hR hno (2 * (a + 1))
    exact ⟨m, TauCeti.mem_bitLimit.2 ⟨2 * (a + 1) + 1, hbit⟩, by omega⟩
  · have hdiv := (exists_cohesiveStep (avoidChain hR hno (2 * i)) (hR i)).choose_spec.2.2.2
    rw [← avoidChain_succ_even hR hno i] at hdiv
    rcases hdiv with hsub | hsub
    · refine Or.inr ((Set.finite_Iio (avoidChain hR hno (2 * i + 1)).bits.length).subset
        fun x ⟨hxG, hxR⟩ => ?_)
      exact lt_of_not_ge fun hge => hxR (hsub ((hcompat (2 * i + 1)).2 x hge hxG))
    · refine Or.inl ((Set.finite_Iio (avoidChain hR hno (2 * i + 1)).bits.length).subset
        fun x ⟨hxG, hxR⟩ => ?_)
      exact lt_of_not_ge fun hge => hsub ((hcompat (2 * i + 1)).2 x hge hxG) hxR
  · obtain ⟨e, he⟩ := Code.turingReducible_iff_exists_code.1 hfc
    have hcomp_s := hcompat (2 * e.encodeCode + 1 + 1)
    rw [avoidChain_succ_odd hR hno e.encodeCode] at hcomp_s
    have hne := (exists_avoidStep (avoidChain hR hno (2 * e.encodeCode + 1)) hno
      (Code.ofNatCode e.encodeCode)).choose_spec.2 G hcomp_s f hf
    rw [Code.ofNatCode_encodeCode] at hne
    exact hne he

/-- `COH` preserves the class of oracles computing no infinite path through a given binary tree
`T`. -/
theorem Problem.coh_admitsPreservation_forall_isPath_not_turingReducible (T : Set (List Bool)) :
    Problem.coh.AdmitsPreservation
      {A : Set ℕ | ∀ f : ℕ → Bool, IsPath f T → ¬TuringReducible (pathSet f).oracle A.oracle} := by
  rw [Problem.admitsPreservation_iff]
  intro A hA X _ hXA
  have hR (i : ℕ) : TuringReducible ({x | Nat.pair i x ∈ X} : Set ℕ).oracle A.oracle :=
    isSigma_zero_mem_iff_turingReducible.1 <|
      (isSigma_zero_mem_iff_turingReducible.2 hXA).preimage
        (Primrec₂.natPair.comp (Primrec.const i) Primrec.id).computableIn
  obtain ⟨G, hG, hno⟩ := exists_isCohesive_forall_isPath_not_turingReducible_join hR hA
  exact ⟨G, Problem.mem_solutions_coh.2 hG, hno⟩

/-- Weak König's lemma is not `ω`-model reducible to cohesiveness (Dzhafarov–Mummert,
Corollary 4.6.15). -/
theorem wkl_not_omegaModelReducible_coh : ¬Problem.wkl ≤_ω Problem.coh := by
  obtain ⟨T, hinf, hcomp, hno⟩ := exists_computable_infinite_tree_bool_no_computable_branch
  let C : Set (Set ℕ) :=
    {A : Set ℕ | ∀ f : ℕ → Bool, IsPath f (T : Set (List Bool)) →
      ¬TuringReducible (pathSet f).oracle A.oracle}
  have hdown : ∀ ⦃X Y : Set ℕ⦄, Y ∈ C → TuringReducible X.oracle Y.oracle → X ∈ C :=
    fun _ _ hY hXY f hf hfx => hY f hf (hfx.trans hXY)
  have hnot : ¬Problem.wkl.AdmitsPreservation C := by
    rw [Problem.admitsPreservation_iff]
    push Not
    refine ⟨∅, fun f hf hfe => ?_, encodeTree (T : Set (List Bool)),
      Problem.encodeTree_mem_instances_wkl.2 (isInfiniteTree_iff.2 ⟨isTree_def.2 T.prop, hinf⟩),
      (Set.turingReducible_empty_iff _).2 (by simpa [encodeTree_def] using hcomp),
      fun Y hY hYC => ?_⟩
    · exact hno f ((isPath_iff_isBranch (isTree_def.2 T.prop)).1 hf)
        (((Set.turingReducible_empty_iff (pathSet f)).1 hfe).of_eq fun n => by
          simp [mem_pathSet_iff])
    · obtain ⟨S, -, hST, f, hf, rfl⟩ := Problem.mem_solutions_wkl.1 hY
      obtain rfl := encodeTree_injective hST
      exact hYC f hf Set.turingReducible_join_left
  exact not_omegaModelReducible_of_admitsPreservation hdown
    (Problem.coh_admitsPreservation_forall_isPath_not_turingReducible (T : Set (List Bool))) hnot

/-- Weak König's lemma is not computably reducible to cohesiveness (Dzhafarov–Mummert,
Corollary 4.2.7). -/
theorem wkl_not_computableReducible_coh : ¬Problem.wkl ≤_c Problem.coh :=
  fun h => wkl_not_omegaModelReducible_coh h.omegaModelReducible

end PathAvoidance

/-! ### Part B: Non-lowness of cohesiveness -/

section NonLowness

private theorem finite_sdiff_iff_exists_forall_ge {G S : Set ℕ} :
    (G \ S).Finite ↔ ∃ b : ℕ, ∀ s, b ≤ s → s ∈ G → s ∈ S := by
  constructor
  · intro hfin
    obtain ⟨M, hM⟩ := hfin.bddAbove
    exact ⟨M + 1, fun s hs hsG => by
      by_contra hsS
      have : s ≤ M := hM ⟨hsG, hsS⟩
      omega⟩
  · rintro ⟨b, hb⟩
    exact (Set.finite_Iio b).subset fun s ⟨hsG, hsS⟩ =>
      lt_of_not_ge fun hge => hsS (hb s hge hsG)

/-- If `G` is cohesive for the columns `R_i = {s | ⟨i, s⟩ ∈ R}` of `R`, then the set of indices
`i` for which `G \ R_i` is finite is Turing reducible to `(G ⊕ R)'`. -/
theorem turingReducible_setOf_finite_sdiff_jump_join {G R : Set ℕ}
    (hG : G.IsCohesive fun i => {s | Nat.pair i s ∈ R}) :
    TuringReducible ({i : ℕ | (G \ {s | Nat.pair i s ∈ R}).Finite} : Set ℕ).oracle
      (G.join R).jump.oracle := by
  let D : Set ℕ := {i | (G \ {s | Nat.pair i s ∈ R}).Finite}
  have hnot_iff (i : ℕ) : i ∉ D ↔ ∃ b, ∀ s, b ≤ s → s ∈ G → Nat.pair i s ∉ R := by
    have hfin_inter :
        (G ∩ {s | Nat.pair i s ∈ R}).Finite ↔ (G \ {s | Nat.pair i s ∉ R}).Finite := by
      simp [Set.sdiff_eq, Set.compl_def]
    refine ⟨fun hinf => ?_, fun ⟨b, hb⟩ hfin => ?_⟩
    · exact finite_sdiff_iff_exists_forall_ge.1
        (hfin_inter.1 ((hG.finite_inter_or_finite_diff i).resolve_right hinf))
    · have hinter := hfin_inter.2 (finite_sdiff_iff_exists_forall_ge.2 ⟨b, hb⟩)
      have hsub : G ⊆ (G ∩ {s | Nat.pair i s ∈ R}) ∪ (G \ {s | Nat.pair i s ∈ R}) :=
        fun s hs => by by_cases Nat.pair i s ∈ R <;> simp [hs]
      exact hG.infinite ((hinter.union hfin).subset hsub)
  have hle : IsSigma (G.join R) 0 fun q : (ℕ × ℕ) × ℕ => q.1.2 ≤ q.2 :=
    isSigma_zero_iff.2 ⟨_, Primrec.nat_le.decide.computableIn.comp
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).computableIn, fun _ => decide_eq_true_iff⟩
  have hinG : IsSigma (G.join R) 0 fun q : (ℕ × ℕ) × ℕ => q.2 ∈ G :=
    (isSigma_zero_mem_iff_turingReducible.2 Set.turingReducible_join_left).preimage
      ComputableIn.snd
  have hinR : IsSigma (G.join R) 0 fun q : (ℕ × ℕ) × ℕ => Nat.pair q.1.1 q.2 ∈ R :=
    (isSigma_zero_mem_iff_turingReducible.2 Set.turingReducible_join_right).preimage
      (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).computableIn
  have hsig : IsSigma (G.join R) 2 (· ∈ D) :=
    isSigma_succ_iff.2 ⟨fun p => ∀ s, p.2 ≤ s → s ∈ G → Nat.pair p.1 s ∈ R,
      isPi_succ_iff.2 ⟨fun q => q.1.2 ≤ q.2 ∧ q.2 ∈ G → Nat.pair q.1.1 q.2 ∈ R,
        IsSigma.imp (isPi_zero_iff.2 (hle.and hinG)) hinR,
        fun _ => forall_congr' fun _ => by simp [and_imp]⟩,
      fun _ => finite_sdiff_iff_exists_forall_ge⟩
  have hpi : IsPi (G.join R) 2 (· ∈ D) :=
    isSigma_not_iff.1 <| isSigma_succ_iff.2
      ⟨fun p => ∀ s, p.2 ≤ s → s ∈ G → Nat.pair p.1 s ∉ R,
        isPi_succ_iff.2 ⟨fun q => q.1.2 ≤ q.2 ∧ q.2 ∈ G → Nat.pair q.1.1 q.2 ∉ R,
          IsSigma.imp (isPi_zero_iff.2 (hle.and hinG)) (isSigma_not_iff.2 (isPi_zero_iff.2 hinR)),
          fun _ => forall_congr' fun _ => by simp [and_imp]⟩, hnot_iff⟩
  exact isDelta_two_mem_iff_turingReducible_jump.1 (isDelta_iff.2 ⟨hsig, hpi⟩)

/-- The Jockusch–Stephan `COH` instance relative to `A`: column `e` at stage `s` holds when the
`s`-step simulation of `e` on itself against `A.jumpApproximation s` halts with output `0`. -/
private noncomputable def jumpDiagInst (A : Set ℕ) : Set ℕ :=
  {p | ∃ d : Code.Halt,
    Code.evaln (fun z => some (A.jumpApproximation p.unpair.2 z))
      p.unpair.2 (Code.ofNatCode p.unpair.1) p.unpair.1 = some d ∧ d.output = 0}

private theorem turingReducible_jumpDiagInst (A : Set ℕ) :
    TuringReducible (jumpDiagInst A).oracle A.oracle := by
  have hargs : ComputableIn {A.oracle} fun p : ℕ =>
      (p.unpair.2, p.unpair.2, Code.ofNatCode p.unpair.1, p.unpair.1) :=
    (Primrec.snd.comp Primrec.unpair).computableIn.pair
      ((Primrec.snd.comp Primrec.unpair).computableIn.pair
        (((Code.ofNatCode_eq ▸ Primrec.ofNat Code).comp
          (Primrec.fst.comp Primrec.unpair)).computableIn.pair
          (Primrec.fst.comp Primrec.unpair).computableIn))
  have hr := (Code.computableIn_evaln A.computableIn₂_jumpApproximation).comp hargs
  have hdec : Primrec fun o : Option Code.Halt =>
      (o.map fun d => decide (d.output = 0)).getD false :=
    Primrec.option_getD.comp
      (Primrec.option_map Primrec.id
        (Primrec.eq.decide.comp (Code.Halt.primrec_output.comp Primrec.snd)
          (Primrec.const 0)).to₂) (Primrec.const false)
  refine isSigma_zero_mem_iff_turingReducible.1 (isSigma_zero_iff.2 ⟨_, hdec.computableIn.comp hr,
    fun p => ?_⟩)
  cases h : Code.evaln (fun z => some (A.jumpApproximation p.unpair.2 z))
      p.unpair.2 (Code.ofNatCode p.unpair.1) p.unpair.1 <;> simp [jumpDiagInst, h]

private theorem jumpDiagInst_eventually_of_mem_eval {A : Set ℕ} {c : Code} {y : ℕ}
    (hy : y ∈ Code.eval A.jump.oracle c c.encodeCode) :
    ∀ᶠ s in Filter.atTop, (Nat.pair c.encodeCode s ∈ jumpDiagInst A ↔ y = 0) := by
  have hσ : TauCeti.Approximation.Converges (fun s z => some (A.jumpApproximation s z))
      (Code.setAnswers A.jump) :=
    TauCeti.Approximation.converges_iff_eventually.2 fun z =>
      (TauCeti.Approximation.converges_iff_eventually.1 A.converges_jumpApproximation z).mono
        fun _ hs => by simp [Code.setAnswers_apply, hs]
  obtain ⟨d, hd, he⟩ := Code.exists_eventually_evaln_eq_some_of_mem_eval
    (t := fun s => s) (by simp) hσ Filter.tendsto_id hy
  exact he.mono fun s hs => by
    simp [jumpDiagInst, Nat.unpair_pair, Code.ofNatCode_encodeCode, hs, hd]

/-- **Jockusch–Stephan diagonalization for `COH`.** Relative to any set `A`, there is an
`A`-computable instance `R` of `COH` such that for every cohesive solution `G`, `(G ⊕ A)'`
computes a 2-valued diagonally non-computable function relative to `A'`. -/
theorem exists_turingReducible_coh_forall_isCohesive_eval_ne (A : Set ℕ) :
    ∃ R : Set ℕ, TuringReducible R.oracle A.oracle ∧
      ∀ G ∈ Problem.coh.solutions R, ∃ D : Set ℕ,
        TuringReducible D.oracle (G.join A).jump.oracle ∧
        ∀ c : Code, Code.eval A.jump.oracle c c.encodeCode ≠
          Part.some (D.indicator 1 c.encodeCode) := by
  refine ⟨jumpDiagInst A, turingReducible_jumpDiagInst A, fun G hG => ?_⟩
  have hcoh := Problem.mem_solutions_coh.1 hG
  let D : Set ℕ := {i | (G \ {s | Nat.pair i s ∈ jumpDiagInst A}).Finite}
  have hDred : TuringReducible D.oracle (G.join A).jump.oracle :=
    (turingReducible_setOf_finite_sdiff_jump_join hcoh).trans
      (Set.turingReducible_jump_jump
        (Set.join_turingReducible Set.turingReducible_join_left
          ((turingReducible_jumpDiagInst A).trans Set.turingReducible_join_right)))
  refine ⟨D, hDred, fun c hc => ?_⟩
  by_cases hmem : c.encodeCode ∈ D
  · have hy : (1 : ℕ) ∈ Code.eval A.jump.oracle c c.encodeCode := by
      rw [hc]; simp [hmem]
    obtain ⟨b, hb⟩ := Filter.eventually_atTop.1 (jumpDiagInst_eventually_of_mem_eval hy)
    have hinter : (G ∩ {s | Nat.pair c.encodeCode s ∈ jumpDiagInst A}).Finite :=
      (Set.finite_Iio b).subset fun s ⟨_, hsR⟩ => by
        by_contra hlt
        exact absurd ((hb s (Nat.le_of_not_lt hlt)).1 hsR) one_ne_zero
    have hsub : G ⊆ (G ∩ {s | Nat.pair c.encodeCode s ∈ jumpDiagInst A}) ∪
        (G \ {s | Nat.pair c.encodeCode s ∈ jumpDiagInst A}) :=
      fun s hs => by by_cases Nat.pair c.encodeCode s ∈ jumpDiagInst A <;> simp [hs]
    exact hcoh.infinite ((hinter.union hmem).subset hsub)
  · have hy : (0 : ℕ) ∈ Code.eval A.jump.oracle c c.encodeCode := by
      rw [hc]; simp [hmem]
    obtain ⟨b, hb⟩ := Filter.eventually_atTop.1 (jumpDiagInst_eventually_of_mem_eval hy)
    exact hmem <| (Set.finite_Iio b).subset fun s ⟨_, hsR⟩ => by
      by_contra hlt
      exact hsR ((hb s (Nat.le_of_not_lt hlt)).2 rfl)

/-- Relative to any set `A`, there is an `A`-computable instance `R` of `COH` with no solution
`G` low over `A`. -/
theorem exists_turingReducible_coh_not_jump_turingReducible (A : Set ℕ) :
    ∃ R : Set ℕ, TuringReducible R.oracle A.oracle ∧
      ∀ G ∈ Problem.coh.solutions R, ¬TuringReducible (G.join A).jump.oracle A.jump.oracle := by
  obtain ⟨R, hRA, hdiag⟩ := exists_turingReducible_coh_forall_isCohesive_eval_ne A
  refine ⟨R, hRA, fun G hG hlow => ?_⟩
  obtain ⟨D, hDred, hDne⟩ := hdiag G hG
  obtain ⟨c, hc⟩ := Code.turingReducible_iff_exists_code.1 (hDred.trans hlow)
  exact hDne c (by simpa [Set.oracle_apply] using congrFun hc c.encodeCode)

/-- Cohesiveness does not admit low solutions. -/
theorem Problem.coh_not_admitsLowSolutions : ¬Problem.coh.AdmitsLowSolutions := by
  intro hlow
  obtain ⟨R, hR, hno⟩ := exists_turingReducible_coh_not_jump_turingReducible ∅
  obtain ⟨G, hG, hGlow⟩ := Problem.admitsLowSolutions_iff.1 hlow ∅ R (by simp) hR
  exact hno G hG hGlow

/-- Cohesiveness does not admit computable solutions. -/
theorem Problem.coh_not_admitsComputableSolutions : ¬Problem.coh.AdmitsComputableSolutions :=
  fun h => Problem.coh_not_admitsLowSolutions h.admitsLowSolutions

/-- Cohesiveness is not `ω`-model reducible to weak König's lemma: every low Scott set satisfies
`WKL` and fails `COH` (Dzhafarov–Mummert, Corollary 8.4.14). -/
theorem coh_not_omegaModelReducible_wkl : ¬Problem.coh ≤_ω Problem.wkl := by
  intro hred
  obtain ⟨S, hS, hlow⟩ := exists_low_scottSet
  have hmodWKL : ModelsProblem S Problem.wkl := by
    rw [modelsProblem_iff]
    intro X hX hXS
    obtain ⟨T, hT, rfl⟩ := Problem.mem_instances_wkl.1 hX
    obtain ⟨f, hf, hfS⟩ := hS.has_path hT hXS
    exact ⟨pathSet f, Problem.pathSet_mem_solutions_wkl.2 ⟨hT, hf⟩, hfS⟩
  have hmodCOH := omegaModelReducible_iff.1 hred S hS.toIsTuringIdeal hmodWKL
  obtain ⟨R, hR, hno⟩ := exists_turingReducible_coh_not_jump_turingReducible ∅
  obtain ⟨G, hG, hGS⟩ := modelsProblem_iff.1 hmodCOH R (by simp)
    (hS.mem_of_turingReducible hS.empty_mem hR)
  have hGlow : TuringReducible (G.join ∅).jump.oracle (∅ : Set ℕ).jump.oracle :=
    (Set.turingReducible_jump_jump
      (Set.join_turingReducible (TuringReducible.refl _) (Set.empty_turingReducible _))).trans
      (Set.low_iff_jump_turingReducible.1 (hlow G hGS))
  exact hno G hG hGlow

/-- Cohesiveness is not computably reducible to weak König's lemma (Dzhafarov–Mummert,
Corollary 4.5.6). -/
theorem coh_not_computableReducible_wkl : ¬Problem.coh ≤_c Problem.wkl :=
  fun h => coh_not_omegaModelReducible_wkl h.omegaModelReducible

end NonLowness

end TauCeti.ReverseMathematics
