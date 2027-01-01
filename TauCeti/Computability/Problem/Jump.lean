/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Problem.Reducibility
public import TauCeti.SecondOrderArithmetic.OmegaModels.JumpIdeal
import Mathlib.Data.List.GetD
import TauCeti.Computability.Approximation.Jump
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.SingleOracle.Combinators
import TauCeti.Computability.SingleOracle.Staged.Search
import TauCeti.SecondOrderArithmetic.OmegaModels.KleeneTree

/-!
# König's lemma and the Turing jump across reducibilities

This file compares König's lemma `Problem.kl` and the Turing jump `Problem.tj` under strong
Weihrauch, computable, and `ω`-model reducibilities:

* **Uniform jump coding (`tj_strongWeihrauchReducible_kl`):** `Problem.tj ≤_sW Problem.kl`. From
  any set `A`, a single program uniformly computes the encoded witness-code tree
  `witnessCodeTree` of the bounded diagonal-halting approximation `A.jumpApproximation`. From the
  graph of its unique path `witnessCode`, a second uniform program negates the test `⟨i, 0⟩ ∈ Y`
  to recover `A'`.
* **`ω`-model equivalence (`kl_omegaModelEquivalent_tj`):** `Problem.kl ≡_ω Problem.tj`. Both
  problems characterize jump ideals among Turing ideals (`isJumpIdeal_iff_modelsProblem_kl` and
  `isJumpIdeal_iff_modelsProblem_tj`).
* **Non-reducibility (`kl_not_computableReducible_tj`):** `¬ (Problem.kl ≤_c Problem.tj)`. For
  every oracle `A`, lifting an infinite `A'`-computable binary tree `B` with no `A'`-computable
  infinite path along `witnessCodeTree` yields an `A`-computable infinite finitely branching tree
  whose every path computes a branch of `B`, and therefore is not computable in `A'`. Setting
  `A = ∅` refutes `Problem.kl ≤_c Problem.tj`.

## Main results

* `TauCeti.ReverseMathematics.tj_strongWeihrauchReducible_kl`: `Problem.tj ≤_sW Problem.kl`.
* `TauCeti.ReverseMathematics.kl_omegaModelReducible_tj`: `Problem.kl ≤_ω Problem.tj`.
* `TauCeti.ReverseMathematics.kl_omegaModelEquivalent_tj`: `Problem.kl ≡_ω Problem.tj`.
* `TauCeti.ReverseMathematics.Problem.exists_mem_instances_kl_forall_not_turingReducible_jump`:
  relative to every set `A`, there is an `A`-computable `KL` instance with no `A'`-computable
  solution.
* `TauCeti.ReverseMathematics.kl_not_computableReducible_tj`: `¬ (Problem.kl ≤_c Problem.tj)`.

## References

* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, Proposition 3.6.10 and Sections 4.2,
  4.4, and 4.6 (correcting Proposition 4.2.9).
* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, Lemma III.7.2.
-/

public section

open TauCeti.Oracle.Single TauCeti.SecondOrderArithmetic TauCeti.ArithmeticalHierarchy

namespace TauCeti.ReverseMathematics

/-! ### Uniform jump matrix and `Problem.tj ≤_sW Problem.kl` -/

private noncomputable def jumpBoolMatrix (A : Set ℕ) : ℕ × ℕ → Bool :=
  fun p => decide (A.jumpApproximation p.2 p.1 = 1)

private theorem mem_jump_iff_exists_jumpBoolMatrix (A : Set ℕ) (i : ℕ) :
    i ∈ A.jump ↔ ∃ s, jumpBoolMatrix A (i, s) = true := by
  simp only [jumpBoolMatrix, decide_eq_true_eq, Set.jumpApproximation_eq_one_iff,
    Set.mem_jump, Part.dom_iff_mem]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨k, d, hd, -⟩ :=
      Code.exists_evaln_eq_some_of_mem_eval (σ := Code.setAnswers A) (by simp) hy
    exact ⟨k, by simp [hd]⟩
  · rintro ⟨s, hs⟩
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨d.output, Code.evaln_sound hd (by simp)⟩

private theorem witnessCode_eq_zero_iff_notMem_jump {A : Set ℕ} {b : ℕ × ℕ → Bool}
    (hb : ∀ i, i ∈ A.jump ↔ ∃ s, b (i, s) = true) (i : ℕ) :
    witnessCode b i = 0 ↔ i ∉ A.jump := by
  rw [witnessCode_eq_zero_iff, hb i]
  simp

private theorem computableIn_jumpBoolMatrix (A : Set ℕ) :
    ComputableIn {A.oracle} (jumpBoolMatrix A) := by
  have h := A.computableIn₂_jumpApproximation.comp (ComputableIn.snd.pair ComputableIn.fst)
  exact (Primrec.beq.computableIn.comp (h.pair (ComputableIn.const 1))).of_eq fun p =>
    congrArg Part.some (Bool.eq_iff_iff.2 (by simp [jumpBoolMatrix]))

private def witnessTreeTest (l σ : List ℕ) : Bool :=
  (List.range σ.length).all fun i =>
    let v := σ.getD i 0
    if v == 0 then
      (List.range σ.length).all fun s =>
        !(Code.evaln (fun z => l[z]?) s (Denumerable.ofNat Code i) i).isSome
    else
      (Code.evaln (fun z => l[z]?) (v - 1) (Denumerable.ofNat Code i) i).isSome &&
      (List.range (v - 1)).all fun t =>
        !(Code.evaln (fun z => l[z]?) t (Denumerable.ofNat Code i) i).isSome

private theorem primrec₂_witnessTreeTest : Primrec₂ witnessTreeTest := by
  let evalHalts : (List ℕ × List ℕ) × ℕ × ℕ → Bool := fun q =>
    (Code.evaln (fun z => q.1.1[z]?) q.2.2 (Denumerable.ofNat Code q.2.1) q.2.1).isSome
  have heval : Primrec evalHalts :=
    Primrec.option_isSome.comp <|
      Code.primrec_evaln_list.comp <|
        (Primrec.fst.comp Primrec.fst).pair <|
          (Primrec.snd.comp Primrec.snd).pair <|
            ((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.snd)).pair
              (Primrec.fst.comp Primrec.snd)
  have hlen : Primrec fun p : List ℕ × List ℕ => p.2.length :=
    Primrec.list_length.comp Primrec.snd
  have hv : Primrec fun q : (List ℕ × List ℕ) × ℕ => q.1.2.getD q.2 0 :=
    (Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hzero : Primrec fun q : (List ℕ × List ℕ) × ℕ =>
      (List.range q.1.2.length).all fun s => !evalHalts (q.1, q.2, s) :=
    Primrec.list_all (Primrec.list_range.comp (hlen.comp Primrec.fst)) <|
      (Primrec.not.comp <| heval.comp <|
        (Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)).to₂
  have hpos1 : Primrec fun q : (List ℕ × List ℕ) × ℕ =>
      evalHalts (q.1, q.2, q.1.2.getD q.2 0 - 1) :=
    heval.comp <| Primrec.fst.pair (Primrec.snd.pair (Primrec.pred.comp hv))
  have hpos2 : Primrec fun q : (List ℕ × List ℕ) × ℕ =>
      (List.range (q.1.2.getD q.2 0 - 1)).all fun t => !evalHalts (q.1, q.2, t) :=
    Primrec.list_all (Primrec.list_range.comp (Primrec.pred.comp hv)) <|
      (Primrec.not.comp <| heval.comp <|
        (Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)).to₂
  have hcoord : Primrec₂ fun (p : List ℕ × List ℕ) (i : ℕ) =>
      if p.2.getD i 0 == 0 then
        (List.range p.2.length).all fun s => !evalHalts (p, i, s)
      else
        evalHalts (p, i, p.2.getD i 0 - 1) &&
          (List.range (p.2.getD i 0 - 1)).all fun t => !evalHalts (p, i, t) :=
    (Primrec.cond (Primrec.beq.comp hv (Primrec.const 0))
      hzero (Primrec.and.comp hpos1 hpos2)).to₂.of_eq fun _ _ => by
      simp [Bool.cond_eq_ite]
  exact (Primrec.list_all (Primrec.list_range.comp hlen) hcoord).to₂.of_eq fun _ _ => by
    simp [witnessTreeTest, evalHalts]

private theorem evaln_range_map_indicator_eq (A : Set ℕ) {k s : ℕ} (hsk : s ≤ k)
    (c : Code) (n : ℕ) :
    Code.evaln (fun z => ((List.range k).map (A.indicator 1))[z]?) s c n =
      Code.evaln (Code.setAnswers A) s c n :=
  Code.evaln_eq_of_eqOn fun z hz => by
    have hzk : z < k := (Set.mem_Iio.1 hz).trans_le hsk
    simp [hzk, Code.setAnswers_apply]

private theorem getD_le_sum (σ : List ℕ) {i : ℕ} (hi : i < σ.length) : σ.getD i 0 ≤ σ.sum := by
  rw [List.getD_eq_getElem σ 0 hi]
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.getElem_mem hi)

private theorem witnessTreeTest_eq_true_iff (A : Set ℕ) (σ : List ℕ) :
    witnessTreeTest ((List.range (σ.length + σ.sum)).map (A.indicator 1)) σ = true ↔
      σ ∈ witnessCodeTree (jumpBoolMatrix A) := by
  rw [witnessTreeTest, mem_witnessCodeTree_iff]
  simp only [List.all_eq_true, List.mem_range]
  refine forall₂_congr fun i hi => ?_
  have hvle : σ.getD i 0 ≤ σ.sum := getD_le_sum σ hi
  have hrun (s : ℕ) (hs : s ≤ σ.length + σ.sum) :
      (Code.evaln (fun z => ((List.range (σ.length + σ.sum)).map (A.indicator 1))[z]?)
        s (Denumerable.ofNat Code i) i).isSome = true ↔
      jumpBoolMatrix A (i, s) = true := by
    rw [evaln_range_map_indicator_eq A hs]
    simp [jumpBoolMatrix, Set.jumpApproximation_eq_one_iff]
  cases hv : σ.getD i 0 with
  | zero =>
    simp only [beq_self_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, true_and]
    constructor
    · intro h
      refine Or.inr fun s hs ht => h s hs ((hrun s (by omega)).2 ht)
    · rintro (h0 | h) s hs ht
      · exact Bool.noConfusion
          ((witnessCode_eq_zero_iff.1 h0.symm s).symm.trans ((hrun s (by omega)).1 ht))
      · exact h s hs ((hrun s (by omega)).1 ht)
  | succ v =>
    have : v < σ.sum := by omega
    simp only [Nat.add_one_ne_zero, beq_iff_eq, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
      List.mem_range, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.add_sub_cancel,
      false_and, or_false]
    rw [eq_comm (a := v + 1), witnessCode_eq_add_one_iff]
    refine and_congr (hrun v (by omega)) (forall₂_congr fun t ht => ?_)
    rw [Bool.eq_false_iff]
    exact not_congr (hrun t (by omega))

private theorem exists_code_computesCharFun_witnessCodeTree_jump :
    ∃ Φ : Code, ∀ A : Set ℕ,
      ComputesCharFun A.oracle Φ (encodeNatTree (witnessCodeTree (jumpBoolMatrix A))) := by
  let b : ℕ → ℕ := fun n => (Encodable.decode₂ (List ℕ) n).elim 0 fun σ => σ.length + σ.sum
  let g : ℕ → List ℕ → ℕ := fun n l =>
    ((Encodable.decode₂ (List ℕ) n).elim false fun σ => witnessTreeTest l σ).toNat
  have hb : Primrec b :=
    (Primrec.option_casesOn Primrec.decode₂ (Primrec.const 0)
      (Primrec.nat_add.comp (Primrec.list_length.comp Primrec.snd)
        (Primrec.list_sum Primrec.snd)).to₂).of_eq fun n => by
      cases hd : Encodable.decode₂ (List ℕ) n <;> simp [b, hd]
  have hg : Primrec₂ g :=
    (Primrec.cond
      (Primrec.option_casesOn (Primrec.decode₂.comp Primrec.fst) (Primrec.const false)
        (primrec₂_witnessTreeTest.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂)
      (Primrec.const 1) (Primrec.const 0)).to₂.of_eq fun n l => by
      cases hd : Encodable.decode₂ (List ℕ) n <;> simp [g, hd]
      cases witnessTreeTest l _ <;> rfl
  obtain ⟨Φ, hΦ⟩ := Code.exists_code_answers_apply_bound hb.to_comp hg.to_comp
  refine ⟨Φ, fun A => computesCharFun_iff.2 (funext fun n => ?_)⟩
  classical
  have hΦn : Code.eval ((A.indicator 1 : ℕ → ℕ) : ℕ →. ℕ) Φ n =
      Part.some (g n ((List.range (b n)).map (A.indicator 1))) := by
    have := hΦ (A.indicator 1) n
    rwa [Encodable.encode_nat, Encodable.encode_nat] at this
  rw [Set.oracle_eq_indicator A, hΦn, Set.oracle_apply, Set.indicator_apply, Part.some_inj]
  cases hd : Encodable.decode₂ (List ℕ) n with
  | none =>
    have hnot : n ∉ encodeNatTree (witnessCodeTree (jumpBoolMatrix A)) := by
      rw [mem_encodeTree_iff]
      rintro ⟨σ, -, rfl⟩
      simp [Encodable.decode₂_encode] at hd
    simp [b, g, hd, hnot]
  | some σ =>
    have hσ : Encodable.encode σ = n := Encodable.decode₂_eq_some.1 hd
    have hmem : n ∈ encodeNatTree (witnessCodeTree (jumpBoolMatrix A)) ↔
        σ ∈ witnessCodeTree (jumpBoolMatrix A) := by
      rw [← hσ, encode_mem_encodeTree_iff]
    by_cases htest : σ ∈ witnessCodeTree (jumpBoolMatrix A)
    · simp [b, g, hd, hmem, htest, (witnessTreeTest_eq_true_iff A σ).2 htest]
    · have hf : witnessTreeTest ((List.range (σ.length + σ.sum)).map (A.indicator 1)) σ = false :=
        Bool.eq_false_iff.2 fun ht => htest ((witnessTreeTest_eq_true_iff A σ).1 ht)
      simp [b, g, hd, hmem, htest, hf]

private theorem exists_code_computesCharFun_jump_of_witnessCode :
    ∃ Ψ : Code, ∀ A : Set ℕ,
      ComputesCharFun (encodeNatPath (witnessCode (jumpBoolMatrix A))).oracle Ψ A.jump := by
  obtain ⟨c₀, hc₀⟩ := exists_code_computesCharFun_preimage
    (f := fun i => Nat.pair i 0) (Primrec₂.natPair.comp Primrec.id (Primrec.const 0)).to_comp
  refine ⟨Code.boolNot c₀, fun A => computesCharFun_iff.2 (funext fun i => ?_)⟩
  classical
  have hpre : ((fun i => Nat.pair i 0) ⁻¹' encodeNatPath (witnessCode (jumpBoolMatrix A))) =
      A.jumpᶜ := by
    ext j
    simp [witnessCode_eq_zero_iff_notMem_jump (mem_jump_iff_exists_jumpBoolMatrix A)]
  have hc : Encodable.encode (decide (i ∉ A.jump)) ∈
      Code.eval (encodeNatPath (witnessCode (jumpBoolMatrix A))).oracle c₀ i := by
    rw [computesCharFun_iff.1 (hc₀ _), hpre, Set.oracle_apply]
    by_cases hi : i ∈ A.jump <;> simp [hi]
  rw [Code.eval_boolNot _ _ _ _ hc, Set.oracle_apply, Part.some_inj]
  by_cases hi : i ∈ A.jump <;> simp [hi]

/-- The Turing jump is strongly Weihrauch reducible to König's lemma
(Dzhafarov–Mummert, Proposition 3.6.10; Simpson, Lemma III.7.2). -/
theorem tj_strongWeihrauchReducible_kl : Problem.tj ≤_sW Problem.kl := by
  obtain ⟨Φ, hΦ⟩ := exists_code_computesCharFun_witnessCodeTree_jump
  obtain ⟨Ψ, hΨ⟩ := exists_code_computesCharFun_jump_of_witnessCode
  refine strongWeihrauchReducible_iff.2 ⟨Φ, Ψ, fun A _ => ?_⟩
  refine ⟨encodeNatTree (witnessCodeTree (jumpBoolMatrix A)),
    Problem.encodeNatTree_mem_instances_kl.2
      ⟨isInfiniteTree_witnessCodeTree, isFinitelyBranching_witnessCodeTree⟩,
    hΦ A, fun Y hY => ?_⟩
  obtain ⟨T, -, -, hT, f, hf, rfl⟩ := Problem.mem_solutions_kl.1 hY
  obtain rfl := encodeTree_injective hT
  obtain rfl := isPath_witnessCodeTree_iff.1 hf
  exact ⟨A.jump, Problem.mem_solutions_tj.2 rfl, hΨ A⟩

/-! ### `ω`-model equivalence `Problem.kl ≡_ω Problem.tj` -/

/-- König's lemma is `ω`-model reducible to the Turing jump: in every jump ideal, `T''` computes
an infinite path through any finitely branching infinite tree `T`. -/
theorem kl_omegaModelReducible_tj : Problem.kl ≤_ω Problem.tj :=
  omegaModelReducible_iff.2 fun _ hS htj =>
    (modelsProblem_kl_iff_isJumpIdeal hS).2
      (isJumpIdeal_iff_modelsProblem_tj.2 ⟨hS, htj⟩)

/-- König's lemma and the Turing jump are `ω`-model equivalent. -/
theorem kl_omegaModelEquivalent_tj : Problem.kl ≡_ω Problem.tj :=
  ⟨kl_omegaModelReducible_tj,
   tj_strongWeihrauchReducible_kl.weihrauchReducible.computableReducible.omegaModelReducible⟩

/-! ### Non-reducibility `¬ (Problem.kl ≤_c Problem.tj)` -/

private def approxJumpAnswers (σ : List ℕ) (z : ℕ) : Option ℕ :=
  (σ.map fun x => if x.unpair.1 = 0 then 0 else 1)[z]?

private theorem approxJumpAnswers_eq_none_of_le (σ : List ℕ) {z : ℕ} (hz : σ.length ≤ z) :
    approxJumpAnswers σ z = none := by
  simp [approxJumpAnswers, hz]

private theorem approxJumpAnswers_append_eq {σ τ : List ℕ} {z : ℕ} (hz : z < σ.length) :
    approxJumpAnswers (σ ++ τ) z = approxJumpAnswers σ z := by
  simp [approxJumpAnswers, List.getElem?_append_left, hz]

private theorem approxJumpAnswers_initialSegment {A : Set ℕ} {b : ℕ × ℕ → Bool}
    (hb : ∀ i, i ∈ A.jump ↔ ∃ s, b (i, s) = true) {f : ℕ → ℕ}
    (hf : ∀ i, (f i).unpair.1 = witnessCode b i) (n z : ℕ) :
    approxJumpAnswers (Descriptive.Tree.initialSegment f n) z =
      ((List.range n).map (A.jump.indicator 1))[z]? := by
  classical
  have hmap : (Descriptive.Tree.initialSegment f n).map (fun x => if x.unpair.1 = 0 then 0 else 1) =
      (List.range n).map (A.jump.indicator 1) := by
    refine List.ext_getElem (by simp) fun i _ hi₂ => ?_
    have _ : i < n := by simpa using hi₂
    simp only [List.getElem_map, Descriptive.Tree.getElem_initialSegment, hf i,
      witnessCode_eq_zero_iff_notMem_jump hb, List.getElem_range, Set.indicator_apply]
    by_cases hi : i ∈ A.jump <;> simp [hi]
  rw [approxJumpAnswers, hmap]

private def liftedTree (b : ℕ × ℕ → Bool) (e : Code) : Set (List ℕ) :=
  {σ | σ.map (fun x => x.unpair.1) ∈ witnessCodeTree b ∧
    (∀ x ∈ σ, x.unpair.2 < 2) ∧
    ∀ m ≤ σ.length,
      match Code.evaln (approxJumpAnswers σ) σ.length e
          (Encodable.encode ((σ.take m).map fun x => decide (x.unpair.2 ≠ 0))) with
      | some d => d.output ≠ 0
      | none => True}

private theorem isTree_liftedTree (b : ℕ × ℕ → Bool) (e : Code) : IsTree (liftedTree b e) := by
  refine isTree_iff.2 fun σ a ⟨hw, hbit, heval⟩ => ⟨?_, ?_, ?_⟩
  · exact isTree_iff.1 isTree_witnessCodeTree (by simpa [List.map_append] using hw)
  · exact fun x hx => hbit x (List.mem_append_left [a] hx)
  · intro m hm
    cases hrun : Code.evaln (approxJumpAnswers σ) σ.length e
        (Encodable.encode ((σ.take m).map fun x => decide (x.unpair.2 ≠ 0))) with
    | none => trivial
    | some d =>
      have huse : d.use ≤ σ.length :=
        Code.evaln_use_le_of_forall_eq_none (fun z hz => approxJumpAnswers_eq_none_of_le σ hz) hrun
      have hrun' : Code.evaln (approxJumpAnswers (σ ++ [a])) (σ ++ [a]).length e
          (Encodable.encode (((σ ++ [a]).take m).map fun x => decide (x.unpair.2 ≠ 0))) =
          some d := by
        rw [List.take_append_of_le_length hm]
        exact Code.evaln_mono (by simp) <|
          Code.evaln_eq_some_of_eqOn hrun fun z hz =>
            (approxJumpAnswers_append_eq ((Set.mem_Iio.1 hz).trans_le huse)).symm
      have hspec := heval m (by simp; omega)
      rw [hrun'] at hspec
      exact hspec

private theorem isFinitelyBranching_liftedTree (b : ℕ × ℕ → Bool) (e : Code) :
    IsFinitelyBranching (liftedTree b e) := by
  refine isFinitelyBranching_iff.2 fun σ hσ => ?_
  have hfin₁ := isFinitelyBranching_iff.1 isFinitelyBranching_witnessCodeTree _ hσ.1
  have hfin₂ : ({u : ℕ | u < 2} : Set ℕ).Finite := Set.finite_lt_nat 2
  have hunpair_inj : Function.Injective Nat.unpair :=
    Function.LeftInverse.injective (g := fun p : ℕ × ℕ => Nat.pair p.1 p.2) Nat.pair_unpair
  refine ((hfin₁.prod hfin₂).preimage hunpair_inj.injOn).subset ?_
  rintro a ⟨hw, hbit, -⟩
  exact ⟨by simpa [List.map_append] using hw, hbit a (by simp)⟩

private theorem isSigma_zero_liftedTree_eval (A : Set ℕ) (e : Code) :
    IsSigma A 0 (fun q : List ℕ × ℕ =>
      match Code.evaln (approxJumpAnswers q.1) q.1.length e
          (Encodable.encode ((q.1.take q.2).map fun x => decide (x.unpair.2 ≠ 0))) with
      | some d => d.output ≠ 0
      | none => True) := by
  have hmapAns : Primrec fun σ : List ℕ => σ.map fun x => if x.unpair.1 = 0 then 0 else 1 :=
    Primrec.list_map Primrec.id
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
        (Primrec.const 0)) (Primrec.const 0) (Primrec.const 1)).to₂
  have harg : Primrec fun q : List ℕ × ℕ =>
      Encodable.encode ((q.1.take q.2).map fun x => decide (x.unpair.2 ≠ 0)) :=
    Primrec.encode.comp <| Primrec.list_map (Primrec.list_take.comp Primrec.snd Primrec.fst) <|
      (Primrec.not.comp (Primrec.beq.comp
        (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)) (Primrec.const 0))).to₂
  have hev := Code.primrec_evaln_list.comp <|
    (hmapAns.comp Primrec.fst).pair <|
      (Primrec.list_length.comp Primrec.fst).pair <| (Primrec.const e).pair harg
  have hstep : Primrec fun q : List ℕ × ℕ =>
      match Code.evaln (approxJumpAnswers q.1) q.1.length e
          (Encodable.encode ((q.1.take q.2).map fun x => decide (x.unpair.2 ≠ 0))) with
      | some d => decide (d.output ≠ 0)
      | none => true :=
    (Primrec.option_casesOn hev (Primrec.const true)
      (Primrec.not.comp (Primrec.beq.comp (Code.Halt.primrec_output.comp Primrec.snd)
        (Primrec.const 0))).to₂).of_eq fun q => by
      have heq : Option.rec (motive := fun _ => Bool) true (fun val => !val.output == 0)
          (Code.evaln (approxJumpAnswers q.1) q.1.length e
            (Encodable.encode ((q.1.take q.2).map fun x => decide (x.unpair.2 ≠ 0)))) =
          (match Code.evaln (approxJumpAnswers q.1) q.1.length e
            (Encodable.encode ((q.1.take q.2).map fun x => decide (x.unpair.2 ≠ 0))) with
          | some d => decide (d.output ≠ 0)
          | none => true) := by
        cases Code.evaln (approxJumpAnswers q.1) q.1.length e
          (Encodable.encode ((q.1.take q.2).map fun x => decide (x.unpair.2 ≠ 0))) with
        | none => rfl
        | some d => exact congrArg Bool.not (Bool.eq_iff_iff.2 (by simp))
      exact heq
  exact isSigma_zero_iff.2 ⟨_, hstep.computableIn, fun q => by
    cases Code.evaln (approxJumpAnswers q.1) q.1.length e
      (Encodable.encode ((q.1.take q.2).map fun x => decide (x.unpair.2 ≠ 0))) <;> simp⟩

private theorem turingReducible_encodeNatTree_liftedTree {A : Set ℕ} {b : ℕ × ℕ → Bool}
    (hb : ComputableIn {A.oracle} b) (e : Code) :
    TuringReducible (encodeNatTree (liftedTree b e)).oracle A.oracle := by
  have hwit : IsSigma A 0 (fun σ : List ℕ => σ.map (fun x => x.unpair.1) ∈ witnessCodeTree b) :=
    (turingReducible_encodeTree_iff.1 (turingReducible_encodeNatTree_witnessCodeTree hb)).preimage
      (Primrec.list_map Primrec.id
        (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).to₂).computableIn
  have hbitPred : PrimrecPred (fun σ : List ℕ => ∀ x ∈ σ, x.unpair.2 < 2) :=
    (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const 2)).forall_mem_list
  have hbit : IsSigma A 0 (fun σ : List ℕ => ∀ x ∈ σ, x.unpair.2 < 2) :=
    (isSigma_zero_empty_iff_computablePred.2 hbitPred.computablePred).of_empty
  exact turingReducible_encodeTree_iff.2
    (hwit.and (hbit.and ((isSigma_zero_liftedTree_eval A e).forall_le
      Primrec.list_length.computableIn)))

private theorem map_take_initialSegment_snd (f : ℕ → ℕ) {m n : ℕ} (hm : m ≤ n) :
    ((Descriptive.Tree.initialSegment f n).take m).map (fun x => decide (x.unpair.2 ≠ 0)) =
      Descriptive.Tree.initialSegment (fun i => decide ((f i).unpair.2 ≠ 0)) m := by
  refine List.ext_getElem (by simp; omega) fun i _ _ => ?_
  simp [Descriptive.Tree.getElem_initialSegment]

private theorem isInfiniteTree_liftedTree {A : Set ℕ} {b : ℕ × ℕ → Bool}
    (hb : ∀ i, i ∈ A.jump ↔ ∃ s, b (i, s) = true) {B : Set (List Bool)}
    (hB : IsInfiniteBinaryTree B) {e : Code}
    (he : Code.eval A.jump.oracle e = (encodeTree B).oracle) :
    IsInfiniteTree (liftedTree b e) := by
  classical
  obtain ⟨g, hg⟩ := hB.exists_isPath_of_finite
  let h : ℕ → ℕ := fun i => Nat.pair (witnessCode b i) (g i).toNat
  have hh : IsNatPath h (liftedTree b e) := isPath_iff.2 fun n => by
    refine ⟨?_, ?_, ?_⟩
    · rw [← Descriptive.Tree.initialSegment_comp]
      simpa [Function.comp_def, h] using (isPath_witnessCode (b := b)).mem n
    · intro x hx
      obtain ⟨i, -, rfl⟩ := List.mem_ofFn.1
        (by simpa [Descriptive.Tree.initialSegment_def] using hx)
      have hb2 : (g i).toNat < 2 := by cases g i <;> decide
      simpa [h] using hb2
    · intro m hm
      simp only [Descriptive.Tree.length_initialSegment] at hm ⊢
      cases hrun : Code.evaln (approxJumpAnswers (Descriptive.Tree.initialSegment h n)) n e
          (Encodable.encode (((Descriptive.Tree.initialSegment h n).take m).map
            fun x => decide (x.unpair.2 ≠ 0))) with
      | none => trivial
      | some d =>
        have huse : d.use ≤ n :=
          Code.evaln_use_le_of_forall_eq_none
            (fun z hz => approxJumpAnswers_eq_none_of_le _ (by simpa using hz)) hrun
        have hsound : d.output ∈ Code.eval A.jump.oracle e
            (Encodable.encode (((Descriptive.Tree.initialSegment h n).take m).map
              fun x => decide (x.unpair.2 ≠ 0))) :=
          Code.evaln_sound hrun fun z hz y hy => by
            have hzn : z < n := hz.trans_le huse
            rw [approxJumpAnswers_initialSegment hb (fun i => by simp [h]) n z] at hy
            simp only [List.getElem?_map, List.getElem?_range hzn, Option.map_some,
              Option.some.injEq] at hy
            rw [Set.oracle_apply, Part.mem_some_iff, ← hy]
        have hword : ((Descriptive.Tree.initialSegment h n).take m).map
            (fun x => decide (x.unpair.2 ≠ 0)) = Descriptive.Tree.initialSegment g m := by
          rw [map_take_initialSegment_snd h hm]
          have hg' : (fun i => decide ((h i).unpair.2 ≠ 0)) = g := funext fun i => by
            cases hi : g i <;> simp [h, hi]
          rw [hg']
        rw [hword, he, Set.oracle_apply, Part.mem_some_iff] at hsound
        have hmem : Encodable.encode (Descriptive.Tree.initialSegment g m) ∈ encodeTree B :=
          encode_mem_encodeTree_iff.2 (hg.mem m)
        simp [hsound, hmem]
  exact isInfiniteTree_iff.2 ⟨isTree_liftedTree b e, hh.infinite⟩

private theorem isPath_snd_of_isPath_liftedTree {A : Set ℕ} {b : ℕ × ℕ → Bool}
    (hb : ∀ i, i ∈ A.jump ↔ ∃ s, b (i, s) = true) {B : Set (List Bool)} {e : Code}
    (he : Code.eval A.jump.oracle e = (encodeTree B).oracle) {f : ℕ → ℕ}
    (hf : IsNatPath f (liftedTree b e)) :
    IsPath (fun i => decide ((f i).unpair.2 ≠ 0)) B := by
  classical
  have hfst : (fun i => (f i).unpair.1) = witnessCode b :=
    isPath_witnessCodeTree_iff.1 <| isPath_iff.2 fun n => by
      have h1 := (hf.mem n).1
      rwa [← Descriptive.Tree.initialSegment_comp] at h1
  refine isPath_iff.2 fun m => ?_
  let w := Descriptive.Tree.initialSegment (fun i => decide ((f i).unpair.2 ≠ 0)) m
  have hev : (encodeTree B).indicator 1 (Encodable.encode w) ∈
      Code.eval ((A.jump.indicator 1 : ℕ → ℕ) : ℕ →. ℕ) e (Encodable.encode w) := by
    rw [← Set.oracle_eq_indicator, he, Set.oracle_apply, Part.mem_some_iff]
  obtain ⟨k, d, hk, hd⟩ := Code.mem_eval_iff_exists_evaln_range_map.1 hev
  let n := max m k
  have hrun : Code.evaln (approxJumpAnswers (Descriptive.Tree.initialSegment f n)) n e
      (Encodable.encode w) = some d := by
    refine Code.evaln_mono (le_max_right m k) <|
      Code.evaln_eq_some_of_eqOn hk fun z hz => ?_
    have hzk : z < k := (Set.mem_Iio.1 hz).trans_le (Code.evaln_use_le hk)
    have hzn : z < n := hzk.trans_le (le_max_right m k)
    rw [approxJumpAnswers_initialSegment hb (fun i => congrFun hfst i) n z]
    simp [hzk, hzn]
  have hword : ((Descriptive.Tree.initialSegment f n).take m).map
      (fun x => decide (x.unpair.2 ≠ 0)) = w :=
    map_take_initialSegment_snd f (le_max_left m k)
  have hspec := (hf.mem n).2.2 m (by simp [n])
  simp only [Descriptive.Tree.length_initialSegment] at hspec
  rw [hword, hrun] at hspec
  dsimp only at hspec
  rw [hd] at hspec
  by_contra hnot
  have hnot' : Encodable.encode w ∉ encodeTree B := fun h => hnot (encode_mem_encodeTree_iff.1 h)
  simp [hnot'] at hspec

namespace Problem

/-- Relative to every set `A`, there is an `A`-computable instance of `Problem.kl` none of whose
solutions is computable in `A'`. -/
theorem exists_mem_instances_kl_forall_not_turingReducible_jump (A : Set ℕ) :
    ∃ X ∈ kl.instances, TuringReducible X.oracle A.oracle ∧
      ∀ Y ∈ kl.solutions X, ¬ TuringReducible Y.oracle A.jump.oracle := by
  obtain ⟨B, hBinf, hBred, hBno⟩ :=
    exists_turingReducible_infinite_tree_bool_not_turingReducible_branch A.jump
  rw [← encodeTree_def] at hBred
  obtain ⟨e, he⟩ := Code.turingReducible_iff_exists_code.1 hBred
  have hB : IsInfiniteBinaryTree (B : Set (List Bool)) :=
    isInfiniteTree_iff.2 ⟨isTree_def.2 B.prop, hBinf⟩
  have hTinf := isInfiniteTree_liftedTree (mem_jump_iff_exists_jumpBoolMatrix A) hB he
  have hTfin := isFinitelyBranching_liftedTree (jumpBoolMatrix A) e
  refine ⟨encodeNatTree (liftedTree (jumpBoolMatrix A) e),
    encodeNatTree_mem_instances_kl.2 ⟨hTinf, hTfin⟩,
    turingReducible_encodeNatTree_liftedTree (computableIn_jumpBoolMatrix A) e,
    fun Y hY hYred => ?_⟩
  obtain ⟨T, -, -, hT, f, hf, rfl⟩ := mem_solutions_kl.1 hY
  obtain rfl := encodeTree_injective hT
  have hgpath : Descriptive.Tree.IsBranch B (fun i => decide ((f i).unpair.2 ≠ 0)) :=
    (isPath_iff_isBranch (isTree_def.2 B.prop)).1
      (isPath_snd_of_isPath_liftedTree (mem_jump_iff_exists_jumpBoolMatrix A) he hf)
  have hfcomp : ComputableIn {A.jump.oracle} f :=
    (turingReducible_encodeNatPath_iff_computableIn f A.jump).1 hYred
  have hgcomp : ComputableIn {A.jump.oracle} (fun i => decide ((f i).unpair.2 ≠ 0)) :=
    (Primrec.not.comp (Primrec.beq.comp (Primrec.snd.comp Primrec.unpair)
      (Primrec.const 0))).computableIn.comp hfcomp
  exact hBno _ hgpath
    (pathSet_def _ ▸ (turingReducible_pathSet_iff_computableIn _ A.jump).2 hgcomp)

end Problem

/-- König's lemma is not computably reducible to the Turing jump (correcting Dzhafarov–Mummert,
Proposition 4.2.9). -/
theorem kl_not_computableReducible_tj : ¬ (Problem.kl ≤_c Problem.tj) := by
  intro h
  obtain ⟨X, hX, hX0, hno⟩ := Problem.exists_mem_instances_kl_forall_not_turingReducible_jump ∅
  obtain ⟨X', -, hX'X, hback⟩ := computableReducible_iff.1 h X hX
  obtain ⟨Y, hY, hYred⟩ := hback X'.jump (Problem.mem_solutions_tj.2 rfl)
  have hX'0 : TuringReducible X'.oracle (∅ : Set ℕ).oracle := hX'X.trans hX0
  have hred : TuringReducible Y.oracle (∅ : Set ℕ).jump.oracle :=
    hYred.trans (Set.join_turingReducible (hX0.trans (Set.turingReducible_jump ∅))
      (Set.turingReducible_jump_jump hX'0))
  exact hno Y hY hred

end TauCeti.ReverseMathematics
