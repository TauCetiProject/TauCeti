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
import TauCeti.Computability.SingleOracle.Combinators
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
  infinite path along `witnessCodeTree` via `witnessCodeLiftTree` yields an `A`-computable
  infinite finitely branching tree whose every path computes a branch of `B`, and therefore is not
  computable in `A'`. Setting `A = ∅` refutes `Problem.kl ≤_c Problem.tj`.

## Main definitions

* `TauCeti.ReverseMathematics.witnessCodeLiftTree`: finitely branching tree lifting an oracle-coded
  binary tree along a witness-code tree using finite-prefix bounded-simulation filters.

## Main results

* `TauCeti.ReverseMathematics.tj_strongWeihrauchReducible_kl`: `Problem.tj ≤_sW Problem.kl`.
* `TauCeti.ReverseMathematics.kl_omegaModelReducible_tj`: `Problem.kl ≤_ω Problem.tj`.
* `TauCeti.ReverseMathematics.kl_omegaModelEquivalent_tj`: `Problem.kl ≡_ω Problem.tj`.
* `TauCeti.ReverseMathematics.isTree_witnessCodeLiftTree`,
  `TauCeti.ReverseMathematics.isFinitelyBranching_witnessCodeLiftTree`,
  `TauCeti.ReverseMathematics.turingReducible_encodeNatTree_witnessCodeLiftTree`,
  `TauCeti.ReverseMathematics.isPath_pair_witnessCode_witnessCodeLiftTree`,
  `TauCeti.ReverseMathematics.isInfiniteTree_witnessCodeLiftTree`,
  `TauCeti.ReverseMathematics.fst_unpair_eq_witnessCode_of_isPath_witnessCodeLiftTree`,
  `TauCeti.ReverseMathematics.isPath_snd_of_isPath_witnessCodeLiftTree`: properties and path
  projections of `witnessCodeLiftTree`.
* `TauCeti.ReverseMathematics.Problem.exists_mem_instances_kl_forall_not_turingReducible_jump`:
  relative to every set `A`, there is an `A`-computable `KL` instance with no `A'`-computable
  solution.
* `TauCeti.ReverseMathematics.kl_not_computableReducible_tj`: `¬ (Problem.kl ≤_c Problem.tj)`.

## References

* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, Proposition 3.6.10 and Sections 4.2,
  4.4, and 4.6. Note that `kl_not_computableReducible_tj` contradicts Proposition 4.2.9, which
  asserts `KL ≡_c TJ`; only `TJ ≤_c KL` holds.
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
  simpa [jumpBoolMatrix] using A.mem_jump_iff_exists_jumpApproximation_eq_one i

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

private theorem witnessTreeTest_eq_true_iff (A : Set ℕ) (σ : List ℕ) :
    witnessTreeTest ((List.range (σ.length + σ.sum)).map (A.indicator 1)) σ = true ↔
      σ ∈ witnessCodeTree (jumpBoolMatrix A) := by
  rw [witnessTreeTest, mem_witnessCodeTree_iff_bounded]
  simp only [List.all_eq_true, List.mem_range]
  refine forall₂_congr fun i hi => ?_
  have hvle : σ.getD i 0 ≤ σ.sum := by
    rw [List.getD_eq_getElem σ 0 hi]
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.getElem_mem hi)
  have hrun (s : ℕ) (hs : s ≤ σ.length + σ.sum) :
      (Code.evaln (fun z => ((List.range (σ.length + σ.sum)).map (A.indicator 1))[z]?)
        s (Denumerable.ofNat Code i) i).isSome = true ↔
      jumpBoolMatrix A (i, s) = true := by
    rw [Code.evaln_range_map_of_le (A.indicator 1) hs]
    have hset : (fun z => some (A.indicator 1 z)) = Code.setAnswers A :=
      funext fun z => (Code.setAnswers_apply A z).symm
    rw [hset]
    simp [jumpBoolMatrix, Set.jumpApproximation_eq_one_iff]
  by_cases hv : σ.getD i 0 = 0
  · simp only [hv, beq_self_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, true_and, not_true_eq_false, false_and, or_false]
    exact forall₂_congr fun s hs => not_congr (hrun s (by omega))
  · simp only [hv, beq_false_of_ne hv, ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true,
      List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, false_and,
      not_false_eq_true, true_and, false_or]
    exact and_congr (hrun (σ.getD i 0 - 1) (by omega))
      (forall₂_congr fun t ht => not_congr (hrun t (by omega)))

private theorem exists_code_computesCharFun_witnessCodeTree_jump :
    ∃ Φ : Code, ∀ A : Set ℕ,
      ComputesCharFun A.oracle Φ (encodeNatTree (witnessCodeTree (jumpBoolMatrix A))) :=
  exists_code_computesCharFun_encodeTree
    (Primrec.nat_add.comp Primrec.list_length (Primrec.list_sum Primrec.id)).to_comp
    (primrec₂_witnessTreeTest.comp Primrec.snd Primrec.fst).to₂.to_comp
    witnessTreeTest_eq_true_iff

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

/-- König's lemma is `ω`-model reducible to the Turing jump: every Turing ideal satisfying
`Problem.tj` (i.e., every jump ideal) also satisfies `Problem.kl`. -/
theorem kl_omegaModelReducible_tj : Problem.kl ≤_ω Problem.tj :=
  omegaModelReducible_iff.2 fun _ hS htj =>
    (modelsProblem_kl_iff_isJumpIdeal hS).2
      (isJumpIdeal_iff_modelsProblem_tj.2 ⟨hS, htj⟩)

/-- König's lemma and the Turing jump are `ω`-model equivalent. -/
theorem kl_omegaModelEquivalent_tj : Problem.kl ≡_ω Problem.tj :=
  ⟨kl_omegaModelReducible_tj,
   tj_strongWeihrauchReducible_kl.weihrauchReducible.computableReducible.omegaModelReducible⟩

/-! ### Non-reducibility `¬ (Problem.kl ≤_c Problem.tj)` -/

/-- The **witness-code lift tree** of a Boolean matrix `b` and oracle program `e`: the finite
sequences `σ : List ℕ` whose first-unpair coordinates lie in `witnessCodeTree b`, whose
second-unpair coordinates are binary (`< 2`), and for which running `e` at fuel `σ.length` against
the finite binary oracle `σ.map (·.unpair.1 != 0)` does not output `0` on the encoded length-`m`
binary prefix of second coordinates for any `m ≤ σ.length`. -/
def witnessCodeLiftTree (b : ℕ × ℕ → Bool) (e : Code) : Set (List ℕ) :=
  {σ | σ.map (fun x => x.unpair.1) ∈ witnessCodeTree b ∧
    (∀ x ∈ σ, x.unpair.2 < 2) ∧
    ∀ m ≤ σ.length,
      ¬ Code.AgreesAt (Code.bitAnswers (σ.map fun x => x.unpair.1 != 0)) σ.length e
        (fun _ => 0) (Encodable.encode ((σ.take m).map fun x => x.unpair.2 != 0))}

theorem mem_witnessCodeLiftTree_iff {b : ℕ × ℕ → Bool} {e : Code} {σ : List ℕ} :
    σ ∈ witnessCodeLiftTree b e ↔
      σ.map (fun x => x.unpair.1) ∈ witnessCodeTree b ∧
      (∀ x ∈ σ, x.unpair.2 < 2) ∧
      ∀ m ≤ σ.length,
        ¬ Code.AgreesAt (Code.bitAnswers (σ.map fun x => x.unpair.1 != 0)) σ.length e
          (fun _ => 0) (Encodable.encode ((σ.take m).map fun x => x.unpair.2 != 0)) :=
  Iff.rfl

/-- The witness-code lift tree is closed under prefixes. -/
theorem isTree_witnessCodeLiftTree (b : ℕ × ℕ → Bool) (e : Code) :
    IsTree (witnessCodeLiftTree b e) := by
  refine isTree_iff.2 fun σ a ⟨hw, hbit, heval⟩ => ⟨?_, ?_, ?_⟩
  · exact isTree_iff.1 isTree_witnessCodeTree (by simpa [List.map_append] using hw)
  · exact fun x hx => hbit x (List.mem_append_left [a] hx)
  · intro m hm hag
    have hpre : (σ.map fun x => x.unpair.1 != 0) <+: ((σ ++ [a]).map fun x => x.unpair.1 != 0) :=
      (List.prefix_append σ [a]).map _
    have hag' := Code.agreesAt_bitAnswers_of_prefix_of_le hpre
      (show σ.length ≤ (σ ++ [a]).length by simp) hag
    rw [← List.take_append_of_le_length hm] at hag'
    exact heval m (by simp; omega) hag'

/-- The witness-code lift tree is finitely branching. -/
theorem isFinitelyBranching_witnessCodeLiftTree (b : ℕ × ℕ → Bool) (e : Code) :
    IsFinitelyBranching (witnessCodeLiftTree b e) := by
  refine isFinitelyBranching_iff.2 fun σ hσ => ?_
  have hfin₁ := isFinitelyBranching_iff.1 isFinitelyBranching_witnessCodeTree _ hσ.1
  have hfin₂ : ({u : ℕ | u < 2} : Set ℕ).Finite := Set.finite_lt_nat 2
  have hunpair_inj : Function.Injective Nat.unpair :=
    Function.LeftInverse.injective (g := fun p : ℕ × ℕ => Nat.pair p.1 p.2) Nat.pair_unpair
  refine ((hfin₁.prod hfin₂).preimage hunpair_inj.injOn).subset ?_
  rintro a ⟨hw, hbit, -⟩
  exact ⟨by simpa [List.map_append] using hw, hbit a (by simp)⟩

/-- If `b` is computable in `A`, then the witness-code lift tree `witnessCodeLiftTree b e` is
computable in `A`. -/
theorem turingReducible_encodeNatTree_witnessCodeLiftTree {A : Set ℕ} {b : ℕ × ℕ → Bool}
    (hb : ComputableIn {A.oracle} b) (e : Code) :
    TuringReducible (encodeNatTree (witnessCodeLiftTree b e)).oracle A.oracle := by
  have hwit : IsSigma A 0 (fun σ : List ℕ => σ.map (fun x => x.unpair.1) ∈ witnessCodeTree b) :=
    (turingReducible_encodeTree_iff.1 (turingReducible_encodeNatTree_witnessCodeTree hb)).preimage
      (Primrec.list_map Primrec.id
        (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).to₂).computableIn
  have hbitPred : PrimrecPred (fun σ : List ℕ => ∀ x ∈ σ, x.unpair.2 < 2) :=
    (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const 2)).forall_mem_list
  have hbit : IsSigma A 0 (fun σ : List ℕ => ∀ x ∈ σ, x.unpair.2 < 2) :=
    (isSigma_zero_empty_iff_computablePred.2 hbitPred.computablePred).of_empty
  have hfstBool : Primrec fun σ : List ℕ => σ.map fun x => x.unpair.1 != 0 :=
    Primrec.list_map Primrec.id
      ((Primrec.not.comp (Primrec.beq.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
        (Primrec.const 0))).to₂.of_eq fun _ _ => by simp [bne])
  have harg : Primrec fun q : List ℕ × ℕ =>
      Encodable.encode ((q.1.take q.2).map fun x => x.unpair.2 != 0) :=
    Primrec.encode.comp <| Primrec.list_map (Primrec.list_take.comp Primrec.snd Primrec.fst) <|
      (Primrec.not.comp (Primrec.beq.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
        (Primrec.const 0))).to₂.of_eq fun _ _ => by simp [bne]
  have hrejPred : PrimrecPred fun q : List ℕ × ℕ =>
      ¬ Code.AgreesAt (Code.bitAnswers (q.1.map fun x => x.unpair.1 != 0)) q.1.length e
        (fun _ => 0) (Encodable.encode ((q.1.take q.2).map fun x => x.unpair.2 != 0)) :=
    ((Code.primrecPred_agreesAt Code.primrec₂_bitAnswers (Primrec.const 0).to₂).comp <|
      ((hfstBool.comp Primrec.fst).pair
        ((Primrec.list_length.comp Primrec.fst).pair (Primrec.const e))).pair harg).not
  have hrej : IsSigma A 0 fun q : List ℕ × ℕ =>
      ¬ Code.AgreesAt (Code.bitAnswers (q.1.map fun x => x.unpair.1 != 0)) q.1.length e
        (fun _ => 0) (Encodable.encode ((q.1.take q.2).map fun x => x.unpair.2 != 0)) :=
    (isSigma_zero_empty_iff_computablePred.2 hrejPred.computablePred).of_empty
  exact turingReducible_encodeTree_iff.2
    (hwit.and (hbit.and (hrej.forall_le Primrec.list_length.computableIn)))

private theorem extendsBits_map_fst_ne_zero {C : Set ℕ} {b : ℕ × ℕ → Bool}
    (hb : ∀ i, i ∈ C ↔ ∃ s, b (i, s) = true) {f : ℕ → ℕ}
    (hf : ∀ i, (f i).unpair.1 = witnessCode b i) (n : ℕ) :
    C.ExtendsBits ((Descriptive.Tree.initialSegment f n).map fun x => x.unpair.1 != 0) := by
  refine Set.extendsBits_iff_getElem.2 fun i hi => ?_
  simp only [List.getElem_map, Descriptive.Tree.getElem_initialSegment, hf i, bne_iff_ne, ne_eq,
    witnessCode_eq_zero_iff, hb i]
  simp

/-- Pairing `witnessCode b` with any infinite path `g` through a binary tree `B` whose encoding is
computed from `C = {i | ∃ s, b (i, s) = true}` by `e` produces an infinite path through
`witnessCodeLiftTree b e`. -/
theorem isPath_pair_witnessCode_witnessCodeLiftTree {C : Set ℕ} {b : ℕ × ℕ → Bool}
    (hb : ∀ i, i ∈ C ↔ ∃ s, b (i, s) = true) {B : Set (List Bool)} {e : Code}
    (he : ComputesCharFun C.oracle e (encodeTree B)) {g : ℕ → Bool} (hg : IsPath g B) :
    IsNatPath (fun i => Nat.pair (witnessCode b i) (g i).toNat) (witnessCodeLiftTree b e) := by
  let h : ℕ → ℕ := fun i => Nat.pair (witnessCode b i) (g i).toNat
  refine isPath_iff.2 fun n => ⟨?_, ?_, ?_⟩
  · rw [← Descriptive.Tree.initialSegment_comp]
    simpa [Function.comp_def, h] using (isPath_witnessCode (b := b)).mem n
  · intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_ofFn.1
      (by simpa [Descriptive.Tree.initialSegment_def] using hx)
    have hb2 : (g i).toNat < 2 := by cases g i <;> decide
    simpa [h] using hb2
  · intro m hm hag
    simp only [Descriptive.Tree.length_initialSegment] at hm ⊢
    obtain ⟨d, hd, hout⟩ := Code.agreesAt_iff.1 hag
    have hsound := Code.mem_eval_oracle_of_evaln_bitAnswers
      (extendsBits_map_fst_ne_zero hb (fun i => by simp) n) hd
    have hword : ((Descriptive.Tree.initialSegment h n).take m).map
        (fun x => x.unpair.2 != 0) = Descriptive.Tree.initialSegment g m := by
      rw [Descriptive.Tree.take_initialSegment, Nat.min_eq_left hm,
        ← Descriptive.Tree.initialSegment_comp]
      congr 1; funext i; cases hi : g i <;> simp [h, hi]
    rw [hword, computesCharFun_iff.1 he, Set.oracle_apply, Part.mem_some_iff, hout] at hsound
    have hmem : Encodable.encode (Descriptive.Tree.initialSegment g m) ∈ encodeTree B :=
      encode_mem_encodeTree_iff.2 (hg.mem m)
    simp [hmem] at hsound

/-- If `B` is an infinite binary tree whose encoding is computed from
`C = {i | ∃ s, b (i, s) = true}` by `e`, then `witnessCodeLiftTree b e` is an infinite tree. -/
theorem isInfiniteTree_witnessCodeLiftTree {C : Set ℕ} {b : ℕ × ℕ → Bool}
    (hb : ∀ i, i ∈ C ↔ ∃ s, b (i, s) = true) {B : Set (List Bool)}
    (hB : IsInfiniteBinaryTree B) {e : Code}
    (he : ComputesCharFun C.oracle e (encodeTree B)) :
    IsInfiniteTree (witnessCodeLiftTree b e) := by
  obtain ⟨g, hg⟩ := hB.exists_isPath_of_finite
  exact isInfiniteTree_iff.2
    ⟨isTree_witnessCodeLiftTree b e,
      (isPath_pair_witnessCode_witnessCodeLiftTree hb he hg).infinite⟩

/-- The first-unpair projection of every infinite path through `witnessCodeLiftTree b e` is
`witnessCode b`. -/
theorem fst_unpair_eq_witnessCode_of_isPath_witnessCodeLiftTree {b : ℕ × ℕ → Bool} {e : Code}
    {f : ℕ → ℕ} (hf : IsNatPath f (witnessCodeLiftTree b e)) :
    (fun i => (f i).unpair.1) = witnessCode b :=
  isPath_witnessCodeTree_iff.1 <| isPath_iff.2 fun n => by
    have h1 := (hf.mem n).1
    rwa [← Descriptive.Tree.initialSegment_comp] at h1

/-- If `e` computes the encoding of `B` from `C = {i | ∃ s, b (i, s) = true}`, then the
second-unpair bit projection of every infinite path through `witnessCodeLiftTree b e` is an
infinite path through `B`. -/
theorem isPath_snd_of_isPath_witnessCodeLiftTree {C : Set ℕ} {b : ℕ × ℕ → Bool}
    (hb : ∀ i, i ∈ C ↔ ∃ s, b (i, s) = true) {B : Set (List Bool)} {e : Code}
    (he : ComputesCharFun C.oracle e (encodeTree B)) {f : ℕ → ℕ}
    (hf : IsNatPath f (witnessCodeLiftTree b e)) :
    IsPath (fun i => (f i).unpair.2 != 0) B := by
  have hfst := fst_unpair_eq_witnessCode_of_isPath_witnessCodeLiftTree hf
  refine isPath_iff.2 fun m => ?_
  by_contra hnot
  let w := Descriptive.Tree.initialSegment (fun i => (f i).unpair.2 != 0) m
  have hev : 0 ∈ Code.eval C.oracle e (Encodable.encode w) := by
    have hnot' : Encodable.encode w ∉ encodeTree B := fun h => hnot (encode_mem_encodeTree_iff.1 h)
    rw [computesCharFun_iff.1 he, Set.oracle_apply, Part.mem_some_iff]
    simp [hnot']
  obtain ⟨δ, k, d, hδ, hd, hout⟩ :=
    Code.exists_append_evaln_bitAnswers_of_mem_eval_oracle (Set.extendsBits_nil C) hev
  rw [List.nil_append] at hδ hd
  let n := max m (max k δ.length)
  have hpre : δ <+: ((Descriptive.Tree.initialSegment f n).map fun x => x.unpair.1 != 0) :=
    hδ.prefix_of_length_le (extendsBits_map_fst_ne_zero hb (congrFun hfst) n) (by simp [n])
  have hag := Code.agreesAt_bitAnswers_of_prefix_of_le hpre
    ((le_max_left k δ.length).trans (le_max_right m _))
    ((Code.agreesAt_iff_of_evaln_eq_some (g := fun _ => 0) hd).2 hout)
  have hword : ((Descriptive.Tree.initialSegment f n).take m).map
      (fun x => x.unpair.2 != 0) = w := by
    rw [Descriptive.Tree.take_initialSegment, Nat.min_eq_left (le_max_left m _),
      ← Descriptive.Tree.initialSegment_comp]
    rfl
  have hspec := (hf.mem n).2.2 m (by simp [n])
  simp only [Descriptive.Tree.length_initialSegment] at hspec
  rw [hword] at hspec
  exact hspec hag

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
  have hcomp : ComputesCharFun A.jump.oracle e (encodeTree (B : Set (List Bool))) :=
    computesCharFun_iff.2 he
  have hB : IsInfiniteBinaryTree (B : Set (List Bool)) :=
    isInfiniteTree_iff.2 ⟨isTree_def.2 B.prop, hBinf⟩
  have hTinf := isInfiniteTree_witnessCodeLiftTree (mem_jump_iff_exists_jumpBoolMatrix A) hB hcomp
  have hTfin := isFinitelyBranching_witnessCodeLiftTree (jumpBoolMatrix A) e
  refine ⟨encodeNatTree (witnessCodeLiftTree (jumpBoolMatrix A) e),
    encodeNatTree_mem_instances_kl.2 ⟨hTinf, hTfin⟩,
    turingReducible_encodeNatTree_witnessCodeLiftTree (computableIn_jumpBoolMatrix A) e,
    fun Y hY hYred => ?_⟩
  obtain ⟨T, -, -, hT, f, hf, rfl⟩ := mem_solutions_kl.1 hY
  obtain rfl := encodeTree_injective hT
  have hgpath : Descriptive.Tree.IsBranch B (fun i => (f i).unpair.2 != 0) :=
    (isPath_iff_isBranch (isTree_def.2 B.prop)).1
      (isPath_snd_of_isPath_witnessCodeLiftTree (mem_jump_iff_exists_jumpBoolMatrix A) hcomp hf)
  have hfcomp : ComputableIn {A.jump.oracle} f :=
    (turingReducible_encodeNatPath_iff_computableIn f A.jump).1 hYred
  have hgcomp : ComputableIn {A.jump.oracle} (fun i => (f i).unpair.2 != 0) :=
    ((Primrec.not.comp (Primrec.beq.comp (Primrec.snd.comp Primrec.unpair)
      (Primrec.const 0))).of_eq (g := fun x : ℕ => x.unpair.2 != 0) fun _ => by
        simp [bne]).computableIn.comp hfcomp
  exact hBno _ hgpath
    (pathSet_def _ ▸ (turingReducible_pathSet_iff_computableIn _ A.jump).2 hgcomp)

end Problem

/-- König's lemma is not computably reducible to the Turing jump. This contradicts
Dzhafarov–Mummert, Proposition 4.2.9, which asserts `KL ≡_c TJ`; only `TJ ≤_c KL` holds. -/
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
