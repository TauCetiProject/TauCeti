/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Problem.Reducibility
public import TauCeti.SecondOrderArithmetic.OmegaModels.Tree
import Mathlib.Data.List.GetD
import TauCeti.Computability.Approximation.Jump
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.SingleOracle.Combinators

/-!
# Weak König's lemma and König's lemma as problems

This file states weak König's lemma and König's lemma as instance–solution problems and proves
that König's lemma codes the Turing jump.

* `Problem.wkl`: an instance is the code `encodeTree T` of an infinite binary tree `T`, and its
  solutions are the coded sets `pathSet f` of the infinite paths `f` through `T`.
* `Problem.kl`: an instance is the code `encodeNatTree T` of an infinite finitely branching tree
  `T ⊆ ℕ^{<ω}`, and its solutions are the graphs `encodeNatPath f` of the infinite paths `f`
  through `T`.

Both problems are total by König's lemma. By the relativized Kleene basis theorem every
instance `X` of `WKL` has a solution computable in the jump `X'`.

König's lemma is much stronger: it codes the jump. For a Boolean matrix `b`, the
*witness code* `witnessCode b i` is `0` when `b (i, s)` is `false` for every `s`, and one more
than the least `s` with `b (i, s) = true` otherwise. The *witness-code tree*
`witnessCodeTree b` consists of the finite sequences `σ` which, at every position `i`, either
agree with `witnessCode b i` or guess `0` while no witness `s < σ.length` has appeared yet. It is
a finitely branching tree, it is computable from `b`, and `witnessCode b` is its unique infinite
path. Applied to a matrix `b` computable in `A` with `A' = {i | ∃ s, b (i, s) = true}`, this
gives an `A`-computable `KL` instance each of whose solutions `Y` satisfies that `Y ⊕ A` computes
`A'`. Uniformly applying this to `A.jumpApproximation` gives the strong Weihrauch reduction
`Problem.tj ≤_sW Problem.kl` (`tj_strongWeihrauchReducible_kl`), from which `Problem.kl_codesJump`
follows. Consequently `KL` admits neither computable solutions, low solutions nor cone avoidance.

## Main definitions

* `TauCeti.ReverseMathematics.Problem.wkl`, `TauCeti.ReverseMathematics.Problem.kl`: weak König's
  lemma and König's lemma as problems.
* `TauCeti.ReverseMathematics.witnessCode`, `TauCeti.ReverseMathematics.witnessCodeTree`: the
  witness code of a Boolean matrix and the tree whose unique path it is.

## Main results

* `TauCeti.ReverseMathematics.Problem.wkl_isTotal`,
  `TauCeti.ReverseMathematics.Problem.kl_isTotal`: both problems are total.
* `TauCeti.ReverseMathematics.Problem.exists_mem_solutions_wkl_turingReducible_jump`: every
  instance of `WKL` has a solution computable in its jump.
* `TauCeti.ReverseMathematics.isPath_witnessCodeTree_iff`: `witnessCode b` is the unique path
  through `witnessCodeTree b`.
* `TauCeti.ReverseMathematics.isSigma_zero_mem_witnessCodeTree`: parameterized `Σ⁰₀(A)`
  membership test for a uniformly `A`-computable family of witness-code trees.
* `TauCeti.ReverseMathematics.turingReducible_encodeNatTree_witnessCodeTree`: the witness-code
  tree of a matrix computable in `A` is computable in `A`.
* `TauCeti.ReverseMathematics.tj_strongWeihrauchReducible_kl`: `Problem.tj ≤_sW Problem.kl`.
* `TauCeti.ReverseMathematics.Problem.kl_codesJump`: König's lemma codes the jump.

## References

* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, Sections 3.1 and 3.6
  (Proposition 3.6.10).
* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, Lemma III.7.2.
-/

public section

namespace TauCeti.ReverseMathematics

open TauCeti.Oracle.Single TauCeti.SecondOrderArithmetic TauCeti.ArithmeticalHierarchy

namespace Problem

variable {X Y : Set ℕ}

/-! ### Weak König's lemma -/

/-- **Weak König's lemma** `WKL` as a problem: the instances are the codes `encodeTree T` of
infinite binary trees `T`, and the solutions to such an instance are the coded sets `pathSet f`
of the infinite paths `f` through `T`. -/
def wkl : Problem :=
  of {X | ∃ T : Set (List Bool), IsInfiniteBinaryTree T ∧ encodeTree T = X}
    fun X => {Y | ∃ T : Set (List Bool), encodeTree T = X ∧ ∃ f, IsPath f T ∧ pathSet f = Y}

theorem mem_instances_wkl :
    X ∈ wkl.instances ↔ ∃ T : Set (List Bool), IsInfiniteBinaryTree T ∧ encodeTree T = X := by
  simp [wkl]

theorem mem_solutions_wkl :
    Y ∈ wkl.solutions X ↔ ∃ T : Set (List Bool), IsInfiniteBinaryTree T ∧ encodeTree T = X ∧
      ∃ f, IsPath f T ∧ pathSet f = Y := by
  simp only [wkl, mem_solutions_of, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨T, hT, rfl⟩, S, hST, hf⟩
    exact ⟨S, encodeTree_injective hST ▸ hT, hST, hf⟩
  · rintro ⟨T, hT, rfl, hf⟩
    exact ⟨⟨T, hT, rfl⟩, T, rfl, hf⟩

@[simp]
theorem encodeTree_mem_instances_wkl {T : Set (List Bool)} :
    encodeTree T ∈ wkl.instances ↔ IsInfiniteBinaryTree T := by
  simp [mem_instances_wkl]

@[simp]
theorem pathSet_mem_solutions_wkl {T : Set (List Bool)} {f : ℕ → Bool} :
    pathSet f ∈ wkl.solutions (encodeTree T) ↔ IsInfiniteBinaryTree T ∧ IsPath f T := by
  simp [mem_solutions_wkl]

/-- Weak König's lemma is total: every infinite binary tree has an infinite path. -/
theorem wkl_isTotal : wkl.IsTotal := by
  refine isTotal_iff.2 fun X hX => ?_
  obtain ⟨T, hT, rfl⟩ := mem_instances_wkl.1 hX
  obtain ⟨f, hf⟩ := hT.exists_isPath_of_finite
  exact ⟨pathSet f, pathSet_mem_solutions_wkl.2 ⟨hT, hf⟩⟩

/-- Every instance of `WKL` has a solution computable in the jump of the instance (the relativized
Kleene basis theorem). -/
theorem exists_mem_solutions_wkl_turingReducible_jump (hX : X ∈ wkl.instances) :
    ∃ Y ∈ wkl.solutions X, TuringReducible Y.oracle X.jump.oracle := by
  obtain ⟨T, hT, rfl⟩ := mem_instances_wkl.1 hX
  obtain ⟨f, hf, hfc⟩ := hT.exists_isPath_turingReducible_jump (TuringReducible.refl _)
  exact ⟨pathSet f, pathSet_mem_solutions_wkl.2 ⟨hT, hf⟩, hfc⟩

/-! ### König's lemma -/

/-- **König's lemma** `KL` as a problem: the instances are the codes `encodeNatTree T` of
infinite finitely branching trees `T ⊆ ℕ^{<ω}`, and the solutions to such an instance are the
graphs `encodeNatPath f` of the infinite paths `f` through `T`. -/
def kl : Problem :=
  of {X | ∃ T : Set (List ℕ), IsInfiniteTree T ∧ IsFinitelyBranching T ∧ encodeNatTree T = X}
    fun X => {Y | ∃ T : Set (List ℕ), encodeNatTree T = X ∧ ∃ f, IsNatPath f T ∧
      encodeNatPath f = Y}

theorem mem_instances_kl :
    X ∈ kl.instances ↔
      ∃ T : Set (List ℕ), IsInfiniteTree T ∧ IsFinitelyBranching T ∧ encodeNatTree T = X := by
  simp [kl]

theorem mem_solutions_kl :
    Y ∈ kl.solutions X ↔ ∃ T : Set (List ℕ), IsInfiniteTree T ∧ IsFinitelyBranching T ∧
      encodeNatTree T = X ∧ ∃ f, IsNatPath f T ∧ encodeNatPath f = Y := by
  simp only [kl, mem_solutions_of, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨T, hT, hfin, rfl⟩, S, hST, hf⟩
    obtain rfl := encodeTree_injective hST
    exact ⟨S, hT, hfin, rfl, hf⟩
  · rintro ⟨T, hT, hfin, rfl, hf⟩
    exact ⟨⟨T, hT, hfin, rfl⟩, T, rfl, hf⟩

@[simp]
theorem encodeNatTree_mem_instances_kl {T : Set (List ℕ)} :
    encodeNatTree T ∈ kl.instances ↔ IsInfiniteTree T ∧ IsFinitelyBranching T := by
  simp [mem_instances_kl]

@[simp]
theorem encodeNatPath_mem_solutions_kl {T : Set (List ℕ)} {f : ℕ → ℕ} :
    encodeNatPath f ∈ kl.solutions (encodeNatTree T) ↔
      IsInfiniteTree T ∧ IsFinitelyBranching T ∧ IsNatPath f T := by
  simp [mem_solutions_kl]

/-- König's lemma is total: every infinite finitely branching tree has an infinite path. -/
theorem kl_isTotal : kl.IsTotal := by
  refine isTotal_iff.2 fun X hX => ?_
  obtain ⟨T, hT, hfin, rfl⟩ := mem_instances_kl.1 hX
  obtain ⟨f, hf⟩ := hT.exists_isPath_of_isFinitelyBranching hfin
  exact ⟨encodeNatPath f, encodeNatPath_mem_solutions_kl.2 ⟨hT, hfin, hf⟩⟩

end Problem

/-! ### The witness-code tree -/

section WitnessCode

variable {b : ℕ × ℕ → Bool} {i s : ℕ}

open scoped Classical in
/-- The **witness code** of `i` for a Boolean matrix `b`: `0` when `b (i, s)` is `false` for
every `s`, and one more than the least `s` with `b (i, s) = true` otherwise. -/
noncomputable def witnessCode (b : ℕ × ℕ → Bool) (i : ℕ) : ℕ :=
  if h : ∃ s, b (i, s) = true then Nat.find h + 1 else 0

@[simp]
theorem witnessCode_eq_zero_iff : witnessCode b i = 0 ↔ ∀ s, b (i, s) = false := by
  classical
  unfold witnessCode
  split_ifs with h
  · simpa using h
  · simpa using h

theorem witnessCode_ne_zero_iff : witnessCode b i ≠ 0 ↔ ∃ s, b (i, s) = true := by
  simp

theorem witnessCode_eq_add_one_iff :
    witnessCode b i = s + 1 ↔ b (i, s) = true ∧ ∀ t < s, b (i, t) = false := by
  classical
  unfold witnessCode
  split_ifs with h
  · rw [Nat.add_right_cancel_iff, Nat.find_eq_iff]
    simp
  · simp only [not_exists, Bool.not_eq_true] at h
    simp [h]

/-- The **witness-code tree** of a Boolean matrix `b`: the finite sequences `σ` whose value at
each position `i < σ.length` is either the witness code `witnessCode b i`, or `0` while
`b (i, s)` is still `false` for every `s < σ.length`. Its unique infinite path is
`witnessCode b` (`isPath_witnessCodeTree_iff`). -/
def witnessCodeTree (b : ℕ × ℕ → Bool) : Set (List ℕ) :=
  {σ | ∀ i < σ.length, σ.getD i 0 = witnessCode b i ∨
    (σ.getD i 0 = 0 ∧ ∀ s < σ.length, b (i, s) = false)}

theorem mem_witnessCodeTree_iff {σ : List ℕ} :
    σ ∈ witnessCodeTree b ↔ ∀ i < σ.length, σ.getD i 0 = witnessCode b i ∨
      (σ.getD i 0 = 0 ∧ ∀ s < σ.length, b (i, s) = false) :=
  Iff.rfl

/-- The witness-code tree is closed under prefixes. -/
theorem isTree_witnessCodeTree : IsTree (witnessCodeTree b) := by
  refine isTree_iff.2 fun σ a h => mem_witnessCodeTree_iff.2 fun i hi => ?_
  have h := mem_witnessCodeTree_iff.1 h
  have hlt : i < (σ ++ [a]).length := by simp; omega
  rw [← List.getD_append σ [a] 0 i hi]
  exact (h i hlt).imp_right fun ⟨h0, hs⟩ => ⟨h0, fun s hs' => hs s (by simp; omega)⟩

/-- The witness-code tree is finitely branching. -/
theorem isFinitelyBranching_witnessCodeTree : IsFinitelyBranching (witnessCodeTree b) := by
  refine isFinitelyBranching_iff.2 fun σ _ =>
    ((Set.finite_singleton 0).insert (witnessCode b σ.length)).subset fun a ha => ?_
  have h := mem_witnessCodeTree_iff.1 ha σ.length (by simp)
  rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero] at h
  rcases h with h | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h

/-- The witness code is an infinite path through the witness-code tree. -/
theorem isPath_witnessCode : IsNatPath (witnessCode b) (witnessCodeTree b) := by
  refine isPath_iff.2 fun n => mem_witnessCodeTree_iff.2 fun i hi => ?_
  rw [Descriptive.Tree.length_initialSegment] at hi
  left
  simp [Descriptive.Tree.initialSegment_def, List.getD_eq_getElem?_getD, hi]

/-- The witness-code tree is infinite. -/
theorem isInfiniteTree_witnessCodeTree : IsInfiniteTree (witnessCodeTree b) :=
  isInfiniteTree_iff.2 ⟨isTree_witnessCodeTree, isPath_witnessCode.infinite⟩

/-- The witness code is the unique infinite path through the witness-code tree. -/
theorem isPath_witnessCodeTree_iff {f : ℕ → ℕ} :
    IsNatPath f (witnessCodeTree b) ↔ f = witnessCode b := by
  refine ⟨fun hf => funext fun i => ?_, fun h => h ▸ isPath_witnessCode⟩
  have hval (n : ℕ) (hin : i < n) : f i = witnessCode b i ∨
      (f i = 0 ∧ ∀ s < n, b (i, s) = false) := by
    have h := mem_witnessCodeTree_iff.1 (isPath_iff.1 hf n) i (by simpa using hin)
    simpa [Descriptive.Tree.initialSegment_def, List.getD_eq_getElem?_getD, hin] using h
  rcases hval (i + 1) (by omega) with h | ⟨h0, -⟩
  · exact h
  · refine h0.trans (witnessCode_eq_zero_iff.2 fun s => ?_).symm
    rcases hval (max i s + 1) (by omega) with h | ⟨-, hs⟩
    · exact witnessCode_eq_zero_iff.1 (h ▸ h0) s
    · exact hs s (by omega)

/-- Membership in the witness-code tree only inspects `b` below the length and the entries of the
node. -/
theorem mem_witnessCodeTree_iff_bounded {σ : List ℕ} :
    σ ∈ witnessCodeTree b ↔ ∀ i < σ.length,
      (σ.getD i 0 = 0 ∧ ∀ s < σ.length, b (i, s) = false) ∨
      (σ.getD i 0 ≠ 0 ∧ b (i, σ.getD i 0 - 1) = true ∧
        ∀ t < σ.getD i 0 - 1, b (i, t) = false) := by
  refine forall₂_congr fun i _ => ?_
  generalize σ.getD i 0 = v
  cases v with
  | zero =>
    simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false]
    exact or_iff_right_of_imp fun h s _ => witnessCode_eq_zero_iff.1 h.symm s
  | succ v => simp [eq_comm (a := v + 1), witnessCode_eq_add_one_iff]

/-- For a uniformly `A`-computable family of Boolean matrices `b : ι → ℕ × ℕ → Bool`,
membership `(x, σ) ↦ σ ∈ witnessCodeTree (b x)` is `Σ⁰₀(A)`. -/
theorem isSigma_zero_mem_witnessCodeTree {ι : Type*} [Primcodable ι] {A : Set ℕ}
    {b : ι → ℕ × ℕ → Bool} (hb : ComputableIn₂ {A.oracle} b) :
    IsSigma A 0 fun p : ι × List ℕ => p.2 ∈ witnessCodeTree (b p.1) := by
  have hentry : ComputableIn {A.oracle} fun p : (ι × List ℕ) × ℕ => p.1.2.getD p.2 0 :=
    ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).computableIn
  have hlen : ComputableIn {A.oracle} fun p : (ι × List ℕ) × ℕ => p.1.2.length :=
    (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)).computableIn
  have hzero : IsSigma A 0 fun p : (ι × List ℕ) × ℕ => p.1.2.getD p.2 0 = 0 :=
    isSigma_zero_iff.2
      ⟨_, Primrec.beq.computableIn.comp (hentry.pair (ComputableIn.const 0)), fun _ => by simp⟩
  have hfalse : IsSigma A 0 fun p : ((ι × List ℕ) × ℕ) × ℕ => b p.1.1.1 (p.1.2, p.2) = false :=
    isSigma_zero_iff.2
      ⟨_, Primrec.not.computableIn.comp
          (hb.comp ((ComputableIn.fst.comp (ComputableIn.fst.comp ComputableIn.fst)).pair
            ((ComputableIn.snd.comp ComputableIn.fst).pair ComputableIn.snd))),
        fun _ => by simp⟩
  -- the bounded search `∀ s < σ.length, b x (i, s) = false`
  have hnone : IsSigma A 0 fun p : (ι × List ℕ) × ℕ =>
      ∀ s < p.1.2.length, b p.1.1 (p.2, s) = false :=
    hfalse.forall_lt hlen
  -- the claim that `σ.getD i 0 - 1` is the least witness
  have hleast : IsSigma A 0 fun p : (ι × List ℕ) × ℕ =>
      b p.1.1 (p.2, p.1.2.getD p.2 0 - 1) = true ∧
      ∀ t < p.1.2.getD p.2 0 - 1, b p.1.1 (p.2, t) = false := by
    have hpred : ComputableIn {A.oracle} fun p : (ι × List ℕ) × ℕ => p.1.2.getD p.2 0 - 1 :=
      Primrec.pred.computableIn.comp hentry
    exact (isSigma_zero_iff.2
        ⟨_, hb.comp ((ComputableIn.fst.comp ComputableIn.fst).pair
          (ComputableIn.snd.pair hpred)), fun _ => Iff.rfl⟩).and
      (hfalse.forall_lt hpred)
  exact (((hzero.and hnone).or ((isPi_zero_iff.1 (isPi_not_iff.2 hzero)).and hleast)).forall_lt
    (Primrec.list_length.comp Primrec.snd).computableIn).of_eq fun _ => by
      simpa only [ne_eq] using mem_witnessCodeTree_iff_bounded.symm

/-- The witness-code tree of a Boolean matrix computable in `A` is computable in `A`. -/
theorem turingReducible_encodeNatTree_witnessCodeTree {A : Set ℕ} {b : ℕ × ℕ → Bool}
    (hb : ComputableIn {A.oracle} b) :
    TuringReducible (encodeNatTree (witnessCodeTree b)).oracle A.oracle :=
  turingReducible_encodeTree_iff.2 <|
    (isSigma_zero_mem_witnessCodeTree (ι := Unit) (b := fun _ => b)
      (hb.comp ComputableIn.snd)).preimage
      ((Primrec.const ()).pair Primrec.id).computableIn

end WitnessCode

/-! ### Uniform jump reduction `Problem.tj ≤_sW Problem.kl` -/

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

private def finiteJumpMatrix (l : List ℕ) (p : ℕ × ℕ) : Bool :=
  (Code.evaln (fun z => l[z]?) p.2 (Denumerable.ofNat Code p.1) p.1).isSome

private theorem finiteJumpMatrix_range_map_eq (A : Set ℕ) {σ : List ℕ} {i s : ℕ}
    (hs : s ≤ σ.length + σ.sum) :
    finiteJumpMatrix ((List.range (σ.length + σ.sum)).map (A.indicator 1)) (i, s) =
      jumpBoolMatrix A (i, s) := by
  apply Bool.eq_iff_iff.2
  simp only [finiteJumpMatrix, jumpBoolMatrix, decide_eq_true_eq]
  rw [Code.evaln_range_map_of_le (A.indicator 1) hs]
  have hset : (fun z => some (A.indicator 1 z)) = Code.setAnswers A :=
    funext fun z => (Code.setAnswers_apply A z).symm
  rw [hset, Set.jumpApproximation_eq_one_iff]

private theorem exists_code_computesCharFun_witnessCodeTree_jump :
    ∃ Φ : Code, ∀ A : Set ℕ,
      ComputesCharFun A.oracle Φ (encodeNatTree (witnessCodeTree (jumpBoolMatrix A))) := by
  classical
  have hfin : ComputableIn₂ {(∅ : Set ℕ).oracle} finiteJumpMatrix :=
    (Primrec.option_isSome.comp <|
      Code.primrec_evaln_list.comp <|
        Primrec.fst.pair <|
          (Primrec.snd.comp Primrec.snd).pair <|
            ((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.snd)).pair
              (Primrec.fst.comp Primrec.snd)).computableIn
  have hpred : ComputablePred fun p : List ℕ × List ℕ =>
      p.1 ∈ witnessCodeTree (finiteJumpMatrix p.2) :=
    isSigma_zero_empty_iff_computablePred.1 <|
      (isSigma_zero_mem_witnessCodeTree hfin).preimage (Primrec.snd.pair Primrec.fst).computableIn
  simp only [encodeNatTree, encodeTree_def]
  refine exists_code_computesCharFun_image_encode
    (t := fun σ l => decide (σ ∈ witnessCodeTree (finiteJumpMatrix l)))
    (Primrec.nat_add.comp Primrec.list_length (Primrec.list_sum Primrec.id)).to_comp
    hpred.decide fun A σ => ?_
  simp only [decide_eq_true_iff, mem_witnessCodeTree_iff_bounded, id_eq]
  refine forall₂_congr fun i hi => ?_
  have hvle : σ.getD i 0 ≤ σ.sum := by
    rw [List.getD_eq_getElem σ 0 hi]
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.getElem_mem hi)
  refine or_congr
    (and_congr_right fun _ => forall₂_congr fun s hs => by
      rw [finiteJumpMatrix_range_map_eq A (by omega)])
    (and_congr_right fun _ => and_congr
      (by rw [finiteJumpMatrix_range_map_eq A (by omega)])
      (forall₂_congr fun t ht => by rw [finiteJumpMatrix_range_map_eq A (by omega)]))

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

namespace Problem

/-- **König's lemma codes the jump** (Dzhafarov–Mummert, Proposition 3.6.10): relative to every
set `A`, the witness-code tree of a matrix enumerating `A'` is an `A`-computable instance of `KL`
each of whose solutions `Y` satisfies that `Y ⊕ A` computes `A'`. -/
theorem kl_codesJump : kl.CodesJump :=
  codesJump_iff_tj_computableReducible.2
    tj_strongWeihrauchReducible_kl.weihrauchReducible.computableReducible

/-- König's lemma does not admit computable solutions. -/
theorem kl_not_admitsComputableSolutions : ¬kl.AdmitsComputableSolutions :=
  kl_codesJump.not_admitsComputableSolutions

/-- König's lemma does not admit low solutions. -/
theorem kl_not_admitsLowSolutions : ¬kl.AdmitsLowSolutions :=
  kl_codesJump.not_admitsLowSolutions

/-- König's lemma does not admit cone avoidance. -/
theorem kl_not_admitsConeAvoidance : ¬kl.AdmitsConeAvoidance :=
  kl_codesJump.not_admitsConeAvoidance

end Problem

end TauCeti.ReverseMathematics
