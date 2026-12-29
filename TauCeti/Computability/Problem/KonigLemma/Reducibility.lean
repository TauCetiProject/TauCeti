/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Problem.KonigLemma.UnaryTree
public import TauCeti.SecondOrderArithmetic.OmegaModels.JumpIdeal
import Mathlib.Data.List.GetD
import TauCeti.Computability.Approximation.Jump
import TauCeti.Computability.Primrec.List
import TauCeti.Data.List.Range
import TauCeti.SecondOrderArithmetic.OmegaModels.KleeneTree

/-!
# Degrees of weak König's lemma, König's lemma, and the Turing jump

This file places `Problem.wkl`, `Problem.kl`, and `Problem.tj` in the Weihrauch, computable, and
`ω`-model reducibility hierarchies:

* **Strong Weihrauch reductions.** `Problem.id ≤_sW Problem.wkl`, `Problem.wkl ≤_sW Problem.kl`,
  `Problem.tj ≤_sW Problem.kl` (via the witness-code tree of the bounded halting approximation to
  an oracle's jump), and `Problem.wkl * Problem.tj ≤_sW Problem.kl` (pairing witness-code guesses
  for `U'` with bits of a binary path while enforcing bounded halting checks of the second-stage
  code `e` against the simulated oracle `(Z ⊕ U) ⊕ U'`). Combined with
  `TauCeti.ReverseMathematics.kl_strongWeihrauchReducible_wkl_compProd_tj` from
  `TauCeti.Computability.Problem.KonigLemma.UnaryTree`, this yields the exact strong Weihrauch
  degree `Problem.kl ≡_sW Problem.wkl * Problem.tj`.
* **Computable and `ω`-model consequences.** `Problem.kl ≡_ω Problem.tj`, while
  `¬ (Problem.kl ≤_c Problem.tj)` (applying `WKL * TJ ≤_sW KL` to a `∅'`-computable Kleene tree
  with no `∅'`-computable branch), `¬ (Problem.wkl ≤_ω Problem.id)`,
  `¬ (Problem.tj ≤_ω Problem.wkl)`, `¬ (Problem.kl ≤_ω Problem.wkl)`, and
  `¬ (Problem.kl ≤_c Problem.wkl)`.

## Main results

* `TauCeti.ReverseMathematics.id_strongWeihrauchReducible_wkl`,
  `TauCeti.ReverseMathematics.wkl_strongComputableReducible_tj`,
  `TauCeti.ReverseMathematics.wkl_strongWeihrauchReducible_kl`,
  `TauCeti.ReverseMathematics.tj_strongWeihrauchReducible_kl`.
* `TauCeti.ReverseMathematics.Problem.kl_codesJump`,
  `TauCeti.ReverseMathematics.Problem.kl_not_admitsComputableSolutions`,
  `TauCeti.ReverseMathematics.Problem.kl_not_admitsLowSolutions`,
  `TauCeti.ReverseMathematics.Problem.kl_not_admitsConeAvoidance`.
* `TauCeti.ReverseMathematics.wkl_compProd_tj_strongWeihrauchReducible_kl`,
  `TauCeti.ReverseMathematics.kl_strongWeihrauchEquivalent_wkl_compProd_tj`.
* `TauCeti.ReverseMathematics.kl_omegaModelEquivalent_tj`,
  `TauCeti.ReverseMathematics.kl_not_computableReducible_tj`.
* `TauCeti.ReverseMathematics.not_wkl_omegaModelReducible_id`,
  `TauCeti.ReverseMathematics.not_tj_omegaModelReducible_wkl`,
  `TauCeti.ReverseMathematics.not_kl_omegaModelReducible_wkl`,
  `TauCeti.ReverseMathematics.not_kl_computableReducible_wkl`.

## References

* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, Theorems 2.8.18, 2.8.23,
  Propositions 3.6.8, 3.6.10, and Section 4.6.
* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, Lemma III.7.2 and Chapter VIII.2.
* V. Brattka and T. Rakotoniaina, *On the uniform computational content of Ramsey's theorem*,
  J. Symbolic Logic 82 (2017), no. 4, 1278–1316.
* V. Brattka, G. Gherardi, and A. Pauly, *Weihrauch complexity in computable analysis*, in
  Handbook of Computability and Complexity in Analysis, Springer, 2021, 367–417.
-/

public section

open TauCeti.Oracle.Single TauCeti.SecondOrderArithmetic

namespace TauCeti.ReverseMathematics

/-! ### Basic reductions among `Id`, `WKL`, `TJ`, and `KL` -/

section BasicReductions

private noncomputable def singletonPathTree (X : Set ℕ) : Descriptive.tree Bool :=
  open scoped Classical in Descriptive.Tree.initialSegmentTree {fun i => decide (i ∈ X)}

private theorem isInfiniteBinaryTree_singletonPathTree (X : Set ℕ) :
    IsInfiniteBinaryTree (singletonPathTree X : Set (List Bool)) := by
  classical
  exact isInfiniteTree_iff.2 ⟨isTree_def.2 (singletonPathTree X).prop,
    (Descriptive.Tree.isBranch_iff.2 (Descriptive.Tree.mem_body.1
      (Descriptive.Tree.subset_body_initialSegmentTree
        ({fun i => decide (i ∈ X)} : Set (ℕ → Bool)) (Set.mem_singleton _)))).infinite⟩

private theorem isPath_singletonPathTree_iff {X : Set ℕ} {f : ℕ → Bool} :
    IsPath f (singletonPathTree X : Set (List Bool)) ↔ pathSet f = X := by
  classical
  let : TopologicalSpace Bool := ⊥
  have : DiscreteTopology Bool := ⟨rfl⟩
  have hbody : IsPath f (singletonPathTree X : Set (List Bool)) ↔
      f ∈ Descriptive.Tree.body (singletonPathTree X) := by
    rw [isPath_iff, Descriptive.Tree.mem_body]
    rfl
  rw [hbody, singletonPathTree, isClosed_singleton.body_initialSegmentTree, Set.mem_singleton_iff]
  have hpath : pathSet (fun i => decide (i ∈ X)) = X := Set.ext fun i => by simp
  conv_rhs => rw [← hpath]
  exact pathSet_inj.symm

private def singletonTreePred (q : ℕ × List ℕ) : Bool :=
  match Encodable.decode₂ (List Bool) q.1 with
  | none => false
  | some w => decide (q.2.map (fun x => decide (x = 1)) = w)

private theorem primrec_singletonTreePred : Primrec singletonTreePred := by
  have hmap : Primrec fun l : List ℕ => l.map fun x => decide (x = 1) :=
    Primrec.list_map Primrec.id ((Primrec.eq.comp Primrec.snd (Primrec.const 1)).decide).to₂
  have hbody : Primrec₂ fun (q : ℕ × List ℕ) (w : List Bool) =>
      decide (q.2.map (fun x => decide (x = 1)) = w) :=
    (Primrec.eq.comp (hmap.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).decide.to₂
  refine (Primrec.option_casesOn ((Primrec.decode₂ (α := List Bool)).comp Primrec.fst)
    (Primrec.const false) hbody).of_eq fun ⟨n, l⟩ => ?_
  unfold singletonTreePred
  cases Encodable.decode₂ (List Bool) n <;> simp

/-- The identity problem strongly Weihrauch-reduces to weak König's lemma. -/
theorem id_strongWeihrauchReducible_wkl : Problem.id ≤_sW Problem.wkl := by
  classical
  let b : ℕ → ℕ := fun n => (Encodable.decode₂ (List Bool) n).elim 0 List.length
  have hb : Primrec b :=
    (Primrec.option_casesOn (Primrec.decode₂ (α := List Bool)) (Primrec.const 0)
      (Primrec.list_length.comp Primrec.snd).to₂).of_eq fun n => by
        dsimp only [b]; cases Encodable.decode₂ (List Bool) n <;> simp
  obtain ⟨Φ, hΦ⟩ :=
    exists_code_computesCharFun_answers_pred hb.to_comp primrec_singletonTreePred.to_comp
  refine strongWeihrauchReducible_iff.2 ⟨Φ, .oracle, fun X _ =>
    ⟨encodeTree (singletonPathTree X : Set (List Bool)),
      Problem.encodeTree_mem_instances_wkl.2 (isInfiniteBinaryTree_singletonPathTree X),
      ?_, fun Y hY => ⟨X, Problem.mem_solutions_id.2 rfl, ?_⟩⟩⟩
  · have hset : {n | singletonTreePred (n, (List.range (b n)).map (X.indicator 1)) = true} =
        encodeTree (singletonPathTree X : Set (List Bool)) := by
      let f : ℕ → Bool := fun i => decide (i ∈ X)
      have hf : pathSet f = X := Set.ext fun i => by simp [f]
      ext n
      rw [Set.mem_ofPred_eq, singletonTreePred, mem_encodeTree_iff_decode₂]
      cases hd : Encodable.decode₂ (List Bool) n with
      | none => simp
      | some w =>
        simp only [b, hd, Option.elim_some, decide_eq_true_eq, singletonPathTree, SetLike.mem_coe,
          Descriptive.Tree.mem_initialSegmentTree, Set.mem_singleton_iff, exists_eq_left]
        rw [show X.indicator (1 : ℕ → ℕ) = (pathSet f).indicator 1 by rw [hf],
          map_range_pathSet_indicator, eq_comm]
    simpa only [hset] using hΦ X
  · obtain ⟨T, -, hT, f, hf, rfl⟩ := Problem.mem_solutions_wkl.1 hY
    obtain rfl := encodeTree_injective hT
    rw [isPath_singletonPathTree_iff.1 hf]
    exact computesCharFun_oracle X

/-- Weak König's lemma strongly computably reduces to the Turing jump. -/
theorem wkl_strongComputableReducible_tj : Problem.wkl ≤_sc Problem.tj :=
  strongComputableReducible_iff.2 fun X hX =>
    ⟨X, by simp, TuringReducible.refl _, fun Y hY =>
      let ⟨S, hS, hSX⟩ := Problem.exists_mem_solutions_wkl_turingReducible_jump hX
      ⟨S, hS, (Problem.mem_solutions_tj.1 hY).symm ▸ hSX⟩⟩

private def natTreeOfBool (T : Set (List Bool)) : Set (List ℕ) :=
  List.map Bool.toNat '' T

private theorem isInfiniteTree_natTreeOfBool {T : Set (List Bool)} (hT : IsInfiniteBinaryTree T) :
    IsInfiniteTree (natTreeOfBool T) ∧ IsFinitelyBranching (natTreeOfBool T) := by
  have htree : IsTree (natTreeOfBool T) := isTree_iff.2 fun σ a ⟨w, hw, heq⟩ => by
    refine ⟨w.take σ.length, hT.isTree.mem_of_prefix (w.take_prefix σ.length) hw, ?_⟩
    simpa [List.map_take] using congrArg (List.take σ.length) heq
  have hinj : Function.Injective (List.map Bool.toNat) :=
    List.map_injective_iff.2 fun a b h => by cases a <;> cases b <;> simp at h ⊢
  have hfin : IsFinitelyBranching (natTreeOfBool T) :=
    isFinitelyBranching_iff.2 fun σ _ =>
      (Set.finite_range Bool.toNat).subset fun a ⟨w, _, heq⟩ => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 (heq ▸ (by simp : a ∈ σ ++ [a]))
        exact ⟨b, rfl⟩
  exact ⟨isInfiniteTree_iff.2 ⟨htree, hT.infinite.image hinj.injOn⟩, hfin⟩

private def natTreeOfBoolPred (q : ℕ × List ℕ) : Bool :=
  match Encodable.decode₂ (List ℕ) q.1 with
  | none => false
  | some σ =>
    σ.all (fun x => decide (x < 2)) &&
      decide (q.2[Encodable.encode (σ.map fun x => decide (x = 1))]? = some 1)

private theorem primrec_natTreeOfBoolPred : Primrec natTreeOfBoolPred := by
  have hmap : Primrec fun σ : List ℕ => σ.map fun x => decide (x = 1) :=
    Primrec.list_map Primrec.id ((Primrec.eq.comp Primrec.snd (Primrec.const 1)).decide).to₂
  have hbody : Primrec₂ fun (q : ℕ × List ℕ) (σ : List ℕ) =>
      σ.all (fun x => decide (x < 2)) &&
        decide (q.2[Encodable.encode (σ.map fun x => decide (x = 1))]? = some 1) :=
    (Primrec.and.comp
      (Primrec.list_all Primrec.snd
        ((Primrec.nat_lt.comp Primrec.snd (Primrec.const 2)).decide).to₂)
      ((Primrec.eq.comp
        (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.encode.comp (hmap.comp Primrec.snd)))
        (Primrec.const (some 1))).decide)).to₂
  refine (Primrec.option_casesOn ((Primrec.decode₂ (α := List ℕ)).comp Primrec.fst)
    (Primrec.const false) hbody).of_eq fun ⟨n, l⟩ => ?_
  unfold natTreeOfBoolPred
  cases Encodable.decode₂ (List ℕ) n <;> simp

private theorem setOf_natTreeOfBoolPred (T : Set (List Bool)) :
    {n | natTreeOfBoolPred (n,
      (List.range ((Encodable.decode₂ (List ℕ) n).elim 0
        fun σ => Encodable.encode (σ.map fun x => decide (x = 1)) + 1)).map
        ((encodeTree T).indicator 1)) = true} =
      encodeNatTree (natTreeOfBool T) := by
  classical
  ext n
  simp only [Set.mem_ofPred_eq, natTreeOfBoolPred, mem_encodeTree_iff_decode₂]
  cases hd : Encodable.decode₂ (List ℕ) n with
  | none => simp
  | some σ =>
    simp only [Option.elim_some, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      List.getElem?_map_range_indicator_eq_some_one_iff, Nat.lt_succ_self, true_and,
      encode_mem_encodeTree_iff]
    constructor
    · rintro ⟨hlt, hwT⟩
      refine ⟨σ.map fun x => decide (x = 1), hwT, ?_⟩
      clear hd hwT
      induction σ with
      | nil => rfl
      | cons x xs ih =>
        have hx : x < 2 := hlt x (by simp)
        have hih := ih (fun y hy => hlt y (by simp [hy]))
        match x, hx with | 0, _ => simp [hih] | 1, _ => simp [hih]
    · rintro ⟨w, hwT, hmap⟩
      subst hmap
      have hinv : (w.map Bool.toNat).map (fun x => decide (x = 1)) = w :=
        Function.LeftInverse.list_map (fun b => by cases b <;> rfl) w
      refine ⟨fun x hx => let ⟨b, _, hb⟩ := List.mem_map.1 hx; by cases b <;> simp [← hb], ?_⟩
      rwa [hinv]

/-- Weak König's lemma strongly Weihrauch-reduces to König's lemma. -/
theorem wkl_strongWeihrauchReducible_kl : Problem.wkl ≤_sW Problem.kl := by
  let b : ℕ → ℕ := fun n =>
    (Encodable.decode₂ (List ℕ) n).elim 0 fun σ =>
      Encodable.encode (σ.map fun x => decide (x = 1)) + 1
  have hmap_prim : Primrec fun σ : List ℕ => σ.map fun x => decide (x = 1) :=
    Primrec.list_map Primrec.id ((Primrec.eq.comp Primrec.snd (Primrec.const 1)).decide).to₂
  have hb : Primrec b :=
    (Primrec.option_casesOn (Primrec.decode₂ (α := List ℕ)) (Primrec.const 0)
      (Primrec.succ.comp (Primrec.encode.comp (hmap_prim.comp Primrec.snd))).to₂).of_eq fun n => by
        dsimp only [b]; cases Encodable.decode₂ (List ℕ) n <;> simp
  obtain ⟨Φ, hΦ⟩ :=
    exists_code_computesCharFun_answers_pred hb.to_comp primrec_natTreeOfBoolPred.to_comp
  obtain ⟨Ψ, hΨ⟩ := exists_code_computesCharFun_preimage
    (f := fun i : ℕ => Nat.pair i 1) (Primrec₂.natPair.comp Primrec.id (Primrec.const 1)).to_comp
  refine strongWeihrauchReducible_iff.2 ⟨Φ, Ψ, fun X hX => ?_⟩
  obtain ⟨T, hT, rfl⟩ := Problem.mem_instances_wkl.1 hX
  obtain ⟨hinf, hfin⟩ := isInfiniteTree_natTreeOfBool hT
  have hset := setOf_natTreeOfBoolPred T
  refine ⟨encodeNatTree (natTreeOfBool T),
    Problem.encodeNatTree_mem_instances_kl.2 ⟨hinf, hfin⟩,
    hset ▸ hΦ (encodeTree T), fun Y hY => ?_⟩
  obtain ⟨T', -, -, hT', f, hf, rfl⟩ := Problem.mem_solutions_kl.1 hY
  obtain rfl := encodeTree_injective hT'
  let g : ℕ → Bool := fun i => decide (f i = 1)
  have hg : IsPath g T := isPath_iff.2 fun k => by
    obtain ⟨w, hwT, heq⟩ := isPath_iff.1 hf k
    have hmap_eq := congrArg (List.map fun x => decide (x = 1)) heq
    have hinv : (w.map Bool.toNat).map (fun x => decide (x = 1)) = w :=
      Function.LeftInverse.list_map (fun b => by cases b <;> rfl) w
    rw [hinv] at hmap_eq
    have hinit : (Descriptive.Tree.initialSegment f k).map (fun x => decide (x = 1)) =
        Descriptive.Tree.initialSegment g k :=
      Descriptive.Tree.map_initialSegment (fun x => decide (x = 1)) f k
    rwa [← hinit, ← hmap_eq]
  have hpre : (fun i => Nat.pair i 1) ⁻¹' encodeNatPath f = pathSet g := by
    ext i
    simp [mem_encodeNatPath_iff, mem_pathSet_iff, g, eq_comm]
  exact ⟨pathSet g, Problem.pathSet_mem_solutions_wkl.2 ⟨hT, hg⟩,
    hpre ▸ hΨ (encodeNatPath f)⟩

private def witnessNodeCheck (l σ : List ℕ) : Bool :=
  (List.range σ.length).all fun i =>
    let a := σ.getD i 0
    let hnone := (List.range σ.length).all fun s => !Approximation.jumpApproximationList l s i
    let hleast := Approximation.jumpApproximationList l (a - 1) i &&
      (List.range (a - 1)).all fun t => !Approximation.jumpApproximationList l t i
    (decide (a = 0) && hnone) || (decide (a ≠ 0) && hleast)

private theorem primrec₂_witnessNodeCheck : Primrec₂ witnessNodeCheck := by
  have hentry : Primrec₂ fun (p : List ℕ × List ℕ) (i : ℕ) => p.2.getD i 0 :=
    ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  have hnone : Primrec₂ fun (p : List ℕ × List ℕ) (i : ℕ) =>
      (List.range p.2.length).all fun s => !Approximation.jumpApproximationList p.1 s i :=
    (Primrec.list_all
      (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.not.comp (Approximation.primrec_jumpApproximationList.comp
        ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
          (Primrec.snd.pair (Primrec.snd.comp Primrec.fst))))).to₂).to₂
  have hpred : Primrec₂ fun (p : List ℕ × List ℕ) (i : ℕ) => p.2.getD i 0 - 1 :=
    (Primrec.pred.comp hentry).to₂
  have hleast : Primrec₂ fun (p : List ℕ × List ℕ) (i : ℕ) =>
      Approximation.jumpApproximationList p.1 (p.2.getD i 0 - 1) i &&
      (List.range (p.2.getD i 0 - 1)).all fun t =>
        !Approximation.jumpApproximationList p.1 t i :=
    (Primrec.and.comp
      (Approximation.primrec_jumpApproximationList.comp
        ((Primrec.fst.comp Primrec.fst).pair (Primrec.pair hpred Primrec.snd)))
      (Primrec.list_all (Primrec.list_range.comp hpred)
        (Primrec.not.comp (Approximation.primrec_jumpApproximationList.comp
          ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
            (Primrec.snd.pair (Primrec.snd.comp Primrec.fst))))).to₂)).to₂
  have hbody : Primrec₂ fun (p : List ℕ × List ℕ) (i : ℕ) =>
      (decide (p.2.getD i 0 = 0) &&
        (List.range p.2.length).all fun s => !Approximation.jumpApproximationList p.1 s i) ||
      (decide (p.2.getD i 0 ≠ 0) &&
        (Approximation.jumpApproximationList p.1 (p.2.getD i 0 - 1) i &&
          (List.range (p.2.getD i 0 - 1)).all fun t =>
            !Approximation.jumpApproximationList p.1 t i)) :=
    (Primrec.or.comp
      (Primrec.and.comp ((Primrec.eq.comp hentry (Primrec.const 0)).decide) hnone)
      (Primrec.and.comp ((Primrec.eq.comp hentry (Primrec.const 0)).not.decide)
        hleast)).to₂
  exact (Primrec.list_all (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd))
    hbody).to₂

private theorem witnessNodeCheck_eq_true_iff {A : Set ℕ} {σ : List ℕ} {k : ℕ}
    (hk : σ.length + σ.sum ≤ k) :
    witnessNodeCheck ((List.range k).map (A.indicator 1)) σ = true ↔
      σ ∈ witnessCodeTree (fun p => A.jumpApproximationBool p.2 p.1) := by
  rw [mem_witnessCodeTree_iff_bounded]
  simp only [witnessNodeCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  refine forall₂_congr fun i hi => ?_
  have hget_le : σ.getD i 0 ≤ σ.sum := by
    simpa [List.getD_eq_getElem?_getD, hi] using List.le_sum_of_mem (List.getElem_mem hi)
  have hs_iff : ∀ s < σ.length,
      Approximation.jumpApproximationList ((List.range k).map (A.indicator 1)) s i =
        A.jumpApproximationBool s i :=
    fun s hs => Approximation.jumpApproximationList_range_map_indicator (by omega)
  have ha_eq :
      Approximation.jumpApproximationList ((List.range k).map (A.indicator 1))
        (σ.getD i 0 - 1) i = A.jumpApproximationBool (σ.getD i 0 - 1) i :=
    Approximation.jumpApproximationList_range_map_indicator (by omega)
  have ht_iff : ∀ t < σ.getD i 0 - 1,
      Approximation.jumpApproximationList ((List.range k).map (A.indicator 1)) t i =
        A.jumpApproximationBool t i :=
    fun t ht => Approximation.jumpApproximationList_range_map_indicator (by omega)
  simp only [ha_eq]
  constructor
  · rintro (⟨h0, hnone⟩ | ⟨hne, htr, hbef⟩)
    · exact Or.inl ⟨h0, fun s hs => by rw [← hs_iff s hs]; exact hnone s hs⟩
    · exact Or.inr ⟨hne, htr, fun t ht => by rw [← ht_iff t ht]; exact hbef t ht⟩
  · rintro (⟨h0, hnone⟩ | ⟨hne, htr, hbef⟩)
    · exact Or.inl ⟨h0, fun s hs => by rw [hs_iff s hs]; exact hnone s hs⟩
    · exact Or.inr ⟨hne, htr, fun t ht => by rw [ht_iff t ht]; exact hbef t ht⟩

/-- The Turing jump is strongly Weihrauch-reducible to König's lemma
[DM, Prop. 3.6.10; cf. S, III.7.2(3)]. -/
theorem tj_strongWeihrauchReducible_kl : Problem.tj ≤_sW Problem.kl := by
  let b : ℕ → ℕ := fun n => (Encodable.decode₂ (List ℕ) n).elim 0 fun σ => σ.length + σ.sum
  let p : ℕ × List ℕ → Bool := fun q =>
    (Encodable.decode₂ (List ℕ) q.1).elim false (witnessNodeCheck q.2)
  have hb : Primrec b :=
    (Primrec.option_casesOn (Primrec.decode₂ (α := List ℕ)) (Primrec.const 0)
      (Primrec.nat_add.comp (Primrec.list_length.comp Primrec.snd)
        (Primrec.list_sum Primrec.snd)).to₂).of_eq fun n => by
          dsimp only [b]; cases Encodable.decode₂ (List ℕ) n <;> simp
  have hp : Primrec p :=
    (Primrec.option_casesOn ((Primrec.decode₂ (α := List ℕ)).comp Primrec.fst) (Primrec.const false)
      (primrec₂_witnessNodeCheck.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).of_eq
        fun ⟨n, l⟩ => by dsimp only [p]; cases Encodable.decode₂ (List ℕ) n <;> simp
  obtain ⟨Φ, hΦ⟩ := exists_code_computesCharFun_answers_pred hb.to_comp hp.to_comp
  obtain ⟨c₀, hc₀⟩ := exists_code_computesCharFun_preimage
    (f := fun i : ℕ => Nat.pair i 0) (Primrec₂.natPair.comp Primrec.id (Primrec.const 0)).to_comp
  let jumpMat (A : Set ℕ) : ℕ × ℕ → Bool := fun q => A.jumpApproximationBool q.2 q.1
  refine strongWeihrauchReducible_iff.2 ⟨Φ, c₀.boolNot, fun A _ =>
    ⟨encodeNatTree (witnessCodeTree (jumpMat A)),
      Problem.encodeNatTree_mem_instances_kl.2
        ⟨isInfiniteTree_witnessCodeTree, isFinitelyBranching_witnessCodeTree⟩,
      ?_, fun Y hY => ⟨A.jump, Problem.mem_solutions_tj.2 rfl, ?_⟩⟩⟩
  · have hset : {n | p (n, (List.range (b n)).map (A.indicator 1)) = true} =
        encodeNatTree (witnessCodeTree (jumpMat A)) := by
      ext n
      simp only [Set.mem_ofPred_eq, p, b, mem_encodeTree_iff_decode₂]
      cases hd : Encodable.decode₂ (List ℕ) n with
      | none => simp
      | some σ => simp only [Option.elim_some, witnessNodeCheck_eq_true_iff le_rfl, jumpMat]
    simpa only [hset] using hΦ A
  · obtain ⟨T, -, -, hT, f, hf, rfl⟩ := Problem.mem_solutions_kl.1 hY
    obtain rfl := encodeTree_injective hT
    obtain rfl := isPath_witnessCodeTree_iff.1 hf
    have hcomp : ((fun i => Nat.pair i 0) ⁻¹' encodeNatPath (witnessCode (jumpMat A)))ᶜ =
        A.jump := by
      ext i
      rw [Set.mem_compl_iff, Set.mem_preimage, pair_mem_encodeNatPath_iff,
        ← ne_eq, witnessCode_ne_zero_iff, Set.mem_jump_iff_exists_jumpApproximationBool]
    simpa only [hcomp] using (hc₀ (encodeNatPath (witnessCode (jumpMat A)))).compl

/-- **König's lemma codes the jump** (Dzhafarov–Mummert, Proposition 3.6.10): relative to every
set `A`, there is an `A`-computable instance of `KL` each of whose solutions `Y` satisfies that
`Y ⊕ A` computes `A'`. -/
theorem Problem.kl_codesJump : Problem.kl.CodesJump :=
  codesJump_iff_tj_computableReducible.2
    tj_strongWeihrauchReducible_kl.weihrauchReducible.computableReducible

/-- König's lemma does not admit computable solutions. -/
theorem Problem.kl_not_admitsComputableSolutions : ¬Problem.kl.AdmitsComputableSolutions :=
  Problem.kl_codesJump.not_admitsComputableSolutions

/-- König's lemma does not admit low solutions. -/
theorem Problem.kl_not_admitsLowSolutions : ¬Problem.kl.AdmitsLowSolutions :=
  Problem.kl_codesJump.not_admitsLowSolutions

/-- König's lemma does not admit cone avoidance. -/
theorem Problem.kl_not_admitsConeAvoidance : ¬Problem.kl.AdmitsConeAvoidance :=
  Problem.kl_codesJump.not_admitsConeAvoidance

end BasicReductions

/-! ### `WKL * TJ ≤_sW KL` via alternating witness-code and binary-path tree -/

section CompProdToKL

private def approxJoinOracle (ans : ℕ → Option ℕ) (σ : List ℕ) (z : ℕ) : Option ℕ :=
  if z < σ.length then
    if z % 2 = 0 then ans z
    else some (if (σ.getD (z / 2) 0).unpair.1 ≠ 0 then 1 else 0)
  else none

private theorem approxJoinOracle_eq_of_eqOn {ans₁ ans₂ : ℕ → Option ℕ} {σ : List ℕ}
    (h : Set.EqOn ans₁ ans₂ (Set.Iio σ.length)) :
    approxJoinOracle ans₁ σ = approxJoinOracle ans₂ σ := by
  funext z
  unfold approxJoinOracle
  split_ifs with hz hpar
  · exact h hz
  · rfl
  · rfl
  · rfl

private theorem approxJoinOracle_eq_setAnswers {Z U : Set ℕ} {e : Code} {f : ℕ → ℕ} {L z : ℕ}
    (hf : ∀ i, (f i).unpair.1 = witnessCode (fun p => U.jumpApproximationBool p.2 p.1) i)
    (hz : z < L) :
    approxJoinOracle (Code.setAnswers (encodeCompProdInst Z U e))
      (Descriptive.Tree.initialSegment f L) z =
      Code.setAnswers ((Z.join U).join U.jump) z := by
  classical
  unfold approxJoinOracle
  rw [Descriptive.Tree.length_initialSegment, ite_eq_left hz, Code.setAnswers_apply]
  rcases Nat.mod_two_eq_zero_or_one z with hpar | hpar
  · simp only [hpar, ↓reduceIte, Code.setAnswers_apply, Option.some.injEq]
    have hz' : z = 2 * (z / 2) := by omega
    by_cases h : z / 2 ∈ Z.join U
    · rw [Set.indicator_of_mem (by rw [hz', two_mul_mem_encodeCompProdInst]; exact h),
          Set.indicator_of_mem (by rw [hz', Set.two_mul_mem_join]; exact h)]
    · rw [Set.indicator_of_notMem (by rw [hz', two_mul_mem_encodeCompProdInst]; exact h),
          Set.indicator_of_notMem (by rw [hz', Set.two_mul_mem_join]; exact h)]
  · simp only [hpar, one_ne_zero, ↓reduceIte, Code.setAnswers_apply, Option.some.injEq]
    have hz' : z = 2 * (z / 2) + 1 := by omega
    have hlt : z / 2 < L := by omega
    have hget : ((Descriptive.Tree.initialSegment f L).getD (z / 2) 0).unpair.1 =
        witnessCode (fun p => U.jumpApproximationBool p.2 p.1) (z / 2) := by
      rw [List.getD_eq_getElem _ _ (by simpa using hlt),
        Descriptive.Tree.getElem_initialSegment, hf]
    rw [hget]
    by_cases h : z / 2 ∈ U.jump
    · have hne : witnessCode (fun p => U.jumpApproximationBool p.2 p.1) (z / 2) ≠ 0 :=
        witnessCode_ne_zero_iff.2 (Set.mem_jump_iff_exists_jumpApproximationBool.1 h)
      rw [ite_eq_left hne,
        Set.indicator_of_mem (by rw [hz', Set.two_mul_add_one_mem_join]; exact h)]
      rfl
    · have heq0 : witnessCode (fun p => U.jumpApproximationBool p.2 p.1) (z / 2) = 0 :=
        witnessCode_eq_zero_iff.2 fun s =>
          Bool.eq_false_iff.2 fun htr =>
            h (Set.mem_jump_iff_exists_jumpApproximationBool.2 ⟨s, htr⟩)
      rw [ite_eq_right (not_not.2 heq0),
        Set.indicator_of_notMem (by rw [hz', Set.two_mul_add_one_mem_join]; exact h)]

private theorem approxJoinOracle_eqOn_append (ans : ℕ → Option ℕ) (σ : List ℕ) (x : ℕ) :
    Set.EqOn (approxJoinOracle ans σ) (approxJoinOracle ans (σ ++ [x])) (Set.Iio σ.length) := by
  intro z hz
  have hlt : z < σ.length := Set.mem_Iio.1 hz
  unfold approxJoinOracle
  rw [ite_eq_left hlt, ite_eq_left (by simp; omega : z < (σ ++ [x]).length)]
  by_cases hpar : z % 2 = 0
  · rw [ite_eq_left hpar, ite_eq_left hpar]
  · rw [ite_eq_right hpar, ite_eq_right hpar, List.getD_append σ [x] 0 (z / 2) (by omega)]

private def compProdNatTree (Z U : Set ℕ) (e : Code) : Set (List ℕ) :=
  {σ | (σ.map fun x => x.unpair.1) ∈ witnessCodeTree (fun p => U.jumpApproximationBool p.2 p.1) ∧
    (∀ i < σ.length, (σ.getD i 0).unpair.2 < 2) ∧
    ∀ k ≤ σ.length, ∀ d,
      Code.evaln (approxJoinOracle (Code.setAnswers (encodeCompProdInst Z U e)) σ) σ.length e
        (Encodable.encode ((σ.take k).map fun x => decide (x.unpair.2 = 1))) = some d →
      d.output = 1}

private theorem isTree_compProdNatTree (Z U : Set ℕ) (e : Code) :
    IsTree (compProdNatTree Z U e) := by
  refine isTree_iff.2 fun σ x ⟨hw, hb, hev⟩ => ⟨?_, ?_, ?_⟩
  · rw [List.map_append, List.map_singleton] at hw
    exact isTree_iff.1 isTree_witnessCodeTree hw
  · intro i hi
    have := hb i (by simp; omega)
    rwa [List.getD_append σ [x] 0 i hi] at this
  · intro k hk d hd
    have hd' : Code.evaln (approxJoinOracle (Code.setAnswers (encodeCompProdInst Z U e)) (σ ++ [x]))
        (σ ++ [x]).length e
        (Encodable.encode (((σ ++ [x]).take k).map fun y => decide (y.unpair.2 = 1))) = some d := by
      rw [List.take_append_of_le_length hk]
      exact Code.evaln_mono (by simp)
        (Code.evaln_eq_some_of_eqOn hd fun z hz =>
          approxJoinOracle_eqOn_append _ _ _ ((Set.mem_Iio.1 hz).trans_le (Code.evaln_use_le hd)))
    exact hev k (by simp; omega) d hd'

private theorem isFinitelyBranching_compProdNatTree (Z U : Set ℕ) (e : Code) :
    IsFinitelyBranching (compProdNatTree Z U e) := by
  refine isFinitelyBranching_iff.2 fun σ hσ => ?_
  have hB := isFinitelyBranching_iff.1
    (isFinitelyBranching_witnessCodeTree (b := fun p => U.jumpApproximationBool p.2 p.1))
    (σ.map fun x => x.unpair.1) hσ.1
  refine ((hB.prod (Set.finite_lt_nat 2)).image fun p : ℕ × ℕ => Nat.pair p.1 p.2).subset ?_
  rintro x ⟨hw, hb, -⟩
  refine ⟨(x.unpair.1, x.unpair.2), ⟨?_, ?_⟩, Nat.pair_unpair x⟩
  · simpa [List.map_append] using hw
  · have := hb σ.length (by simp)
    simpa [List.getD_append_right] using this

private theorem isPath_compProdNatTree_of_isPath {Z U : Set ℕ} {e : Code} {T : Set (List Bool)}
    (he : ComputesCharFun ((Z.join U).join U.jump).oracle e (encodeTree T))
    {g : ℕ → Bool} (hg : IsPath g T) :
    IsNatPath
      (fun i => Nat.pair (witnessCode (fun p => U.jumpApproximationBool p.2 p.1) i) (g i).toNat)
      (compProdNatTree Z U e) := by
  let f : ℕ → ℕ := fun i =>
    Nat.pair (witnessCode (fun p => U.jumpApproximationBool p.2 p.1) i) (g i).toNat
  have hf1 : ∀ i, (f i).unpair.1 = witnessCode (fun p => U.jumpApproximationBool p.2 p.1) i :=
    fun i => by simp [f]
  have hset : ∀ z y, Code.setAnswers ((Z.join U).join U.jump) z = some y ↔
      y ∈ ((Z.join U).join U.jump).oracle z := fun z y => by
    rw [Code.setAnswers_apply, Set.oracle_apply, Option.some.injEq, Part.mem_some_iff, eq_comm]
  refine isPath_iff.2 fun L => ⟨?_, ?_, ?_⟩
  · rw [Descriptive.Tree.map_initialSegment]
    simpa only [Function.comp_def, Nat.unpair_pair] using isPath_iff.1 isPath_witnessCode L
  · intro i hi
    rw [Descriptive.Tree.length_initialSegment] at hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi), Descriptive.Tree.getElem_initialSegment]
    simp only [Nat.unpair_pair]
    cases g i <;> decide
  · intro k hk d hd
    rw [Descriptive.Tree.length_initialSegment] at hk hd
    rw [Descriptive.Tree.take_initialSegment, Nat.min_eq_left hk,
      Descriptive.Tree.map_initialSegment] at hd
    have hbit : ((fun x : ℕ => decide (x.unpair.2 = 1)) ∘ f) = g := funext fun i => by
      cases hgi : g i <;> simp [f, hgi]
    rw [hbit] at hd
    have hd' : Code.evaln (Code.setAnswers ((Z.join U).join U.jump)) L e
        (Encodable.encode (Descriptive.Tree.initialSegment g k)) = some d :=
      Code.evaln_eq_some_of_eqOn hd fun z hz =>
        approxJoinOracle_eq_setAnswers hf1 ((Set.mem_Iio.1 hz).trans_le (Code.evaln_use_le hd))
    have hmem := Code.evaln_sound hd' fun z _ y hzy => (hset z y).1 hzy
    rw [computesCharFun_iff.1 he, Set.oracle_apply, Part.mem_some_iff] at hmem
    rw [hmem, Set.indicator_of_mem (by rw [encodeTree_def]; exact ⟨_, isPath_iff.1 hg k, rfl⟩)]
    rfl

private theorem exists_isPath_of_isNatPath_compProdNatTree {Z U : Set ℕ} {e : Code}
    {T : Set (List Bool)}
    (he : ComputesCharFun ((Z.join U).join U.jump).oracle e (encodeTree T))
    {f : ℕ → ℕ} (hf : IsNatPath f (compProdNatTree Z U e)) :
    (∀ i, (f i).unpair.1 = witnessCode (fun p => U.jumpApproximationBool p.2 p.1) i) ∧
    (∀ i, (f i).unpair.2 < 2) ∧
    IsPath (fun i => decide ((f i).unpair.2 = 1)) T := by
  have hwpath : IsNatPath (fun i => (f i).unpair.1)
      (witnessCodeTree (fun p => U.jumpApproximationBool p.2 p.1)) :=
    isPath_iff.2 fun L => by
      have := (isPath_iff.1 hf L).1
      rwa [Descriptive.Tree.map_initialSegment] at this
  have hf1 : ∀ i, (f i).unpair.1 = witnessCode (fun p => U.jumpApproximationBool p.2 p.1) i :=
    congrFun (isPath_witnessCodeTree_iff.1 hwpath)
  have hf2 : ∀ i, (f i).unpair.2 < 2 := fun i => by
    have := (isPath_iff.1 hf (i + 1)).2.1 i (by simp)
    rwa [List.getD_eq_getElem _ _ (by simp), Descriptive.Tree.getElem_initialSegment] at this
  let g : ℕ → Bool := fun i => decide ((f i).unpair.2 = 1)
  have hset : ∀ z y, Code.setAnswers ((Z.join U).join U.jump) z = some y ↔
      y ∈ ((Z.join U).join U.jump).oracle z := fun z y => by
    rw [Code.setAnswers_apply, Set.oracle_apply, Option.some.injEq, Part.mem_some_iff, eq_comm]
  refine ⟨hf1, hf2, isPath_iff.2 fun k => ?_⟩
  have hmem : (encodeTree T).indicator 1 (Encodable.encode (Descriptive.Tree.initialSegment g k)) ∈
      Code.eval ((Z.join U).join U.jump).oracle e
        (Encodable.encode (Descriptive.Tree.initialSegment g k)) := by
    rw [computesCharFun_iff.1 he, Set.oracle_apply]; exact Part.mem_some _
  obtain ⟨fuel, d, hd, hdout⟩ := (Code.mem_eval_iff_exists_evaln hset).1 hmem
  let L := max k fuel
  have hd' : Code.evaln (approxJoinOracle (Code.setAnswers (encodeCompProdInst Z U e))
      (Descriptive.Tree.initialSegment f L)) L e
      (Encodable.encode (((Descriptive.Tree.initialSegment f L).take k).map
        fun x => decide (x.unpair.2 = 1))) = some d := by
    rw [Descriptive.Tree.take_initialSegment, Nat.min_eq_left (le_max_left k fuel),
      Descriptive.Tree.map_initialSegment]
    exact Code.evaln_mono (le_max_right k fuel)
      (Code.evaln_eq_some_of_eqOn hd fun z hz =>
        (approxJoinOracle_eq_setAnswers hf1
          (((Set.mem_Iio.1 hz).trans_le (Code.evaln_use_le hd)).trans_le
            (le_max_right k fuel))).symm)
  have hout : d.output = 1 :=
    (isPath_iff.1 hf L).2.2 k (by simp [L]) d (by simpa using hd')
  have hval : (encodeTree T).indicator 1
      (Encodable.encode (Descriptive.Tree.initialSegment g k)) = 1 :=
    hdout.symm.trans hout
  exact encode_mem_encodeTree_iff.1 ((Set.indicator_eq_one_iff_mem ℕ).1 hval)

private theorem primrec₂_approxJoinOracle_getElem? :
    Primrec₂ fun (p : List ℕ × List ℕ) (z : ℕ) => approxJoinOracle (fun w => p.1[w]?) p.2 z := by
  have hlt : PrimrecPred fun p : (List ℕ × List ℕ) × ℕ => p.2 < p.1.2.length :=
    Primrec.nat_lt.comp Primrec.snd (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))
  have heven : PrimrecPred fun p : (List ℕ × List ℕ) × ℕ => p.2 % 2 = 0 :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)
  have hleft : Primrec fun p : (List ℕ × List ℕ) × ℕ => p.1.1[p.2]? :=
    Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hne : PrimrecPred fun p : (List ℕ × List ℕ) × ℕ =>
      (p.1.2.getD (p.2 / 2) 0).unpair.1 ≠ 0 :=
    (Primrec.eq.comp
      (Primrec.fst.comp (Primrec.unpair.comp
        ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst)
          (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)))))
      (Primrec.const 0)).not
  have hright : Primrec fun p : (List ℕ × List ℕ) × ℕ =>
      some (if (p.1.2.getD (p.2 / 2) 0).unpair.1 ≠ 0 then 1 else 0) :=
    Primrec.option_some.comp (Primrec.ite hne (Primrec.const 1) (Primrec.const 0))
  refine (Primrec.ite hlt (Primrec.ite heven hleft hright) (Primrec.const none)).to₂.of_eq
    fun ⟨l, σ⟩ z => rfl

private def compProdEvalCheck (l σ : List ℕ) (c : ℕ) : Bool :=
  (List.range (σ.length + 1)).all fun k =>
    match Code.evaln (approxJoinOracle (fun z => l[z]?) σ) σ.length (Code.ofNatCode c)
        (Encodable.encode ((σ.take k).map fun x => decide (x.unpair.2 = 1))) with
    | none => true
    | some d => decide (d.output = 1)

private theorem primrec_compProdEvalCheck :
    Primrec fun p : (List ℕ × List ℕ) × ℕ => compProdEvalCheck p.1.1 p.1.2 p.2 := by
  have hofNat : Primrec Code.ofNatCode := by
    rw [← Code.ofNatCode_eq]
    exact Primrec.ofNat Code
  have heval : Primrec fun q : ((List ℕ × List ℕ) × ℕ) × ℕ =>
      Code.evaln (approxJoinOracle (fun z => q.1.1.1[z]?) q.1.1.2) q.1.1.2.length
        (Code.ofNatCode q.1.2)
        (Encodable.encode ((q.1.1.2.take q.2).map fun x => decide (x.unpair.2 = 1))) :=
    (Code.primrec_evaln primrec₂_approxJoinOracle_getElem?).comp <|
      (Primrec.fst.comp Primrec.fst).pair <|
        (Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair <|
          (hofNat.comp (Primrec.snd.comp Primrec.fst)).pair <|
            Primrec.encode.comp <|
              Primrec.list_map
                (Primrec.list_take.comp Primrec.snd
                  (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
                ((Primrec.eq.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
                  (Primrec.const 1)).decide).to₂
  have hbody : Primrec₂ fun (p : (List ℕ × List ℕ) × ℕ) (k : ℕ) =>
      match Code.evaln (approxJoinOracle (fun z => p.1.1[z]?) p.1.2) p.1.2.length
          (Code.ofNatCode p.2)
          (Encodable.encode ((p.1.2.take k).map fun x => decide (x.unpair.2 = 1))) with
      | none => true
      | some d => decide (d.output = 1) :=
    (Primrec.option_casesOn heval (Primrec.const true)
      ((Primrec.eq.comp (Code.Halt.primrec_output.comp Primrec.snd)
        (Primrec.const 1)).decide).to₂).to₂.of_eq fun p k => by
          cases Code.evaln (approxJoinOracle (fun z => p.1.1[z]?) p.1.2) p.1.2.length
            (Code.ofNatCode p.2)
            (Encodable.encode ((p.1.2.take k).map fun x => decide (x.unpair.2 = 1))) <;> simp
  exact Primrec.list_all
    (Primrec.list_range.comp
      (Primrec.succ.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))))
    hbody

private def compProdTreeStep (q : ℕ × ℕ × List ℕ) : Option Bool :=
  match Encodable.decode₂ (List ℕ) q.1 with
  | none => some false
  | some σ =>
    if σ.length + (σ.map fun x => x.unpair.1).sum ≤ q.2.1 / 4 then
      (findCompProdInstCode q.2.2).map fun c =>
        witnessNodeCheck (compProdInstInnerPrefix q.2.2) (σ.map fun x => x.unpair.1) &&
        (σ.all fun x => decide (x.unpair.2 < 2)) &&
        compProdEvalCheck q.2.2 σ c
    else none

private theorem primrec_compProdTreeStep : Primrec compProdTreeStep := by
  have hM : Primrec₂ fun (_ : ℕ × ℕ × List ℕ) (σ : List ℕ) =>
      σ.length + (σ.map fun x => x.unpair.1).sum :=
    (Primrec.nat_add.comp (Primrec.list_length.comp Primrec.snd)
      (Primrec.list_sum (Primrec.list_map Primrec.snd
        (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).to₂))).to₂
  have hfind : Primrec₂ fun (q : ℕ × ℕ × List ℕ) (_ : List ℕ) =>
      findCompProdInstCode q.2.2 :=
    (primrec_findCompProdInstCode.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).to₂
  have hwit : Primrec fun p : (ℕ × ℕ × List ℕ) × List ℕ =>
      witnessNodeCheck (compProdInstInnerPrefix p.1.2.2) (p.2.map fun x => x.unpair.1) :=
    primrec₂_witnessNodeCheck.comp
      (primrec_compProdInstInnerPrefix.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.list_map Primrec.snd
        (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).to₂)
  have hbit : Primrec fun p : (ℕ × ℕ × List ℕ) × List ℕ =>
      p.2.all fun x => decide (x.unpair.2 < 2) :=
    Primrec.list_all Primrec.snd
      ((Primrec.nat_lt.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
        (Primrec.const 2)).decide).to₂
  have hcheck : Primrec₂ fun (p : (ℕ × ℕ × List ℕ) × List ℕ) (c : ℕ) =>
      witnessNodeCheck (compProdInstInnerPrefix p.1.2.2) (p.2.map fun x => x.unpair.1) &&
      (p.2.all fun x => decide (x.unpair.2 < 2)) &&
      compProdEvalCheck p.1.2.2 p.2 c :=
    (Primrec.and.comp
      (Primrec.and.comp (hwit.comp Primrec.fst) (hbit.comp Primrec.fst))
      (primrec_compProdEvalCheck.comp
        (((Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
          (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))).to₂
  have hbranch : Primrec₂ fun (q : ℕ × ℕ × List ℕ) (σ : List ℕ) =>
      if σ.length + (σ.map fun x => x.unpair.1).sum ≤ q.2.1 / 4 then
        (findCompProdInstCode q.2.2).map fun c =>
          witnessNodeCheck (compProdInstInnerPrefix q.2.2) (σ.map fun x => x.unpair.1) &&
          (σ.all fun x => decide (x.unpair.2 < 2)) &&
          compProdEvalCheck q.2.2 σ c
      else none :=
    (Primrec.ite
      (Primrec.nat_le.comp hM (Primrec.nat_div.comp
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 4)))
      (Primrec.option_map hfind hcheck) (Primrec.const none)).to₂
  refine (Primrec.option_casesOn ((Primrec.decode₂ (α := List ℕ)).comp Primrec.fst)
    (Primrec.const (some false)) hbranch).of_eq fun ⟨n, k, l⟩ => ?_
  dsimp only [compProdTreeStep]
  cases Encodable.decode₂ (List ℕ) n <;> simp

private theorem compProdTreeNode_iff {Z U : Set ℕ} {e : Code} {σ : List ℕ} {k : ℕ}
    (hM : σ.length + (σ.map fun x => x.unpair.1).sum ≤ k / 4) :
    (witnessNodeCheck
        (compProdInstInnerPrefix ((List.range k).map ((encodeCompProdInst Z U e).indicator 1)))
        (σ.map fun x => x.unpair.1) &&
      (σ.all fun x => decide (x.unpair.2 < 2)) &&
      compProdEvalCheck ((List.range k).map ((encodeCompProdInst Z U e).indicator 1)) σ
        e.encodeCode) = true ↔ σ ∈ compProdNatTree Z U e := by
  rw [compProdInstInnerPrefix_range_map_indicator]
  have hw := witnessNodeCheck_eq_true_iff (A := U) (σ := σ.map fun x => x.unpair.1)
    (k := k / 4) (by simpa using hM)
  have hbit : (σ.all fun x => decide (x.unpair.2 < 2)) = true ↔
      ∀ i < σ.length, (σ.getD i 0).unpair.2 < 2 := by
    simp only [List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun h i hi => by
        simpa [List.getD_eq_getElem?_getD, hi] using h σ[i] (List.getElem_mem hi),
      fun h x hx => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        simpa [List.getD_eq_getElem?_getD, hi] using h i hi⟩
  have hev : compProdEvalCheck ((List.range k).map ((encodeCompProdInst Z U e).indicator 1)) σ
        e.encodeCode = true ↔
      ∀ j ≤ σ.length, ∀ d,
        Code.evaln (approxJoinOracle (Code.setAnswers (encodeCompProdInst Z U e)) σ) σ.length e
          (Encodable.encode ((σ.take j).map fun x => decide (x.unpair.2 = 1))) = some d →
        d.output = 1 := by
    simp only [compProdEvalCheck, List.all_eq_true, List.mem_range, Nat.lt_succ_iff,
      Code.ofNatCode_encodeCode]
    refine forall₂_congr fun j _ => ?_
    have hor : approxJoinOracle
        (fun z => ((List.range k).map ((encodeCompProdInst Z U e).indicator 1))[z]?) σ =
        approxJoinOracle (Code.setAnswers (encodeCompProdInst Z U e)) σ :=
      approxJoinOracle_eq_of_eqOn fun z hz => by
        rw [List.getElem?_map, List.getElem?_range (by have := Set.mem_Iio.1 hz; omega),
          Option.map_some, Code.setAnswers_apply]
    rw [hor]
    cases Code.evaln (approxJoinOracle (Code.setAnswers (encodeCompProdInst Z U e)) σ) σ.length e
        (Encodable.encode ((σ.take j).map fun x => decide (x.unpair.2 = 1))) <;> simp
  simp only [Bool.and_eq_true, hw, hbit, hev, compProdNatTree, Set.mem_ofPred_eq, and_assoc]

private theorem compProdTreeStep_iff {Z U : Set ℕ} {e : Code} {n : ℕ} :
    ((∃ k b, compProdTreeStep
        (n, k, (List.range k).map ((encodeCompProdInst Z U e).indicator 1)) = some b) ∧
      ∀ k b, compProdTreeStep
        (n, k, (List.range k).map ((encodeCompProdInst Z U e).indicator 1)) = some b →
        (b = true ↔ n ∈ encodeNatTree (compProdNatTree Z U e))) := by
  rw [mem_encodeTree_iff_decode₂]
  cases hd : Encodable.decode₂ (List ℕ) n with
  | none =>
    refine ⟨⟨0, false, by simp [compProdTreeStep, hd]⟩, fun k b hb => ?_⟩
    simp [compProdTreeStep, hd] at hb
    simp [hb]
  | some σ =>
    constructor
    · let M := σ.length + (σ.map fun x => x.unpair.1).sum
      let k := max (4 * M) (2 * e.encodeCode + 2)
      have hfind := (findCompProdInstCode_range_map_indicator_eq_some_iff
        (Z := Z) (U := U) (e := e) (k := k)).2 ⟨rfl, by omega⟩
      refine ⟨k,
        witnessNodeCheck
          (compProdInstInnerPrefix ((List.range k).map ((encodeCompProdInst Z U e).indicator 1)))
          (σ.map fun x => x.unpair.1) &&
        (σ.all fun x => decide (x.unpair.2 < 2)) &&
        compProdEvalCheck ((List.range k).map ((encodeCompProdInst Z U e).indicator 1)) σ
          e.encodeCode, ?_⟩
      dsimp only [compProdTreeStep]
      rw [hd]
      dsimp only
      rw [ite_eq_left (by omega : M ≤ k / 4), hfind, Option.map_some]
    · intro k b hb
      dsimp only [compProdTreeStep] at hb
      rw [hd] at hb
      dsimp only at hb
      split_ifs at hb with hM
      · simp only [Option.map_eq_some_iff] at hb
        obtain ⟨c, hfind, rfl⟩ := hb
        obtain ⟨rfl, -⟩ := findCompProdInstCode_range_map_indicator_eq_some_iff.1 hfind
        exact compProdTreeNode_iff hM

private def decodeCompProdPathOpt (q : ℕ × ℕ × List ℕ) : Option Bool :=
  ((List.range q.2.1).find? fun v => decide (q.2.2[Nat.pair (q.1 / 2) v]? = some 1)).map
    fun v => if q.1 % 2 = 0 then decide (v.unpair.1 ≠ 0) else decide (v.unpair.2 = 1)

private theorem primrec_decodeCompProdPathOpt : Primrec decodeCompProdPathOpt :=
  Primrec.option_map
    (Primrec.list_find? (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd))
      ((Primrec.eq.comp
        (Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
          (Primrec₂.natPair.comp
            (Primrec.nat_div.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 2))
            Primrec.snd))
        (Primrec.const (some 1))).decide).to₂)
    (Primrec.ite
      (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 2))
        (Primrec.const 0))
      ((Primrec.eq.comp
        (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)) (Primrec.const 0)).not.decide)
      ((Primrec.eq.comp
        (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)) (Primrec.const 1)).decide))

/-- `WKL * TJ` strongly Weihrauch-reduces to König's lemma. -/
theorem wkl_compProd_tj_strongWeihrauchReducible_kl :
    Problem.wkl * Problem.tj ≤_sW Problem.kl := by
  classical
  obtain ⟨Φ, hΦ⟩ :=
    exists_code_computesCharFun_of_total_sound_answers primrec_compProdTreeStep.to_comp
  obtain ⟨Ψ, hΨ⟩ :=
    exists_code_computesCharFun_of_total_sound_answers primrec_decodeCompProdPathOpt.to_comp
  refine strongWeihrauchReducible_iff.2 ⟨Φ, Ψ, fun X hX => ?_⟩
  obtain ⟨Z, U, e, rfl, -, hall⟩ := Problem.mem_instances_compProd.1 hX
  obtain ⟨W, hW, he⟩ := hall U.jump (Problem.mem_solutions_tj.2 rfl)
  obtain ⟨T, hT, rfl⟩ := Problem.mem_instances_wkl.1 hW
  obtain ⟨g₀, hg₀⟩ := hT.exists_isPath_of_finite
  have hinf : IsInfiniteTree (compProdNatTree Z U e) :=
    isInfiniteTree_iff.2 ⟨isTree_compProdNatTree Z U e,
      (isPath_compProdNatTree_of_isPath he hg₀).infinite⟩
  refine ⟨encodeNatTree (compProdNatTree Z U e),
    Problem.encodeNatTree_mem_instances_kl.2
      ⟨hinf, isFinitelyBranching_compProdNatTree Z U e⟩,
    hΦ _ _ fun _ => compProdTreeStep_iff, fun Y hY => ?_⟩
  obtain ⟨T', -, -, hT', f, hf, rfl⟩ := Problem.mem_solutions_kl.1 hY
  obtain rfl := encodeTree_injective hT'
  obtain ⟨hf1, -, hg⟩ := exists_isPath_of_isNatPath_compProdNatTree he hf
  let g : ℕ → Bool := fun i => decide ((f i).unpair.2 = 1)
  refine ⟨U.jump.join (pathSet g),
    Problem.join_mem_solutions_compProd.2 ⟨hall, Problem.mem_solutions_tj.2 rfl,
      encodeTree T, Problem.encodeTree_mem_instances_wkl.2 hT, he,
      Problem.pathSet_mem_solutions_wkl.2 ⟨hT, hg⟩⟩,
    hΨ _ _ fun m => ?_⟩
  refine ⟨?_, fun k b hb => ?_⟩
  · let k := max (Nat.pair (m / 2) (f (m / 2)) + 1) (f (m / 2) + 1)
    have hfnd := (find?_encodeNatPath_eq_some_iff f (m / 2) k k (f (m / 2))).2
      ⟨rfl, by omega, by omega⟩
    refine ⟨k,
      if m % 2 = 0 then decide ((f (m / 2)).unpair.1 ≠ 0) else decide ((f (m / 2)).unpair.2 = 1),
      ?_⟩
    dsimp only [decodeCompProdPathOpt]
    rw [hfnd, Option.map_some]
  · simp only [decodeCompProdPathOpt, Option.map_eq_some_iff] at hb
    obtain ⟨v, hfnd, rfl⟩ := hb
    obtain ⟨rfl, -, -⟩ := (find?_encodeNatPath_eq_some_iff f (m / 2) k k v).1 hfnd
    rw [Set.mem_join]
    rcases Nat.mod_two_eq_zero_or_one m with hpar | hpar
    · simp only [hpar, ↓reduceIte, zero_ne_one, false_and, or_false, true_and, decide_eq_true_eq,
        hf1, witnessCode_ne_zero_iff, ← Set.mem_jump_iff_exists_jumpApproximationBool]
    · simp [hpar, mem_pathSet_iff, g]

/-- **Exact strong Weihrauch degree of König's lemma**: `KL ≡_sW WKL * TJ`
(cf. Brattka–Rakotoniaina; Brattka–Gherardi–Pauly). -/
theorem kl_strongWeihrauchEquivalent_wkl_compProd_tj :
    Problem.kl ≡_sW Problem.wkl * Problem.tj :=
  ⟨kl_strongWeihrauchReducible_wkl_compProd_tj, wkl_compProd_tj_strongWeihrauchReducible_kl⟩

end CompProdToKL

/-! ### Computable and `ω`-model equivalences and separations -/

/-- König's lemma and the Turing jump are `ω`-model equivalent: every jump ideal is a Scott set
and therefore satisfies `WKL * TJ` and `KL`, while `TJ ≤_sW KL`. -/
theorem kl_omegaModelEquivalent_tj : Problem.kl ≡_ω Problem.tj := by
  refine ⟨omegaModelReducible_iff.2 fun S hS htj => ?_,
    tj_strongWeihrauchReducible_kl.weihrauchReducible.computableReducible.omegaModelReducible⟩
  have hJ : IsJumpIdeal S := (modelsProblem_tj_iff_isJumpIdeal hS).1 htj
  have hWKL : ModelsProblem S Problem.wkl := (modelsProblem_wkl_iff_isScottSet hS).2 hJ.isScottSet
  have hkl : Problem.kl ≤_ω Problem.wkl * Problem.tj :=
    (kl_strongWeihrauchReducible_wkl_compProd_tj.weihrauchReducible).computableReducible
      |>.omegaModelReducible
  exact omegaModelReducible_iff.1 hkl S hS (modelsProblem_compProd hS hWKL htj)

/-- König's lemma is not computably reducible to the Turing jump: applying `WKL * TJ ≤_sW KL` to
a `∅'`-computable Kleene tree with no `∅'`-computable branch gives a contradiction. -/
theorem kl_not_computableReducible_tj : ¬ (Problem.kl ≤_c Problem.tj) := by
  intro h
  have hred : Problem.wkl * Problem.tj ≤_c Problem.tj :=
    wkl_compProd_tj_strongWeihrauchReducible_kl.weihrauchReducible.computableReducible.trans h
  obtain ⟨T', hinf, hTc, hno⟩ :=
    exists_turingReducible_infinite_tree_bool_not_turingReducible_branch (∅ : Set ℕ).jump
  let T : Set (List Bool) := (T' : Set (List Bool))
  have hT : IsInfiniteBinaryTree T := isInfiniteTree_iff.2 ⟨isTree_def.2 T'.prop, hinf⟩
  obtain ⟨cT, hcT⟩ := Code.turingReducible_iff_exists_code.1 (encodeTree_def (T := T) ▸ hTc)
  obtain ⟨cR, hcR⟩ := exists_code_computesCharFun_join_right
  let e : Code := cT.subst cR
  have he : ComputesCharFun (((∅ : Set ℕ).join ∅).join (∅ : Set ℕ).jump).oracle e (encodeTree T) :=
    (hcR _ _).subst (computesCharFun_iff.2 hcT)
  have hall : ∀ Y ∈ Problem.tj.solutions ∅, ∃ W ∈ Problem.wkl.instances,
      ComputesCharFun (((∅ : Set ℕ).join ∅).join Y).oracle e W := fun Y hY => by
    rw [Problem.mem_solutions_tj.1 hY]
    exact ⟨encodeTree T, Problem.encodeTree_mem_instances_wkl.2 hT, he⟩
  let X := encodeCompProdInst ∅ ∅ e
  have hX : X ∈ (Problem.wkl * Problem.tj).instances :=
    Problem.encodeCompProdInst_mem_instances_compProd.2 ⟨by simp, hall⟩
  obtain ⟨X', -, hX'X, hback⟩ := computableReducible_iff.1 hred X hX
  obtain ⟨S, hS, hSred⟩ := hback X'.jump (Problem.mem_solutions_tj.2 rfl)
  obtain ⟨Z', U', e', heq, -, Y, hY, W, -, he', V, hV, rfl⟩ := Problem.mem_solutions_compProd.1 hS
  obtain ⟨rfl, rfl, rfl⟩ := encodeCompProdInst_inj.1 heq
  rw [Problem.mem_solutions_tj.1 hY] at he' hSred
  obtain rfl : W = encodeTree T := he'.unique he
  obtain ⟨T₁, -, hT₁, g, hg, rfl⟩ := Problem.mem_solutions_wkl.1 hV
  obtain rfl := encodeTree_injective hT₁
  have hXcomp : TuringReducible X.oracle (∅ : Set ℕ).oracle := by
    dsimp only [X]
    rw [encodeCompProdInst_def]
    exact Set.join_turingReducible
      (Set.join_turingReducible (TuringReducible.refl _) (TuringReducible.refl _))
      ((Set.turingReducible_empty_iff {e.encodeCode}).2
        (Primrec.eq.comp Primrec.id (Primrec.const e.encodeCode)).computablePred)
  have hX'j : TuringReducible X'.jump.oracle (∅ : Set ℕ).jump.oracle :=
    Set.turingReducible_jump_jump (hX'X.trans hXcomp)
  have hgj : TuringReducible (pathSet g).oracle (∅ : Set ℕ).jump.oracle :=
    Set.turingReducible_join_right.trans
      (hSred.trans (Set.join_turingReducible (hXcomp.trans (Set.turingReducible_jump _)) hX'j))
  exact hno g ((isPath_iff_isBranch hT.isTree).1 hg) (pathSet_def g ▸ hgj)

/-- Weak König's lemma does not `ω`-model reduce to the identity problem (`REC` is not a Scott
set). -/
theorem not_wkl_omegaModelReducible_id : ¬ (Problem.wkl ≤_ω Problem.id) := fun h =>
  not_isScottSet_REC ((modelsProblem_wkl_iff_isScottSet isTuringIdeal_REC).1
    (omegaModelReducible_iff.1 h REC isTuringIdeal_REC (modelsProblem_id REC)))

/-- The Turing jump does not `ω`-model reduce to weak König's lemma (low Scott sets avoid
`∅'`). -/
theorem not_tj_omegaModelReducible_wkl : ¬ (Problem.tj ≤_ω Problem.wkl) := by
  intro h
  obtain ⟨S, hS, hlow⟩ := exists_low_scottSet
  have htj := omegaModelReducible_iff.1 h S hS.toIsTuringIdeal
    ((modelsProblem_wkl_iff_isScottSet hS.toIsTuringIdeal).2 hS)
  exact Set.not_low_jump ∅ (hlow _ (modelsProblem_tj_iff.1 htj ∅ hS.empty_mem))

/-- König's lemma does not `ω`-model reduce to weak König's lemma. -/
theorem not_kl_omegaModelReducible_wkl : ¬ (Problem.kl ≤_ω Problem.wkl) := fun h =>
  not_tj_omegaModelReducible_wkl (kl_omegaModelEquivalent_tj.2.trans h)

/-- König's lemma does not computably reduce to weak König's lemma. -/
theorem not_kl_computableReducible_wkl : ¬ (Problem.kl ≤_c Problem.wkl) := fun h =>
  not_kl_omegaModelReducible_wkl h.omegaModelReducible

end TauCeti.ReverseMathematics
