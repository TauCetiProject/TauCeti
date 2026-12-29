/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Problem.KonigLemma.UnaryTree
public import TauCeti.SecondOrderArithmetic.OmegaModels.JumpIdeal
import Mathlib.Data.List.GetD
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.SingleOracle.Evaln
import TauCeti.Computability.SingleOracle.Primrec
import TauCeti.SecondOrderArithmetic.OmegaModels.ConeAvoidance
import TauCeti.SecondOrderArithmetic.OmegaModels.KleeneTree
import TauCeti.SecondOrderArithmetic.OmegaModels.LowBasis

/-!
# Degrees of weak König's lemma, König's lemma, and the Turing jump

This file places `Problem.wkl`, `Problem.kl`, and `Problem.tj` in the Weihrauch, computable, and
`ω`-model reducibility hierarchies:

* **Basis properties and `ω`-models of `WKL` and `TJ`.** By the relativized low basis and
  cone-avoidance basis theorems, `Problem.wkl` admits low solutions and cone avoidance. A Turing
  ideal satisfies `Problem.wkl` exactly when it is a Scott set, and satisfies `Problem.tj`
  exactly when it is a jump ideal.
* **Strong Weihrauch reductions.** `Problem.id ≤_sW Problem.wkl`, `Problem.wkl ≤_sW Problem.kl`,
  `Problem.tj ≤_sW Problem.kl` (via the witness-code tree of the bounded halting matrix of an
  oracle), and `Problem.wkl * Problem.tj ≤_sW Problem.kl` (pairing witness-code guesses for `U'`
  with bits of a binary path while enforcing bounded halting checks of the second-stage code `e`
  against the simulated oracle `(Z ⊕ U) ⊕ U'`). Combined with
  `TauCeti.ReverseMathematics.kl_strongWeihrauchReducible_wkl_compProd_tj` from
  `TauCeti.Computability.Problem.KonigLemma.UnaryTree`, this yields the exact strong Weihrauch
  degree `Problem.kl ≡_sW Problem.wkl * Problem.tj`.
* **Computable and `ω`-model consequences.** `Problem.kl ≡_ω Problem.tj`, while
  `¬ (Problem.kl ≤_c Problem.tj)` (applying `WKL * TJ ≤_sW KL` to a `∅'`-computable Kleene tree
  with no `∅'`-computable branch), `¬ (Problem.wkl ≤_ω Problem.id)`,
  `¬ (Problem.tj ≤_ω Problem.wkl)`, `¬ (Problem.kl ≤_ω Problem.wkl)`, and
  `¬ (Problem.kl ≤_c Problem.wkl)`.

## Main results

* `TauCeti.ReverseMathematics.Problem.wkl_admitsLowSolutions`,
  `TauCeti.ReverseMathematics.Problem.wkl_admitsConeAvoidance`.
* `TauCeti.ReverseMathematics.modelsProblem_wkl_iff_isScottSet`,
  `TauCeti.ReverseMathematics.modelsProblem_tj_iff_isJumpIdeal`.
* `TauCeti.ReverseMathematics.id_strongWeihrauchReducible_wkl`,
  `TauCeti.ReverseMathematics.wkl_strongComputableReducible_tj`,
  `TauCeti.ReverseMathematics.wkl_strongWeihrauchReducible_kl`,
  `TauCeti.ReverseMathematics.tj_strongWeihrauchReducible_kl`.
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

/-! ### Basis properties and `ω`-model characterizations -/

namespace Problem

/-- Weak König's lemma admits low solutions (relativized low basis theorem). -/
theorem wkl_admitsLowSolutions : wkl.AdmitsLowSolutions := by
  rw [admitsLowSolutions_iff]
  intro A X hX hXA
  obtain ⟨T, hT, rfl⟩ := mem_instances_wkl.1 hX
  let T' : Descriptive.tree Bool := ⟨T, isTree_def.1 hT.isTree⟩
  obtain ⟨f, hf, hlow⟩ := low_basis_theorem A T' hT.infinite (encodeTree_def (T := T) ▸ hXA)
  refine ⟨pathSet f,
    pathSet_mem_solutions_wkl.2 ⟨hT, isPath_iff.2 (Descriptive.Tree.mem_body.1 hf)⟩, ?_⟩
  rwa [pathSet_def]

/-- Weak König's lemma admits cone avoidance (relativized cone-avoidance basis theorem). -/
theorem wkl_admitsConeAvoidance : wkl.AdmitsConeAvoidance := by
  rw [admitsConeAvoidance_iff]
  intro A C X hCA hX hXA
  obtain ⟨T, hT, rfl⟩ := mem_instances_wkl.1 hX
  let T' : Descriptive.tree Bool := ⟨T, isTree_def.1 hT.isTree⟩
  obtain ⟨f, hf, havoid⟩ := exists_path_not_turingReducible_join hCA T' hT.infinite
    (encodeTree_def (T := T) ▸ hXA)
  refine ⟨pathSet f,
    pathSet_mem_solutions_wkl.2 ⟨hT, isPath_iff.2 (Descriptive.Tree.mem_body.1 hf)⟩, ?_⟩
  rwa [pathSet_def]

end Problem

/-- A Turing ideal satisfies `Problem.wkl` exactly when it is a Scott set. -/
theorem modelsProblem_wkl_iff_isScottSet {S : Set (Set ℕ)} (hS : IsTuringIdeal S) :
    ModelsProblem S Problem.wkl ↔ IsScottSet S := by
  rw [modelsProblem_iff, isScottSet_iff]
  constructor
  · intro h
    refine ⟨hS, fun {T} hT hTS => ?_⟩
    obtain ⟨Y, hY, hYS⟩ := h (encodeTree T) (Problem.encodeTree_mem_instances_wkl.2 hT) hTS
    obtain ⟨T', -, hT'eq, f, hf, rfl⟩ := Problem.mem_solutions_wkl.1 hY
    exact ⟨f, encodeTree_injective hT'eq ▸ hf, hYS⟩
  · rintro ⟨-, hpath⟩ X hX hXS
    obtain ⟨T, hT, rfl⟩ := Problem.mem_instances_wkl.1 hX
    obtain ⟨f, hf, hfS⟩ := hpath hT hXS
    exact ⟨pathSet f, Problem.pathSet_mem_solutions_wkl.2 ⟨hT, hf⟩, hfS⟩

/-- A Turing ideal satisfies `Problem.tj` exactly when it is a jump ideal. -/
theorem modelsProblem_tj_iff_isJumpIdeal {S : Set (Set ℕ)} (hS : IsTuringIdeal S) :
    ModelsProblem S Problem.tj ↔ IsJumpIdeal S := by
  rw [modelsProblem_tj_iff, isJumpIdeal_iff]
  exact ⟨fun h => ⟨hS, fun {_} => h _⟩, fun h _ => h.2⟩

/-! ### Basic reductions among `Id`, `WKL`, `TJ`, and `KL` -/

section BasicReductions

private def singletonPathTree (X : Set ℕ) : Set (List Bool) :=
  open scoped Classical in {w | ∀ i < w.length, w.getD i false = decide (i ∈ X)}

private theorem isInfiniteBinaryTree_singletonPathTree (X : Set ℕ) :
    IsInfiniteBinaryTree (singletonPathTree X) := by
  classical
  refine isInfiniteTree_iff.2 ⟨isTree_iff.2 fun w a hw i hi => ?_, ?_⟩
  · have := hw i (by simp; omega)
    rwa [List.getD_append w [a] false i hi] at this
  · have hpath : IsPath (fun i => decide (i ∈ X)) (singletonPathTree X) :=
      isPath_iff.2 fun n i hi => by
        rw [Descriptive.Tree.length_initialSegment] at hi
        rw [Descriptive.Tree.initialSegment_def, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simpa using hi), Option.getD_some, List.getElem_ofFn]
    exact hpath.infinite

private theorem isPath_singletonPathTree_iff {X : Set ℕ} {f : ℕ → Bool} :
    IsPath f (singletonPathTree X) ↔ pathSet f = X := by
  classical
  constructor
  · intro hf
    ext i
    have hi := isPath_iff.1 hf (i + 1) i (by simp)
    rw [Descriptive.Tree.initialSegment_def, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp : i < _), Option.getD_some, List.getElem_ofFn] at hi
    rw [mem_pathSet_iff, hi]
    simp
  · intro h
    refine isPath_iff.2 fun n i hi => ?_
    rw [Descriptive.Tree.length_initialSegment] at hi
    have hfi : f i = decide (i ∈ X) := by
      have hm : i ∈ pathSet f ↔ i ∈ X := by rw [h]
      rw [mem_pathSet_iff] at hm
      cases hf : f i <;> simp_all
    rw [Descriptive.Tree.initialSegment_def, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa using hi), Option.getD_some, List.getElem_ofFn, hfi]

private def singletonTreePred (q : ℕ × List ℕ) : Bool :=
  match Encodable.decode₂ (List Bool) q.1 with
  | none => false
  | some w => (List.range w.length).all fun i => decide (w.getD i false = decide (q.2[i]? = some 1))

private theorem primrec_singletonTreePred : Primrec singletonTreePred := by
  have hinner : Primrec₂ fun (q : (ℕ × List ℕ) × List Bool) (i : ℕ) =>
      decide (q.2.getD i false = decide (q.1.2[i]? = some 1)) :=
    (Primrec.eq.comp
      ((Primrec.list_getD false).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      ((Primrec.eq.comp (Primrec.list_getElem?.comp
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
        (Primrec.const (some 1))).decide)).decide.to₂
  have hall : Primrec₂ fun (q : ℕ × List ℕ) (w : List Bool) =>
      (List.range w.length).all fun i => decide (w.getD i false = decide (q.2[i]? = some 1)) :=
    (Primrec.list_all (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd)) hinner).to₂
  refine (Primrec.option_casesOn ((Primrec.decode₂ (α := List Bool)).comp Primrec.fst)
    (Primrec.const false) hall).of_eq fun ⟨n, l⟩ => ?_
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
  obtain ⟨Φ, hΦ⟩ := exists_code_computesCharFun_answers_pred hb primrec_singletonTreePred
  refine strongWeihrauchReducible_iff.2 ⟨Φ, .oracle, fun X _ =>
    ⟨encodeTree (singletonPathTree X),
      Problem.encodeTree_mem_instances_wkl.2 (isInfiniteBinaryTree_singletonPathTree X),
      ?_, fun Y hY => ⟨X, Problem.mem_solutions_id.2 rfl, ?_⟩⟩⟩
  · have hset : {n | singletonTreePred (n, (List.range (b n)).map (X.indicator 1)) = true} =
        encodeTree (singletonPathTree X) := by
      ext n
      dsimp only [Set.mem_ofPred_eq, singletonTreePred, b]
      cases hd : Encodable.decode₂ (List Bool) n with
      | none =>
        simp only [Bool.false_eq_true, false_iff]
        rw [encodeTree_def]
        rintro ⟨w, -, rfl⟩
        have : Encodable.decode₂ (List Bool) (Encodable.encode w) = some w :=
          Encodable.decode₂_eq_some.2 rfl
        rw [hd] at this
        cases this
      | some w =>
        have henc : Encodable.encode w = n := Encodable.decode₂_eq_some.1 hd
        simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, Option.elim_some]
        have hmem : n ∈ encodeTree (singletonPathTree X) ↔ w ∈ singletonPathTree X := by
          rw [encodeTree_def]
          exact ⟨fun ⟨w', hw', heq⟩ => Encodable.encode_injective (heq.trans henc.symm) ▸ hw',
            fun hw => ⟨w, hw, henc⟩⟩
        rw [hmem, singletonPathTree, Set.mem_ofPred_eq]
        refine forall₂_congr fun i hi => ?_
        have hget : (List.map (X.indicator (1 : ℕ → ℕ)) (List.range w.length))[i]? =
            some (X.indicator (1 : ℕ → ℕ) i) := by
          rw [List.getElem?_map, List.getElem?_range hi, Option.map_some]
        simp only [hget]
        by_cases hxi : i ∈ X <;> simp [hxi]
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
      ((Set.finite_singleton 0).insert 1).subset fun a ⟨w, _, heq⟩ => by
        have hlen : w.length = σ.length + 1 := by simpa using congrArg List.length heq
        have hget := congrArg (fun l => l[σ.length]?) heq
        simp only [List.getElem?_map, List.getElem?_append_right (le_rfl : σ.length ≤ σ.length),
          Nat.sub_self, List.getElem?_cons_zero] at hget
        rw [List.getElem?_eq_getElem (by omega : σ.length < w.length),
          Option.map_some, Option.some.injEq] at hget
        cases hb : w[σ.length]'(by omega)
        · rw [hb] at hget; exact Or.inr (by simpa using hget.symm)
        · rw [hb] at hget; exact Or.inl (by simpa using hget.symm)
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

private theorem map_decide_eq_one_map_toNat (w : List Bool) :
    (w.map Bool.toNat).map (fun x => decide (x = 1)) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [Bool.toNat, ih]

private theorem setOf_natTreeOfBoolPred (T : Set (List Bool)) :
    {n | natTreeOfBoolPred (n,
      (List.range ((Encodable.decode₂ (List ℕ) n).elim 0
        fun σ => Encodable.encode (σ.map fun x => decide (x = 1)) + 1)).map
        ((encodeTree T).indicator 1)) = true} =
      encodeNatTree (natTreeOfBool T) := by
  classical
  ext n
  dsimp only [Set.mem_ofPred_eq, natTreeOfBoolPred]
  cases hd : Encodable.decode₂ (List ℕ) n with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    rw [mem_encodeTree_iff]
    rintro ⟨σ, -, rfl⟩
    exact absurd (Encodable.decode₂_eq_some.2 rfl) (by rw [hd]; simp)
  | some σ =>
    have henc : Encodable.encode σ = n := Encodable.decode₂_eq_some.1 hd
    have hmem : n ∈ encodeNatTree (natTreeOfBool T) ↔ σ ∈ natTreeOfBool T := by
      rw [← henc]; exact encode_mem_encodeTree_iff
    rw [hmem]
    simp only [Option.elim_some, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      List.getElem?_map, List.getElem?_range (Nat.lt_succ_self _), Option.map_some,
      Option.some.injEq]
    constructor
    · rintro ⟨hlt, hind⟩
      have hwT : (σ.map fun x => decide (x = 1)) ∈ T := by
        by_contra hnot
        have := Set.indicator_of_notMem
          (by rwa [encodeTree_def, Encodable.encode_injective.mem_set_image] :
            Encodable.encode (σ.map fun x => decide (x = 1)) ∉ encodeTree T) (1 : ℕ → ℕ)
        omega
      refine ⟨σ.map fun x => decide (x = 1), hwT, ?_⟩
      clear hd henc hmem hind hwT
      induction σ with
      | nil => rfl
      | cons x xs ih =>
        have hx : x < 2 := hlt x (by simp)
        have hih := ih (fun y hy => hlt y (by simp [hy]))
        match x, hx with | 0, _ => simp [hih] | 1, _ => simp [hih]
    · rintro ⟨w, hwT, hmap⟩
      subst hmap
      refine ⟨fun x hx => let ⟨b, _, hb⟩ := List.mem_map.1 hx; by cases b <;> simp [← hb], ?_⟩
      rw [map_decide_eq_one_map_toNat, Set.indicator_of_mem (encode_mem_encodeTree_iff.2 hwT)]
      rfl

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
  obtain ⟨Φ, hΦ⟩ := exists_code_computesCharFun_answers_pred hb primrec_natTreeOfBoolPred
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
    rw [map_decide_eq_one_map_toNat] at hmap_eq
    have hinit : (Descriptive.Tree.initialSegment f k).map (fun x => decide (x = 1)) =
        Descriptive.Tree.initialSegment g k := by
      simp [Descriptive.Tree.initialSegment_def, List.map_ofFn, Function.comp_def, g]
    rwa [← hinit, ← hmap_eq]
  have hpre : (fun i => Nat.pair i 1) ⁻¹' encodeNatPath f = pathSet g := by
    ext i
    simp [mem_encodeNatPath_iff, mem_pathSet_iff, g, eq_comm]
  exact ⟨pathSet g, Problem.pathSet_mem_solutions_wkl.2 ⟨hT, hg⟩,
    hpre ▸ hΨ (encodeNatPath f)⟩

/-- Bounded halting matrix whose existential projection is the Turing jump `A.jump`. -/
private noncomputable def jumpMatrix (A : Set ℕ) (p : ℕ × ℕ) : Bool :=
  (Code.evaln (Code.setAnswers A) p.2 (Code.ofNatCode p.1) p.1).isSome

private theorem mem_jump_iff_exists_jumpMatrix {A : Set ℕ} {i : ℕ} :
    i ∈ A.jump ↔ ∃ s, jumpMatrix A (i, s) = true := by
  have hset : ∀ z y, Code.setAnswers A z = some y ↔ y ∈ A.oracle z := fun z y => by
    rw [Code.setAnswers_apply, Set.oracle_apply, Option.some.injEq, Part.mem_some_iff, eq_comm]
  rw [Set.mem_jump, Part.dom_iff_mem]
  constructor
  · rintro ⟨y, hy⟩
    rw [Code.ofNatCode_eq] at hy
    obtain ⟨s, d, hd, -⟩ := (Code.mem_eval_iff_exists_evaln hset).1 hy
    exact ⟨s, Option.isSome_iff_exists.2 ⟨d, hd⟩⟩
  · rintro ⟨s, hs⟩
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨d.output, Code.evaln_sound hd fun z _ y hzy => (hset z y).1 hzy⟩

private theorem evaln_list_eq_jumpMatrix {A : Set ℕ} {k i s : ℕ} (hs : s ≤ k) :
    (Code.evaln (fun z => ((List.range k).map (A.indicator 1))[z]?) s
      (Code.ofNatCode i) i).isSome = jumpMatrix A (i, s) := by
  unfold jumpMatrix
  have hconv : ∀ d, Code.evaln (fun z => ((List.range k).map (A.indicator 1))[z]?) s
        (Code.ofNatCode i) i = some d ↔
      Code.evaln (Code.setAnswers A) s (Code.ofNatCode i) i = some d := fun d =>
    ⟨fun hd => Code.evaln_eq_some_of_eqOn hd fun z hz => by
        have hzk : z < k := ((Set.mem_Iio.1 hz).trans_le (Code.evaln_use_le hd)).trans_le hs
        rw [List.getElem?_map, List.getElem?_range hzk, Option.map_some, Code.setAnswers_apply],
      fun hd => Code.evaln_eq_some_of_eqOn hd fun z hz => by
        have hzk : z < k := ((Set.mem_Iio.1 hz).trans_le (Code.evaln_use_le hd)).trans_le hs
        rw [List.getElem?_map, List.getElem?_range hzk, Option.map_some, Code.setAnswers_apply]⟩
  apply Bool.eq_iff_iff.2
  simp only [Option.isSome_iff_exists, hconv]

private theorem primrec_jumpMatrixList :
    Primrec fun q : List ℕ × ℕ × ℕ =>
      (Code.evaln (fun z => q.1[z]?) q.2.2 (Code.ofNatCode q.2.1) q.2.1).isSome :=
  Primrec.option_isSome.comp <| (Code.primrec_evaln Primrec.list_getElem?).comp <|
    Primrec.fst.pair <| (Primrec.snd.comp Primrec.snd).pair <|
      ((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.snd)).pair
        (Primrec.fst.comp Primrec.snd)

private def witnessNodeCheck (l σ : List ℕ) : Bool :=
  (List.range σ.length).all fun i =>
    let a := σ.getD i 0
    let hnone := (List.range σ.length).all fun s =>
      !(Code.evaln (fun z => l[z]?) s (Code.ofNatCode i) i).isSome
    let hleast := (Code.evaln (fun z => l[z]?) (a - 1) (Code.ofNatCode i) i).isSome &&
      (List.range (a - 1)).all fun t =>
        !(Code.evaln (fun z => l[z]?) t (Code.ofNatCode i) i).isSome
    (decide (a = 0) && hnone) || (decide (a ≠ 0) && hleast)

private theorem primrec₂_witnessNodeCheck : Primrec₂ witnessNodeCheck := by
  have hentry : Primrec₂ fun (p : List ℕ × List ℕ) (i : ℕ) => p.2.getD i 0 :=
    ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  have hnone : Primrec₂ fun (p : List ℕ × List ℕ) (i : ℕ) =>
      (List.range p.2.length).all fun s =>
        !(Code.evaln (fun z => p.1[z]?) s (Code.ofNatCode i) i).isSome :=
    (Primrec.list_all
      (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.not.comp (primrec_jumpMatrixList.comp
        ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
          ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))).to₂).to₂
  have hpred : Primrec₂ fun (p : List ℕ × List ℕ) (i : ℕ) => p.2.getD i 0 - 1 :=
    (Primrec.pred.comp hentry).to₂
  have hleast : Primrec₂ fun (p : List ℕ × List ℕ) (i : ℕ) =>
      (Code.evaln (fun z => p.1[z]?) (p.2.getD i 0 - 1) (Code.ofNatCode i) i).isSome &&
      (List.range (p.2.getD i 0 - 1)).all fun t =>
        !(Code.evaln (fun z => p.1[z]?) t (Code.ofNatCode i) i).isSome :=
    (Primrec.and.comp
      (primrec_jumpMatrixList.comp ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.pair hpred)))
      (Primrec.list_all (Primrec.list_range.comp hpred)
        (Primrec.not.comp (primrec_jumpMatrixList.comp
          ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
            ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))).to₂)).to₂
  have hbody : Primrec₂ fun (p : List ℕ × List ℕ) (i : ℕ) =>
      (decide (p.2.getD i 0 = 0) &&
        (List.range p.2.length).all fun s =>
          !(Code.evaln (fun z => p.1[z]?) s (Code.ofNatCode i) i).isSome) ||
      (decide (p.2.getD i 0 ≠ 0) &&
        ((Code.evaln (fun z => p.1[z]?) (p.2.getD i 0 - 1) (Code.ofNatCode i) i).isSome &&
          (List.range (p.2.getD i 0 - 1)).all fun t =>
            !(Code.evaln (fun z => p.1[z]?) t (Code.ofNatCode i) i).isSome)) :=
    (Primrec.or.comp
      (Primrec.and.comp ((Primrec.eq.comp hentry (Primrec.const 0)).decide) hnone)
      (Primrec.and.comp (Primrec.not.comp ((Primrec.eq.comp hentry (Primrec.const 0)).decide))
        hleast)).to₂
  exact (Primrec.list_all (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd))
    hbody).to₂

private theorem witnessNodeCheck_eq_true_iff {A : Set ℕ} {σ : List ℕ} {k : ℕ}
    (hk : σ.length + σ.sum ≤ k) :
    witnessNodeCheck ((List.range k).map (A.indicator 1)) σ = true ↔
      σ ∈ witnessCodeTree (jumpMatrix A) := by
  rw [mem_witnessCodeTree_iff_bounded]
  simp only [witnessNodeCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  refine forall₂_congr fun i hi => ?_
  have hget_le : σ.getD i 0 ≤ σ.sum := by
    simpa [List.getD_eq_getElem?_getD, hi] using List.le_sum_of_mem (List.getElem_mem hi)
  have hs_iff : ∀ s < σ.length,
      (Code.evaln (fun z => ((List.range k).map (A.indicator 1))[z]?) s
        (Code.ofNatCode i) i).isSome = jumpMatrix A (i, s) :=
    fun s hs => evaln_list_eq_jumpMatrix (by omega)
  have ha_eq : (Code.evaln (fun z => ((List.range k).map (A.indicator 1))[z]?)
        (σ.getD i 0 - 1) (Code.ofNatCode i) i).isSome = jumpMatrix A (i, σ.getD i 0 - 1) :=
    evaln_list_eq_jumpMatrix (by omega)
  have ht_iff : ∀ t < σ.getD i 0 - 1,
      (Code.evaln (fun z => ((List.range k).map (A.indicator 1))[z]?) t
        (Code.ofNatCode i) i).isSome = jumpMatrix A (i, t) :=
    fun t ht => evaln_list_eq_jumpMatrix (by omega)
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
  obtain ⟨Φ, hΦ⟩ := exists_code_computesCharFun_answers_pred hb hp
  obtain ⟨c₀, hc₀⟩ := exists_code_computesCharFun_preimage
    (f := fun i : ℕ => Nat.pair i 0) (Primrec₂.natPair.comp Primrec.id (Primrec.const 0)).to_comp
  refine strongWeihrauchReducible_iff.2 ⟨Φ, c₀.boolNot, fun A _ =>
    ⟨encodeNatTree (witnessCodeTree (jumpMatrix A)),
      Problem.encodeNatTree_mem_instances_kl.2
        ⟨isInfiniteTree_witnessCodeTree, isFinitelyBranching_witnessCodeTree⟩,
      ?_, fun Y hY => ⟨A.jump, Problem.mem_solutions_tj.2 rfl, ?_⟩⟩⟩
  · have hset : {n | p (n, (List.range (b n)).map (A.indicator 1)) = true} =
        encodeNatTree (witnessCodeTree (jumpMatrix A)) := by
      ext n
      dsimp only [Set.mem_ofPred_eq, p, b]
      cases hd : Encodable.decode₂ (List ℕ) n with
      | none =>
        simp only [Option.elim_none, Bool.false_eq_true, false_iff, mem_encodeTree_iff]
        rintro ⟨σ, -, rfl⟩
        exact absurd (Encodable.decode₂_eq_some.2 rfl) (by rw [hd]; simp)
      | some σ =>
        have henc : Encodable.encode σ = n := Encodable.decode₂_eq_some.1 hd
        simp only [Option.elim_some, witnessNodeCheck_eq_true_iff le_rfl]
        rw [← henc]
        exact encode_mem_encodeTree_iff.symm
    simpa only [hset] using hΦ A
  · obtain ⟨T, -, -, hT, f, hf, rfl⟩ := Problem.mem_solutions_kl.1 hY
    obtain rfl := encodeTree_injective hT
    obtain rfl := isPath_witnessCodeTree_iff.1 hf
    have hcomp : ((fun i => Nat.pair i 0) ⁻¹' encodeNatPath (witnessCode (jumpMatrix A)))ᶜ =
        A.jump := by
      ext i
      rw [Set.mem_compl_iff, Set.mem_preimage, pair_mem_encodeNatPath_iff,
        ← ne_eq, witnessCode_ne_zero_iff, mem_jump_iff_exists_jumpMatrix]
    simpa only [hcomp] using (hc₀ (encodeNatPath (witnessCode (jumpMatrix A)))).compl

end BasicReductions

/-! ### `WKL * TJ ≤_sW KL` via alternating witness-code and binary-path tree -/

section CompProdToKL

private noncomputable def approxJoinOracle (X : Set ℕ) (σ : List ℕ) (z : ℕ) : Option ℕ :=
  open scoped Classical in
  if z < σ.length then
    if z % 2 = 0 then some (X.indicator 1 z)
    else some (if (σ.getD (z / 2) 0).unpair.1 ≠ 0 then 1 else 0)
  else none

private def approxJoinOracleList (l σ : List ℕ) (z : ℕ) : Option ℕ :=
  if z < σ.length then
    if z % 2 = 0 then l[z]?
    else some (if (σ.getD (z / 2) 0).unpair.1 ≠ 0 then 1 else 0)
  else none

private theorem approxJoinOracleList_eq {X : Set ℕ} {l σ : List ℕ} {k z : ℕ}
    (hl : l = (List.range k).map (X.indicator 1)) (hσk : σ.length ≤ k) :
    approxJoinOracleList l σ z = approxJoinOracle X σ z := by
  classical
  unfold approxJoinOracleList approxJoinOracle
  split_ifs with hz hpar
  · rw [hl, List.getElem?_map, List.getElem?_range (hz.trans_le hσk), Option.map_some]
  · rfl
  · rfl
  · rfl

private theorem approxJoinOracle_eq_setAnswers {Z U : Set ℕ} {e : Code} {f : ℕ → ℕ} {L z : ℕ}
    (hf : ∀ i, (f i).unpair.1 = witnessCode (jumpMatrix U) i) (hz : z < L) :
    approxJoinOracle (encodeCompProdInst Z U e) (Descriptive.Tree.initialSegment f L) z =
      Code.setAnswers ((Z.join U).join U.jump) z := by
  classical
  unfold approxJoinOracle
  rw [Descriptive.Tree.length_initialSegment, ite_eq_left hz, Code.setAnswers_apply]
  rcases Nat.mod_two_eq_zero_or_one z with hpar | hpar
  · simp only [hpar, ↓reduceIte, Option.some.injEq]
    have hz' : z = 2 * (z / 2) := by omega
    by_cases h : z / 2 ∈ Z.join U
    · rw [Set.indicator_of_mem (by rw [hz', encodeCompProdInst_def, Set.two_mul_mem_join]; exact h),
          Set.indicator_of_mem (by rw [hz', Set.two_mul_mem_join]; exact h)]
    · rw [Set.indicator_of_notMem
            (by rw [hz', encodeCompProdInst_def, Set.two_mul_mem_join]; exact h),
          Set.indicator_of_notMem (by rw [hz', Set.two_mul_mem_join]; exact h)]
  · simp only [hpar, one_ne_zero, ↓reduceIte, Option.some.injEq]
    have hz' : z = 2 * (z / 2) + 1 := by omega
    have hlt : z / 2 < L := by omega
    have hget : ((Descriptive.Tree.initialSegment f L).getD (z / 2) 0).unpair.1 =
        witnessCode (jumpMatrix U) (z / 2) := by
      rw [Descriptive.Tree.initialSegment_def, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simpa using hlt), Option.getD_some, List.getElem_ofFn, hf]
    rw [hget]
    by_cases h : z / 2 ∈ U.jump
    · have hne : witnessCode (jumpMatrix U) (z / 2) ≠ 0 :=
        witnessCode_ne_zero_iff.2 (mem_jump_iff_exists_jumpMatrix.1 h)
      rw [ite_eq_left hne,
        Set.indicator_of_mem (by rw [hz', Set.two_mul_add_one_mem_join]; exact h)]
      rfl
    · have heq0 : witnessCode (jumpMatrix U) (z / 2) = 0 :=
        witnessCode_eq_zero_iff.2 fun s =>
          Bool.eq_false_iff.2 fun htr => h (mem_jump_iff_exists_jumpMatrix.2 ⟨s, htr⟩)
      rw [ite_eq_right (not_not.2 heq0),
        Set.indicator_of_notMem (by rw [hz', Set.two_mul_add_one_mem_join]; exact h)]

private theorem approxJoinOracle_eqOn_append (X : Set ℕ) (σ : List ℕ) (x : ℕ) :
    Set.EqOn (approxJoinOracle X σ) (approxJoinOracle X (σ ++ [x])) (Set.Iio σ.length) := by
  intro z hz
  have hlt : z < σ.length := Set.mem_Iio.1 hz
  unfold approxJoinOracle
  rw [ite_eq_left hlt, ite_eq_left (by simp; omega : z < (σ ++ [x]).length)]
  by_cases hpar : z % 2 = 0
  · rw [ite_eq_left hpar, ite_eq_left hpar]
  · rw [ite_eq_right hpar, ite_eq_right hpar, List.getD_append σ [x] 0 (z / 2) (by omega)]

private def compProdNatTree (Z U : Set ℕ) (e : Code) : Set (List ℕ) :=
  {σ | (σ.map fun x => x.unpair.1) ∈ witnessCodeTree (jumpMatrix U) ∧
    (∀ i < σ.length, (σ.getD i 0).unpair.2 < 2) ∧
    ∀ k ≤ σ.length, ∀ d,
      Code.evaln (approxJoinOracle (encodeCompProdInst Z U e) σ) σ.length e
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
    have hd' : Code.evaln (approxJoinOracle (encodeCompProdInst Z U e) (σ ++ [x]))
        (σ ++ [x]).length e
        (Encodable.encode (((σ ++ [x]).take k).map fun y => decide (y.unpair.2 = 1))) = some d := by
      rw [List.take_append_of_le_length hk]
      exact Code.evaln_mono (by simp)
        (Code.evaln_eq_some_of_eqOn hd fun z hz =>
          approxJoinOracle_eqOn_append _ _ _ ((Set.mem_Iio.1 hz).trans_le (Code.evaln_use_le hd)))
    exact hev k (by simp; omega) d hd'

private theorem isFinitelyBranching_compProdNatTree (Z U : Set ℕ) (e : Code) :
    IsFinitelyBranching (compProdNatTree Z U e) := by
  refine isFinitelyBranching_iff.2 fun σ _ => ?_
  have hB : ({0, witnessCode (jumpMatrix U) σ.length} : Set ℕ).Finite :=
    (Set.finite_singleton _).insert _
  refine ((hB.prod (Set.finite_lt_nat 2)).image fun p : ℕ × ℕ => Nat.pair p.1 p.2).subset ?_
  rintro x ⟨hw, hb, -⟩
  refine ⟨(x.unpair.1, x.unpair.2), ⟨?_, ?_⟩, Nat.pair_unpair x⟩
  · rw [List.map_append, List.map_singleton] at hw
    have hmem := mem_witnessCodeTree_iff.1 hw σ.length (by simp)
    rw [List.getD_append_right _ _ _ _ (by simp), List.length_map, Nat.sub_self,
      List.getD_cons_zero] at hmem
    rcases hmem with h | ⟨h, -⟩
    · exact Or.inr h
    · exact Or.inl h
  · have := hb σ.length (by simp)
    simpa [List.getD_append_right] using this

private theorem take_initialSegment_map_bit (f : ℕ → ℕ) {k L : ℕ} (hk : k ≤ L) :
    ((Descriptive.Tree.initialSegment f L).take k).map (fun x => decide (x.unpair.2 = 1)) =
      Descriptive.Tree.initialSegment (fun i => decide ((f i).unpair.2 = 1)) k := by
  refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ => ?_
  simp only [List.getElem_map, List.getElem_take, Descriptive.Tree.initialSegment_def,
    List.getElem_ofFn]

private theorem isPath_compProdNatTree_of_isPath {Z U : Set ℕ} {e : Code} {T : Set (List Bool)}
    (he : ComputesCharFun ((Z.join U).join U.jump).oracle e (encodeTree T))
    {g : ℕ → Bool} (hg : IsPath g T) :
    IsNatPath (fun i => Nat.pair (witnessCode (jumpMatrix U) i) (g i).toNat)
      (compProdNatTree Z U e) := by
  let f : ℕ → ℕ := fun i => Nat.pair (witnessCode (jumpMatrix U) i) (g i).toNat
  have hf1 : ∀ i, (f i).unpair.1 = witnessCode (jumpMatrix U) i := fun i => by simp [f]
  have hset : ∀ z y, Code.setAnswers ((Z.join U).join U.jump) z = some y ↔
      y ∈ ((Z.join U).join U.jump).oracle z := fun z y => by
    rw [Code.setAnswers_apply, Set.oracle_apply, Option.some.injEq, Part.mem_some_iff, eq_comm]
  refine isPath_iff.2 fun L => ⟨?_, ?_, ?_⟩
  · have heq : (Descriptive.Tree.initialSegment f L).map (fun x => x.unpair.1) =
        Descriptive.Tree.initialSegment (witnessCode (jumpMatrix U)) L := by
      simp [Descriptive.Tree.initialSegment_def, List.map_ofFn, Function.comp_def, f]
    rw [heq]
    exact isPath_iff.1 isPath_witnessCode L
  · intro i hi
    rw [Descriptive.Tree.length_initialSegment] at hi
    rw [Descriptive.Tree.initialSegment_def, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa using hi), Option.getD_some, List.getElem_ofFn]
    simp only [Nat.unpair_pair]
    cases g i <;> decide
  · intro k hk d hd
    rw [Descriptive.Tree.length_initialSegment] at hk hd
    have hbit : (fun i => decide ((f i).unpair.2 = 1)) = g := funext fun i => by
      cases hgi : g i <;> simp [f, hgi]
    rw [take_initialSegment_map_bit f hk, hbit] at hd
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
    (∀ i, (f i).unpair.1 = witnessCode (jumpMatrix U) i) ∧
    (∀ i, (f i).unpair.2 < 2) ∧
    IsPath (fun i => decide ((f i).unpair.2 = 1)) T := by
  have hwpath : IsNatPath (fun i => (f i).unpair.1) (witnessCodeTree (jumpMatrix U)) :=
    isPath_iff.2 fun L => by
      have := (isPath_iff.1 hf L).1
      simpa [Descriptive.Tree.initialSegment_def, List.map_ofFn, Function.comp_def] using this
  have hf1 : ∀ i, (f i).unpair.1 = witnessCode (jumpMatrix U) i :=
    congrFun (isPath_witnessCodeTree_iff.1 hwpath)
  have hf2 : ∀ i, (f i).unpair.2 < 2 := fun i => by
    have := (isPath_iff.1 hf (i + 1)).2.1 i (by simp)
    rw [Descriptive.Tree.initialSegment_def, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp : i < _), Option.getD_some, List.getElem_ofFn] at this
    exact this
  let g : ℕ → Bool := fun i => decide ((f i).unpair.2 = 1)
  have hset : ∀ z y, Code.setAnswers ((Z.join U).join U.jump) z = some y ↔
      y ∈ ((Z.join U).join U.jump).oracle z := fun z y => by
    rw [Code.setAnswers_apply, Set.oracle_apply, Option.some.injEq, Part.mem_some_iff, eq_comm]
  refine ⟨hf1, hf2, isPath_iff.2 fun k => ?_⟩
  have hmem : (encodeTree T).indicator 1 (Encodable.encode (Descriptive.Tree.initialSegment g k)) ∈
      Code.eval ((Z.join U).join U.jump).oracle e
        (Encodable.encode (Descriptive.Tree.initialSegment g k)) := by
    rw [computesCharFun_iff.1 he, Set.oracle_apply]; exact Part.mem_some _
  obtain ⟨fuel, d, hd, -⟩ := (Code.mem_eval_iff_exists_evaln hset).1 hmem
  let L := max k fuel
  have hd' : Code.evaln (approxJoinOracle (encodeCompProdInst Z U e)
      (Descriptive.Tree.initialSegment f L)) L e
      (Encodable.encode (((Descriptive.Tree.initialSegment f L).take k).map
        fun x => decide (x.unpair.2 = 1))) = some d := by
    rw [take_initialSegment_map_bit f (le_max_left k fuel)]
    exact Code.evaln_mono (le_max_right k fuel)
      (Code.evaln_eq_some_of_eqOn hd fun z hz =>
        (approxJoinOracle_eq_setAnswers hf1
          (((Set.mem_Iio.1 hz).trans_le (Code.evaln_use_le hd)).trans_le
            (le_max_right k fuel))).symm)
  have hout : d.output = 1 :=
    (isPath_iff.1 hf L).2.2 k (by simp [L]) d (by simpa using hd')
  have hval : (encodeTree T).indicator 1
      (Encodable.encode (Descriptive.Tree.initialSegment g k)) = 1 :=
    (Part.mem_some_iff.1 (by
      have := Code.evaln_sound hd fun z _ y hzy => (hset z y).1 hzy
      rw [computesCharFun_iff.1 he, Set.oracle_apply] at this
      exact this)).symm.trans hout
  by_contra hnot
  have := Set.indicator_of_notMem
    (by rwa [encodeTree_def, Encodable.encode_injective.mem_set_image] :
      Encodable.encode (Descriptive.Tree.initialSegment g k) ∉ encodeTree T) (1 : ℕ → ℕ)
  omega

private theorem primrec₂_approxJoinOracleList :
    Primrec₂ fun (p : List ℕ × List ℕ) (z : ℕ) => approxJoinOracleList p.1 p.2 z := by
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

private def extractUList (l : List ℕ) : List ℕ :=
  (List.range (l.length / 4)).map fun z => l.getD (4 * z + 2) 0

private theorem primrec_extractUList : Primrec extractUList :=
  Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_div.comp Primrec.list_length (Primrec.const 4)))
    ((Primrec.list_getD 0).comp Primrec.fst
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd)
        (Primrec.const 2))).to₂

private theorem extractUList_eq {Z U : Set ℕ} {e : Code} {k : ℕ} :
    extractUList ((List.range k).map ((encodeCompProdInst Z U e).indicator 1)) =
      (List.range (k / 4)).map (U.indicator 1) := by
  classical
  simp only [extractUList, List.length_map, List.length_range]
  refine List.map_congr_left fun z hz => ?_
  have hz' : 4 * z + 2 < k := by rw [List.mem_range] at hz; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hz', Option.map_some,
    Option.getD_some]
  have hmem : 4 * z + 2 ∈ encodeCompProdInst Z U e ↔ z ∈ U := by
    rw [show 4 * z + 2 = 2 * (2 * z + 1) by omega, encodeCompProdInst_def,
      Set.two_mul_mem_join, Set.two_mul_add_one_mem_join]
  by_cases h : z ∈ U <;> simp [hmem, h]

private def findSingletonCode (l : List ℕ) (k : ℕ) : Option ℕ :=
  (List.range k).find? fun c => decide (l[2 * c + 1]? = some 1)

private theorem primrec₂_findSingletonCode : Primrec₂ findSingletonCode :=
  (Primrec.list_find? (Primrec.list_range.comp Primrec.snd)
    ((Primrec.eq.comp
      (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)))
      (Primrec.const (some 1))).decide).to₂).to₂

private theorem findSingletonCode_eq_some_iff {Z U : Set ℕ} {e : Code} {k c : ℕ} :
    findSingletonCode ((List.range k).map ((encodeCompProdInst Z U e).indicator 1)) k = some c ↔
      c = e.encodeCode ∧ 2 * e.encodeCode + 1 < k := by
  classical
  have hmem : ∀ j : ℕ, 2 * j + 1 ∈ encodeCompProdInst Z U e ↔ j = e.encodeCode := fun j => by
    rw [encodeCompProdInst_def, Set.two_mul_add_one_mem_join, Set.mem_singleton_iff]
  unfold findSingletonCode
  rw [List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hsat, -, -, -, -⟩
    simp only [decide_eq_true_eq, List.getElem?_map] at hsat
    have hlt : 2 * c + 1 < k := by
      by_contra hge
      rw [List.getElem?_eq_none (by simp; omega)] at hsat
      simp at hsat
    have hval : (encodeCompProdInst Z U e).indicator 1 (2 * c + 1) = 1 := by
      simpa [List.getElem?_range hlt] using hsat
    have hc : c = e.encodeCode := by
      by_contra hne
      have := Set.indicator_of_notMem (by rwa [hmem]) (1 : ℕ → ℕ)
      omega
    exact ⟨hc, hc ▸ hlt⟩
  · rintro ⟨rfl, hlt⟩
    refine ⟨?_, e.encodeCode, by simp; omega, by simp, fun j hj => ?_⟩
    · simp [List.getElem?_map, List.getElem?_range hlt, hmem]
    · simp only [List.getElem_range]
      simp [List.getElem?_map, List.getElem?_range (by omega : 2 * j + 1 < k), hmem,
        Nat.ne_of_lt hj]

private def compProdEvalCheck (l σ : List ℕ) (c : ℕ) : Bool :=
  (List.range (σ.length + 1)).all fun k =>
    match Code.evaln (approxJoinOracleList l σ) σ.length (Code.ofNatCode c)
        (Encodable.encode ((σ.take k).map fun x => decide (x.unpair.2 = 1))) with
    | none => true
    | some d => decide (d.output = 1)

private theorem primrec_compProdEvalCheck :
    Primrec fun p : (List ℕ × List ℕ) × ℕ => compProdEvalCheck p.1.1 p.1.2 p.2 := by
  have heval : Primrec fun q : ((List ℕ × List ℕ) × ℕ) × ℕ =>
      Code.evaln (approxJoinOracleList q.1.1.1 q.1.1.2) q.1.1.2.length (Code.ofNatCode q.1.2)
        (Encodable.encode ((q.1.1.2.take q.2).map fun x => decide (x.unpair.2 = 1))) :=
    (Code.primrec_evaln primrec₂_approxJoinOracleList).comp <|
      (Primrec.fst.comp Primrec.fst).pair <|
        (Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair <|
          ((Primrec.ofNat Code).comp (Primrec.snd.comp Primrec.fst)).pair <|
            Primrec.encode.comp <|
              Primrec.list_map
                (Primrec.list_take.comp Primrec.snd
                  (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
                ((Primrec.eq.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
                  (Primrec.const 1)).decide).to₂
  have hbody : Primrec₂ fun (p : (List ℕ × List ℕ) × ℕ) (k : ℕ) =>
      match Code.evaln (approxJoinOracleList p.1.1 p.1.2) p.1.2.length (Code.ofNatCode p.2)
          (Encodable.encode ((p.1.2.take k).map fun x => decide (x.unpair.2 = 1))) with
      | none => true
      | some d => decide (d.output = 1) :=
    (Primrec.option_casesOn heval (Primrec.const true)
      ((Primrec.eq.comp (Code.Halt.primrec_output.comp Primrec.snd)
        (Primrec.const 1)).decide).to₂).to₂.of_eq fun p k => by
          cases Code.evaln (approxJoinOracleList p.1.1 p.1.2) p.1.2.length (Code.ofNatCode p.2)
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
      (findSingletonCode q.2.2 q.2.1).map fun c =>
        witnessNodeCheck (extractUList q.2.2) (σ.map fun x => x.unpair.1) &&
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
      findSingletonCode q.2.2 q.2.1 :=
    (primrec₂_findSingletonCode.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).to₂
  have hwit : Primrec fun p : (ℕ × ℕ × List ℕ) × List ℕ =>
      witnessNodeCheck (extractUList p.1.2.2) (p.2.map fun x => x.unpair.1) :=
    primrec₂_witnessNodeCheck.comp
      (primrec_extractUList.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.list_map Primrec.snd
        (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).to₂)
  have hbit : Primrec fun p : (ℕ × ℕ × List ℕ) × List ℕ =>
      p.2.all fun x => decide (x.unpair.2 < 2) :=
    Primrec.list_all Primrec.snd
      ((Primrec.nat_lt.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
        (Primrec.const 2)).decide).to₂
  have hcheck : Primrec₂ fun (p : (ℕ × ℕ × List ℕ) × List ℕ) (c : ℕ) =>
      witnessNodeCheck (extractUList p.1.2.2) (p.2.map fun x => x.unpair.1) &&
      (p.2.all fun x => decide (x.unpair.2 < 2)) &&
      compProdEvalCheck p.1.2.2 p.2 c :=
    (Primrec.and.comp
      (Primrec.and.comp (hwit.comp Primrec.fst) (hbit.comp Primrec.fst))
      (primrec_compProdEvalCheck.comp
        (((Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
          (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))).to₂
  have hbranch : Primrec₂ fun (q : ℕ × ℕ × List ℕ) (σ : List ℕ) =>
      if σ.length + (σ.map fun x => x.unpair.1).sum ≤ q.2.1 / 4 then
        (findSingletonCode q.2.2 q.2.1).map fun c =>
          witnessNodeCheck (extractUList q.2.2) (σ.map fun x => x.unpair.1) &&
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
        (extractUList ((List.range k).map ((encodeCompProdInst Z U e).indicator 1)))
        (σ.map fun x => x.unpair.1) &&
      (σ.all fun x => decide (x.unpair.2 < 2)) &&
      compProdEvalCheck ((List.range k).map ((encodeCompProdInst Z U e).indicator 1)) σ
        e.encodeCode) = true ↔ σ ∈ compProdNatTree Z U e := by
  rw [extractUList_eq]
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
        Code.evaln (approxJoinOracle (encodeCompProdInst Z U e) σ) σ.length e
          (Encodable.encode ((σ.take j).map fun x => decide (x.unpair.2 = 1))) = some d →
        d.output = 1 := by
    simp only [compProdEvalCheck, List.all_eq_true, List.mem_range, Nat.lt_succ_iff,
      Code.ofNatCode_encodeCode]
    refine forall₂_congr fun j _ => ?_
    have hor : approxJoinOracleList
        ((List.range k).map ((encodeCompProdInst Z U e).indicator 1)) σ =
        approxJoinOracle (encodeCompProdInst Z U e) σ :=
      funext fun z => approxJoinOracleList_eq rfl (by omega)
    rw [hor]
    cases Code.evaln (approxJoinOracle (encodeCompProdInst Z U e) σ) σ.length e
        (Encodable.encode ((σ.take j).map fun x => decide (x.unpair.2 = 1))) <;> simp
  simp only [Bool.and_eq_true, hw, hbit, hev, compProdNatTree, Set.mem_ofPred_eq, and_assoc]

private theorem compProdTreeStep_iff {Z U : Set ℕ} {e : Code} {n : ℕ} :
    ((∃ k b, compProdTreeStep
        (n, k, (List.range k).map ((encodeCompProdInst Z U e).indicator 1)) = some b) ∧
      ∀ k b, compProdTreeStep
        (n, k, (List.range k).map ((encodeCompProdInst Z U e).indicator 1)) = some b →
        (b = true ↔ n ∈ encodeNatTree (compProdNatTree Z U e))) := by
  cases hd : Encodable.decode₂ (List ℕ) n with
  | none =>
    refine ⟨⟨0, false, by simp [compProdTreeStep, hd]⟩, fun k b hb => ?_⟩
    simp only [compProdTreeStep, hd, Option.some.injEq] at hb
    subst hb
    simp only [Bool.false_eq_true, false_iff]
    rw [mem_encodeTree_iff]
    rintro ⟨σ, -, rfl⟩
    have : Encodable.decode₂ (List ℕ) (Encodable.encode σ) = some σ :=
      Encodable.decode₂_eq_some.2 rfl
    rw [hd] at this
    cases this
  | some σ =>
    have henc : Encodable.encode σ = n := Encodable.decode₂_eq_some.1 hd
    have hmem_iff : n ∈ encodeNatTree (compProdNatTree Z U e) ↔ σ ∈ compProdNatTree Z U e := by
      rw [← henc]
      exact encode_mem_encodeTree_iff
    constructor
    · let M := σ.length + (σ.map fun x => x.unpair.1).sum
      let k := max (4 * M) (2 * e.encodeCode + 2)
      have hfind := (findSingletonCode_eq_some_iff (Z := Z) (U := U) (e := e) (k := k)).2
        ⟨rfl, by omega⟩
      refine ⟨k,
        witnessNodeCheck
          (extractUList ((List.range k).map ((encodeCompProdInst Z U e).indicator 1)))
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
        obtain ⟨rfl, -⟩ := findSingletonCode_eq_some_iff.1 hfind
        rw [compProdTreeNode_iff hM, hmem_iff]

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
      (Primrec.not.comp ((Primrec.eq.comp
        (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)) (Primrec.const 0)).decide))
      ((Primrec.eq.comp
        (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)) (Primrec.const 1)).decide))

private theorem find_encodeNatPath_eq_some_iff (f : ℕ → ℕ) (i k v : ℕ) :
    ((List.range k).find? fun w =>
        decide (((List.range k).map ((encodeNatPath f).indicator 1))[Nat.pair i w]? = some 1)) =
      some v ↔ v = f i ∧ Nat.pair i (f i) < k ∧ f i < k := by
  classical
  rw [List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hsat, idx, hidx, hget, -⟩
    have hvk : v < k := by
      have : idx = v := by simpa [List.getElem_range] using hget
      rw [List.length_range] at hidx
      omega
    simp only [decide_eq_true_eq] at hsat
    have hpk : Nat.pair i v < k := by
      by_contra hge
      rw [List.getElem?_eq_none (by simp; omega)] at hsat; simp at hsat
    have hval : (encodeNatPath f).indicator 1 (Nat.pair i v) = 1 := by
      rw [List.getElem?_map, List.getElem?_range hpk, Option.map_some, Option.some.injEq] at hsat
      exact hsat
    have hv : v = f i := by
      by_contra hne
      have := Set.indicator_of_notMem (by rwa [pair_mem_encodeNatPath_iff, eq_comm]) (1 : ℕ → ℕ)
      omega
    exact ⟨hv, hv ▸ hpk, hv ▸ hvk⟩
  · rintro ⟨rfl, hpk, hvk⟩
    refine ⟨?_, f i, by simp [hvk], by simp, fun j hj => ?_⟩
    · simp only [decide_eq_true_eq, List.getElem?_map, List.getElem?_range hpk, Option.map_some,
        Option.some.injEq]
      exact Set.indicator_of_mem (pair_mem_encodeNatPath_iff.2 rfl) _
    · simp only [List.getElem_range, Bool.not_eq_true', decide_eq_false_iff_not]
      by_cases hjp : Nat.pair i j < k
      · simp only [List.getElem?_map, List.getElem?_range hjp, Option.map_some, Option.some.injEq]
        rw [Set.indicator_of_notMem (by rw [pair_mem_encodeNatPath_iff]; omega)]
        decide
      · rw [List.getElem?_eq_none (by simp; omega)]
        simp

/-- `WKL * TJ` strongly Weihrauch-reduces to König's lemma. -/
theorem wkl_compProd_tj_strongWeihrauchReducible_kl :
    Problem.wkl * Problem.tj ≤_sW Problem.kl := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_code_computesCharFun_rfindOpt_answers primrec_compProdTreeStep
  obtain ⟨Ψ, hΨ⟩ := exists_code_computesCharFun_rfindOpt_answers primrec_decodeCompProdPathOpt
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
    have hfnd := (find_encodeNatPath_eq_some_iff f (m / 2) k (f (m / 2))).2
      ⟨rfl, by omega, by omega⟩
    refine ⟨k,
      if m % 2 = 0 then decide ((f (m / 2)).unpair.1 ≠ 0) else decide ((f (m / 2)).unpair.2 = 1),
      ?_⟩
    dsimp only [decodeCompProdPathOpt]
    rw [hfnd, Option.map_some]
  · simp only [decodeCompProdPathOpt, Option.map_eq_some_iff] at hb
    obtain ⟨v, hfnd, rfl⟩ := hb
    obtain ⟨rfl, -, -⟩ := (find_encodeNatPath_eq_some_iff f (m / 2) k v).1 hfnd
    rw [Set.mem_join]
    rcases Nat.mod_two_eq_zero_or_one m with hpar | hpar
    · simp only [hpar, ↓reduceIte, zero_ne_one, false_and, or_false, true_and, decide_eq_true_eq,
        hf1, witnessCode_ne_zero_iff, ← mem_jump_iff_exists_jumpMatrix]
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
    change TuringReducible (encodeCompProdInst ∅ ∅ e).oracle (∅ : Set ℕ).oracle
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
