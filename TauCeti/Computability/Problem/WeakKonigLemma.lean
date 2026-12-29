/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Problem.Iteration
public import TauCeti.Computability.Problem.KonigLemma
public import TauCeti.SecondOrderArithmetic.OmegaModels.JumpIdeal
public import TauCeti.SecondOrderArithmetic.OmegaModels.PA
import TauCeti.Computability.Primrec.Basic
import TauCeti.Computability.SingleOracle.BitString
import TauCeti.Computability.SingleOracle.Staged.Search
import TauCeti.Data.PFun.Basic
import TauCeti.SecondOrderArithmetic.OmegaModels.ConeAvoidance
import TauCeti.SecondOrderArithmetic.OmegaModels.KleeneTree
import TauCeti.SecondOrderArithmetic.OmegaModels.LowBasis

/-!
# Weak König's lemma: PA characterizations, basis properties, and multi-application closure

This file develops the reverse-mathematics theory of weak König's lemma `Problem.wkl` as an
instance–solution problem. It introduces the two PA-degree complexity predicates on problems:

* `P.CodesPA`: relative to every set `A`, some `A`-computable instance has only solutions `Y`
  for which `Y ⊕ A` has PA degree over `A`;
* `P.AdmitsPASolutions`: for every `A` and every `D` of PA degree over `A`, every `A`-computable
  instance has a solution `Y` with `Y ⊕ A ≤_T D`.

These predicates characterize the computable degree of `Problem.wkl` from both sides:
`P ≤_c Problem.wkl` (equivalently `P ≤_sc Problem.wkl`) iff `P.AdmitsPASolutions`, and
`Problem.wkl ≤_c P` iff `P.CodesPA`. Combined with the relativized Low Basis Theorem and the
Relativized Simultaneous Cone Avoidance Basis Theorem, `Problem.wkl` admits low solutions, cone
avoidance, and PA solutions, codes PA degrees, and does not code the jump.

On `ω`-models, a Turing ideal satisfies `Problem.wkl` iff it is a Scott set, and a Turing ideal
satisfies `Problem.tj` iff it is a jump ideal. This yields the strict `ω`-model separations
`Id <_ω WKL <_ω TJ` and `WKL <_ω KL` (with `Id ≤_sW WKL`, `WKL ≤_c TJ`, and `WKL ≤_c KL`).
Finally, density of PA degrees (`IsPAOver.exists_between`) collapses any finite number of adaptive
calls to `Problem.wkl` back to a single call, showing that neither `Problem.tj` nor `Problem.kl`
reduces to any finite number of adaptive applications of `Problem.wkl`.

## Main definitions

* `TauCeti.ReverseMathematics.Problem.CodesPA`: `P` codes PA degrees.
* `TauCeti.ReverseMathematics.Problem.AdmitsPASolutions`: `P` admits solutions in every PA degree.

## Main results

* `TauCeti.ReverseMathematics.Problem.wkl_admitsLowSolutions`,
  `TauCeti.ReverseMathematics.Problem.wkl_admitsConeAvoidance`,
  `TauCeti.ReverseMathematics.Problem.wkl_admitsPASolutions`,
  `TauCeti.ReverseMathematics.Problem.wkl_codesPA`,
  `TauCeti.ReverseMathematics.Problem.wkl_not_codesJump`: basis and PA properties of `WKL`.
* `TauCeti.ReverseMathematics.admitsPASolutions_iff_computableReducible_wkl`,
  `TauCeti.ReverseMathematics.admitsPASolutions_iff_strongComputableReducible_wkl`,
  `TauCeti.ReverseMathematics.codesPA_iff_wkl_computableReducible`: universal characterizations of
  `Problem.wkl`.
* `TauCeti.ReverseMathematics.modelsProblem_wkl_iff_isScottSet`,
  `TauCeti.ReverseMathematics.isScottSet_iff_modelsProblem_wkl`,
  `TauCeti.ReverseMathematics.isJumpIdeal_iff_modelsProblem_tj`: `ω`-model characterizations.
* `TauCeti.ReverseMathematics.id_strongWeihrauchReducible_wkl`,
  `TauCeti.ReverseMathematics.not_wkl_omegaModelReducible_id`,
  `TauCeti.ReverseMathematics.wkl_computableReducible_tj`,
  `TauCeti.ReverseMathematics.not_tj_omegaModelReducible_wkl`,
  `TauCeti.ReverseMathematics.wkl_computableReducible_kl`,
  `TauCeti.ReverseMathematics.not_kl_omegaModelReducible_wkl`: strict separations.
* `TauCeti.ReverseMathematics.computableReducibleIter_wkl_iff`,
  `TauCeti.ReverseMathematics.not_computableReducibleIter_tj_wkl`,
  `TauCeti.ReverseMathematics.not_computableReducibleIter_kl_wkl`: multi-application closure for
  `Problem.wkl`.

## References

* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, Sections 2.8, 3.6, 4.2, 4.5, and 4.6.
* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, Section VIII.2.
-/

public section

open TauCeti.SecondOrderArithmetic TauCeti.Oracle.Single

namespace TauCeti.ReverseMathematics

/-! ### PA complexity predicates -/

namespace Problem

variable {P : Problem}

/-- `P` **codes PA degrees** when relative to every set `A`, some `A`-computable instance has
only solutions `Y` for which `Y ⊕ A` has PA degree over `A`. -/
def CodesPA (P : Problem) : Prop :=
  ∀ A : Set ℕ, ∃ X ∈ P.instances, TuringReducible X.oracle A.oracle ∧
    ∀ Y ∈ P.solutions X, IsPAOver (Y.join A) A

theorem codesPA_iff :
    P.CodesPA ↔ ∀ A : Set ℕ, ∃ X ∈ P.instances, TuringReducible X.oracle A.oracle ∧
      ∀ Y ∈ P.solutions X, IsPAOver (Y.join A) A :=
  Iff.rfl

/-- `P` **admits solutions in PA degrees** when for every set `A` and every `D` of PA degree over
`A`, every `A`-computable instance of `P` has a solution `Y` with `Y ⊕ A ≤_T D`. -/
def AdmitsPASolutions (P : Problem) : Prop :=
  ∀ A D : Set ℕ, IsPAOver D A → ∀ X ∈ P.instances, TuringReducible X.oracle A.oracle →
    ∃ Y ∈ P.solutions X, TuringReducible (Y.join A).oracle D.oracle

theorem admitsPASolutions_iff :
    P.AdmitsPASolutions ↔
      ∀ A D : Set ℕ, IsPAOver D A → ∀ X ∈ P.instances, TuringReducible X.oracle A.oracle →
        ∃ Y ∈ P.solutions X, TuringReducible (Y.join A).oracle D.oracle :=
  Iff.rfl

/-- Because every `D` of PA degree over `A` computes `A`, requiring `Y ⊕ A ≤_T D` in
`AdmitsPASolutions` is equivalent to requiring `Y ≤_T D`. -/
theorem admitsPASolutions_iff_turingReducible :
    P.AdmitsPASolutions ↔
      ∀ A D : Set ℕ, IsPAOver D A → ∀ X ∈ P.instances, TuringReducible X.oracle A.oracle →
        ∃ Y ∈ P.solutions X, TuringReducible Y.oracle D.oracle := by
  refine forall_congr' fun A => forall_congr' fun D => imp_congr_right fun hDA =>
    forall_congr' fun X => imp_congr_right fun _ => imp_congr_right fun _ =>
    exists_congr fun Y => and_congr_right fun _ => ?_
  exact ⟨fun h => Set.turingReducible_join_left.trans h,
    fun h => Set.join_turingReducible h hDA.turingReducible⟩

/-- Every problem coding the jump codes PA degrees. -/
theorem CodesJump.codesPA (hP : P.CodesJump) : P.CodesPA := by
  intro A
  obtain ⟨X, hX, hXA, hsol⟩ := codesJump_iff.1 hP A
  exact ⟨X, hX, hXA, fun Y hY => (isPAOver_jump A).mono (hsol Y hY) (TuringReducible.refl _)⟩

/-- No problem coding PA degrees admits computable solutions. -/
theorem CodesPA.not_admitsComputableSolutions (hP : P.CodesPA) :
    ¬P.AdmitsComputableSolutions := by
  intro hc
  obtain ⟨X, hX, hXA, hsol⟩ := hP ∅
  obtain ⟨Y, hY, hYX⟩ := admitsComputableSolutions_iff.1 hc X hX
  exact (hsol Y hY).not_turingReducible (Set.join_turingReducible (hYX.trans hXA) .rfl)

/-- Every problem admitting computable solutions admits solutions in PA degrees. -/
theorem AdmitsComputableSolutions.admitsPASolutions (hP : P.AdmitsComputableSolutions) :
    P.AdmitsPASolutions := by
  intro A D hDA X hX hXA
  obtain ⟨Y, hY, hYX⟩ := admitsComputableSolutions_iff.1 hP X hX
  exact ⟨Y, hY, Set.join_turingReducible (hYX.trans (hXA.trans hDA.turingReducible))
    hDA.turingReducible⟩

/-- No problem coding the jump admits solutions in PA degrees (using a low Scott set). -/
theorem CodesJump.not_admitsPASolutions (hP : P.CodesJump) : ¬P.AdmitsPASolutions := by
  intro hPA
  obtain ⟨S, hS, hlow⟩ := exists_low_scottSet
  obtain ⟨_, hmem⟩ := isScottSet_iff_forall_exists_isPAOver.1 hS
  obtain ⟨D, hDS, hD⟩ := hmem ∅ hS.empty_mem
  obtain ⟨X, hX, hXA, hsol⟩ := codesJump_iff.1 hP ∅
  obtain ⟨Y, hY, hYD⟩ := hPA ∅ D hD X hX hXA
  exact Set.not_low_jump ∅ ((hlow D hDS).of_turingReducible ((hsol Y hY).trans hYD))

end Problem

/-! ### Preservation under computable reducibility -/

/-- Computable reducibility preserves coding PA degrees upward. -/
theorem ComputableReducible.codesPA {P Q : Problem} (h : P ≤_c Q) (hP : P.CodesPA) :
    Q.CodesPA := by
  intro A
  obtain ⟨X, hX, hXA, hsol⟩ := Problem.codesPA_iff.1 hP A
  obtain ⟨X', hX', hX'A, hback⟩ := h.exists_instance_of_turingReducible hX hXA
  refine ⟨X', hX', hX'A, fun Y' hY' => ?_⟩
  obtain ⟨Y, hY, hred⟩ := hback Y' hY'
  exact (hsol Y hY).mono hred (TuringReducible.refl _)

/-- Computable reducibility preserves admitting solutions in PA degrees downward. -/
theorem ComputableReducible.admitsPASolutions {P Q : Problem} (h : P ≤_c Q)
    (hQ : Q.AdmitsPASolutions) : P.AdmitsPASolutions := by
  intro A D hDA X hX hXA
  obtain ⟨X', hX', hX'A, hback⟩ := h.exists_instance_of_turingReducible hX hXA
  obtain ⟨Y', hY', hY'D⟩ := Problem.admitsPASolutions_iff.1 hQ A D hDA X' hX' hX'A
  obtain ⟨Y, hY, hred⟩ := hback Y' hY'
  exact ⟨Y, hY, hred.trans hY'D⟩

/-! ### Basis and PA properties of `WKL`, `TJ`, and `KL` -/

namespace Problem

/-- Weak König's lemma admits low solutions (the relativized Low Basis Theorem). -/
theorem wkl_admitsLowSolutions : wkl.AdmitsLowSolutions := by
  refine admitsLowSolutions_iff.2 fun A X hX hXA => ?_
  obtain ⟨T, hT, rfl⟩ := mem_instances_wkl.1 hX
  let T' : Descriptive.tree Bool := ⟨T, isTree_def.1 hT.isTree⟩
  obtain ⟨f, hf, hlow⟩ := low_basis_theorem A T' hT.infinite (encodeTree_def (T := T) ▸ hXA)
  exact ⟨pathSet f, pathSet_mem_solutions_wkl.2 ⟨hT, isPath_iff.2 (Descriptive.Tree.mem_body.1 hf)⟩,
    pathSet_def f ▸ hlow⟩

/-- Weak König's lemma admits cone avoidance (the relativized cone-avoidance basis theorem). -/
theorem wkl_admitsConeAvoidance : wkl.AdmitsConeAvoidance := by
  refine admitsConeAvoidance_iff.2 fun A C X hCA hX hXA => ?_
  obtain ⟨T, hT, rfl⟩ := mem_instances_wkl.1 hX
  let T' : Descriptive.tree Bool := ⟨T, isTree_def.1 hT.isTree⟩
  obtain ⟨f, hf, havoid⟩ := exists_path_not_turingReducible_join hCA T' hT.infinite
    (encodeTree_def (T := T) ▸ hXA)
  exact ⟨pathSet f, pathSet_mem_solutions_wkl.2 ⟨hT, isPath_iff.2 (Descriptive.Tree.mem_body.1 hf)⟩,
    pathSet_def f ▸ havoid⟩

/-- Weak König's lemma admits solutions in every PA degree. -/
theorem wkl_admitsPASolutions : wkl.AdmitsPASolutions := by
  intro A D hDA X hX hXA
  obtain ⟨T, hT, rfl⟩ := mem_instances_wkl.1 hX
  obtain ⟨f, hf, hfD⟩ := isPAOver_iff.1 hDA T hT hXA
  exact ⟨pathSet f, pathSet_mem_solutions_wkl.2 ⟨hT, hf⟩,
    Set.join_turingReducible hfD hDA.turingReducible⟩

/-- Weak König's lemma codes PA degrees (via the relativized binary tree of `DNC₂` functions). -/
theorem wkl_codesPA : wkl.CodesPA := by
  intro A
  obtain ⟨T, hinf, hred, hbr⟩ :=
    exists_turingReducible_infinite_tree_bool_isBranch_iff_eval_ne A
  have hT : IsInfiniteBinaryTree (T : Set (List Bool)) :=
    isInfiniteTree_iff.2 ⟨isTree_def.2 T.prop, hinf⟩
  refine ⟨encodeTree (T : Set (List Bool)), encodeTree_mem_instances_wkl.2 hT,
    by rwa [encodeTree_def], fun Y hY => ?_⟩
  obtain ⟨S, -, hST, f, hf, rfl⟩ := mem_solutions_wkl.1 hY
  obtain rfl := encodeTree_injective hST
  have hdnc : IsDNC2 A f := isDNC2_iff.2 ((hbr f).1 ((isPath_iff_isBranch hT.isTree).1 hf))
  exact (isPAOver_iff_exists_computableIn_DNC2 _ A).2
    ⟨f, (turingReducible_pathSet_iff_computableIn f _).1 Set.turingReducible_join_left, hdnc⟩

/-- Weak König's lemma does not admit computable solutions. -/
theorem wkl_not_admitsComputableSolutions : ¬wkl.AdmitsComputableSolutions :=
  wkl_codesPA.not_admitsComputableSolutions

/-- Weak König's lemma does not code the jump (it admits low solutions). -/
theorem wkl_not_codesJump : ¬wkl.CodesJump :=
  fun h => h.not_admitsLowSolutions wkl_admitsLowSolutions

/-- The Turing jump problem codes PA degrees. -/
theorem tj_codesPA : tj.CodesPA :=
  tj_codesJump.codesPA

/-- König's lemma codes PA degrees. -/
theorem kl_codesPA : kl.CodesPA :=
  kl_codesJump.codesPA

/-- The Turing jump problem does not admit solutions in PA degrees. -/
theorem tj_not_admitsPASolutions : ¬tj.AdmitsPASolutions :=
  tj_codesJump.not_admitsPASolutions

/-- König's lemma does not admit solutions in PA degrees. -/
theorem kl_not_admitsPASolutions : ¬kl.AdmitsPASolutions :=
  kl_codesJump.not_admitsPASolutions

end Problem

/-! ### Universal characterizations of `Problem.wkl` -/

/-- A problem admits solutions in PA degrees iff it strongly computably reduces to `Problem.wkl`. -/
theorem admitsPASolutions_iff_strongComputableReducible_wkl {P : Problem} :
    P.AdmitsPASolutions ↔ P ≤_sc Problem.wkl := by
  constructor
  · intro h
    refine strongComputableReducible_iff.2 fun X hX => ?_
    obtain ⟨T, hinf, hred, hbr⟩ :=
      exists_turingReducible_infinite_tree_bool_isBranch_iff_eval_ne X
    have hT : IsInfiniteBinaryTree (T : Set (List Bool)) :=
      isInfiniteTree_iff.2 ⟨isTree_def.2 T.prop, hinf⟩
    refine ⟨encodeTree (T : Set (List Bool)), Problem.encodeTree_mem_instances_wkl.2 hT,
      by rwa [encodeTree_def], fun Y' hY' => ?_⟩
    obtain ⟨S, -, hST, f, hf, rfl⟩ := Problem.mem_solutions_wkl.1 hY'
    obtain rfl := encodeTree_injective hST
    have hPA : IsPAOver (pathSet f) X :=
      (isPAOver_iff_exists_computableIn_DNC2 (pathSet f) X).2
        ⟨f, (turingReducible_pathSet_iff_computableIn f (pathSet f)).1 .rfl,
          isDNC2_iff.2 ((hbr f).1 ((isPath_iff_isBranch hT.isTree).1 hf))⟩
    obtain ⟨Y, hY, hYX⟩ :=
      Problem.admitsPASolutions_iff_turingReducible.1 h X (pathSet f) hPA X hX .rfl
    exact ⟨Y, hY, hYX⟩
  · intro h
    exact h.computableReducible.admitsPASolutions Problem.wkl_admitsPASolutions

/-- A problem admits solutions in PA degrees iff it computably reduces to `Problem.wkl`. -/
theorem admitsPASolutions_iff_computableReducible_wkl {P : Problem} :
    P.AdmitsPASolutions ↔ P ≤_c Problem.wkl :=
  ⟨fun h => (admitsPASolutions_iff_strongComputableReducible_wkl.1 h).computableReducible,
   fun h => h.admitsPASolutions Problem.wkl_admitsPASolutions⟩

/-- Reducing computably to `Problem.wkl` is equivalent to reducing strongly computably to
`Problem.wkl`. -/
theorem computableReducible_wkl_iff_strongComputableReducible_wkl {P : Problem} :
    P ≤_c Problem.wkl ↔ P ≤_sc Problem.wkl :=
  admitsPASolutions_iff_computableReducible_wkl.symm.trans
    admitsPASolutions_iff_strongComputableReducible_wkl

/-- A problem codes PA degrees iff `Problem.wkl` computably reduces to it. -/
theorem codesPA_iff_wkl_computableReducible {P : Problem} :
    P.CodesPA ↔ Problem.wkl ≤_c P := by
  constructor
  · intro h
    refine computableReducible_iff.2 fun X hX => ?_
    obtain ⟨T, hT, rfl⟩ := Problem.mem_instances_wkl.1 hX
    obtain ⟨X', hX', hX'T, hsol⟩ := Problem.codesPA_iff.1 h (encodeTree T)
    refine ⟨X', hX', hX'T, fun Y' hY' => ?_⟩
    obtain ⟨f, hf, hfred⟩ := isPAOver_iff.1 (hsol Y' hY') T hT .rfl
    exact ⟨pathSet f, Problem.pathSet_mem_solutions_wkl.2 ⟨hT, hf⟩,
      hfred.trans (Set.join_turingReducible
        Set.turingReducible_join_right Set.turingReducible_join_left)⟩
  · intro h
    exact h.codesPA Problem.wkl_codesPA

/-! ### `ω`-model characterizations and strict separations -/

/-- A Turing ideal satisfies `Problem.wkl` iff it is a Scott set. -/
theorem modelsProblem_wkl_iff_isScottSet {S : Set (Set ℕ)} (hS : IsTuringIdeal S) :
    ModelsProblem S Problem.wkl ↔ IsScottSet S := by
  refine ⟨fun h => isScottSet_iff.2 ⟨hS, fun {T} hT hTS => ?_⟩,
    fun h => modelsProblem_iff.2 fun X hX hXS => ?_⟩
  · obtain ⟨Y, hY, hYS⟩ := modelsProblem_iff.1 h (encodeTree T)
      (Problem.encodeTree_mem_instances_wkl.2 hT) hTS
    obtain ⟨T', -, hT'eq, f, hf, rfl⟩ := Problem.mem_solutions_wkl.1 hY
    exact ⟨f, encodeTree_injective hT'eq ▸ hf, hYS⟩
  · obtain ⟨T, hT, rfl⟩ := Problem.mem_instances_wkl.1 hX
    obtain ⟨f, hf, hfS⟩ := h.has_path hT hXS
    exact ⟨pathSet f, Problem.pathSet_mem_solutions_wkl.2 ⟨hT, hf⟩, hfS⟩

/-- A collection of sets is a Scott set iff it is a Turing ideal satisfying `Problem.wkl`. -/
theorem isScottSet_iff_modelsProblem_wkl {S : Set (Set ℕ)} :
    IsScottSet S ↔ IsTuringIdeal S ∧ ModelsProblem S Problem.wkl :=
  ⟨fun h => ⟨h.toIsTuringIdeal, (modelsProblem_wkl_iff_isScottSet h.toIsTuringIdeal).2 h⟩,
   fun ⟨hT, hW⟩ => (modelsProblem_wkl_iff_isScottSet hT).1 hW⟩

/-- A collection of sets is a jump ideal iff it is a Turing ideal satisfying `Problem.tj`. -/
theorem isJumpIdeal_iff_modelsProblem_tj {S : Set (Set ℕ)} :
    IsJumpIdeal S ↔ IsTuringIdeal S ∧ ModelsProblem S Problem.tj := by
  rw [isJumpIdeal_iff, modelsProblem_tj_iff]

private def matchesBits (w : List Bool) (τ : List ℕ) : Bool :=
  (List.range w.length).all fun z => τ.getD z 0 == (w.getD z false).toNat

private theorem primrec₂_matchesBits : Primrec₂ matchesBits := by
  have hrel : PrimrecRel fun (z : ℕ) (p : List Bool × List ℕ) =>
      p.2.getD z 0 = (p.1.getD z false).toNat :=
    Primrec.eq.comp
      ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
      (Primrec.bool_toNat.comp
        ((Primrec.list_getD false).comp (Primrec.fst.comp Primrec.snd) Primrec.fst))
  have hall : PrimrecPred fun p : List Bool × List ℕ =>
      ∀ z ∈ List.range p.1.length, p.2.getD z 0 = (p.1.getD z false).toNat :=
    PrimrecRel.comp hrel.forall_mem_list
      (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)) Primrec.id
  exact hall.decide.of_eq fun ⟨w, τ⟩ =>
    Bool.eq_iff_iff.2 (by simp [matchesBits, List.all_eq_true, beq_iff_eq])

private theorem matchesBits_map_indicator_iff (X : Set ℕ) (w : List Bool) :
    matchesBits w ((List.range w.length).map (X.indicator 1)) = true ↔ X.ExtendsBits w := by
  rw [Set.extendsBits_iff_getElem]
  simp only [matchesBits, List.all_eq_true, List.mem_range, beq_iff_eq]
  refine forall₂_congr fun z hz => ?_
  simp [List.getD_eq_getElem?_getD, hz]
  by_cases hmem : z ∈ X <;> cases hb : w[z] <;> simp [hmem]

/-- Uniform code computing the encoded binary tree `{w : List Bool | X.ExtendsBits w}` from
`X.oracle`. -/
private theorem exists_code_computesCharFun_encodeTree_extendsBits :
    ∃ Φ : Code, ∀ X : Set ℕ,
      ComputesCharFun X.oracle Φ (encodeTree {w : List Bool | X.ExtendsBits w}) := by
  let g : ℕ × ℕ × List ℕ → ℕ := fun q =>
    ((Encodable.decode₂ (List Bool) q.1).elim false fun w => matchesBits w q.2.2).toNat
  have hg : Primrec g :=
    (Primrec.bool_toNat.comp <|
      Primrec.option_casesOn (Primrec.decode₂.comp Primrec.fst) (Primrec.const false)
        (primrec₂_matchesBits.comp Primrec.snd
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).to₂).of_eq
      fun q => by cases hd : Encodable.decode₂ (List Bool) q.1 <;> simp [g, hd]
  obtain ⟨ca, hca⟩ := Code.exists_code_answers_apply hg
  obtain ⟨cp, hcp⟩ := Code.exists_code_of_computable (g := fun n =>
    Nat.pair n ((Encodable.decode₂ (List Bool) n).elim 0 List.length)) <|
    Primrec.to_comp <| Primrec₂.natPair.comp Primrec.id <|
      (Primrec.option_casesOn Primrec.decode₂ (Primrec.const 0)
        (Primrec.list_length.comp Primrec.snd).to₂).of_eq
        fun n => by cases Encodable.decode₂ (List Bool) n <;> simp
  refine ⟨.comp ca cp, fun X => computesCharFun_iff.2 (funext fun n => ?_)⟩
  classical
  have hO : X.oracle = ((X.indicator 1 : ℕ → ℕ) : ℕ →. ℕ) := funext fun z => Set.oracle_apply X z
  rw [hO, Code.eval_comp, hcp, PFun.some_bind, hca, Set.oracle_apply, Set.indicator_apply]
  simp only [Part.some_inj]
  cases hd : Encodable.decode₂ (List Bool) n with
  | none =>
    have hnot : n ∉ encodeTree {w : List Bool | X.ExtendsBits w} := by
      rw [mem_encodeTree_iff]
      rintro ⟨w, -, rfl⟩
      simp [Encodable.decode₂_encode] at hd
    simp [g, hd, hnot]
  | some w =>
    have hw : Encodable.encode w = n := Encodable.decode₂_eq_some.1 hd
    have hmem_iff : n ∈ encodeTree {v : List Bool | X.ExtendsBits v} ↔ X.ExtendsBits w := by
      rw [← hw, encode_mem_encodeTree_iff]; rfl
    have hiff := matchesBits_map_indicator_iff X w
    by_cases hExt : X.ExtendsBits w
    · simp [g, hd, hiff.2 hExt, hmem_iff.2 hExt]
    · have hfalse : matchesBits w ((List.range w.length).map (X.indicator 1)) = false :=
        Bool.eq_false_iff.2 (mt hiff.1 hExt)
      simp [g, hd, hfalse, mt hmem_iff.1 hExt]

/-- The identity problem strongly Weihrauch-reduces to `Problem.wkl`. -/
theorem id_strongWeihrauchReducible_wkl : Problem.id ≤_sW Problem.wkl := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_code_computesCharFun_encodeTree_extendsBits
  refine strongWeihrauchReducible_iff.2 ⟨Φ, .oracle, fun X _ => ?_⟩
  let T : Set (List Bool) := {w | X.ExtendsBits w}
  have hpathX : IsPath (fun n => decide (n ∈ X)) T :=
    isPath_iff.2 fun _ => Set.extendsBits_iff_getElem.2 fun _ _ => by
      simp [Descriptive.Tree.initialSegment_def]
  have hT : IsInfiniteBinaryTree T :=
    isInfiniteTree_iff.2
      ⟨isTree_iff.2 fun _ _ h => Set.ExtendsBits.of_prefix h (List.prefix_append _ _),
       hpathX.infinite⟩
  refine ⟨encodeTree T, Problem.encodeTree_mem_instances_wkl.2 hT, hΦ X, fun Y hY => ?_⟩
  obtain ⟨S, -, hST, f, hf, rfl⟩ := Problem.mem_solutions_wkl.1 hY
  obtain rfl := encodeTree_injective hST
  have hfX : pathSet f = X := Set.ext fun n => by
    have h := (isPath_iff.1 hf (n + 1)).mem_iff_getElem (z := n) (by simp)
    rw [Descriptive.Tree.getElem_initialSegment] at h
    simpa [mem_pathSet_iff] using h.symm
  rw [hfX]
  exact ⟨X, Problem.mem_solutions_id.2 rfl, computesCharFun_oracle X⟩

/-- `Problem.wkl` does not `ω`-model reduce to `Problem.id` (witnessed by `REC`). -/
theorem not_wkl_omegaModelReducible_id : ¬Problem.wkl ≤_ω Problem.id := fun h =>
  not_isScottSet_REC ((modelsProblem_wkl_iff_isScottSet isTuringIdeal_REC).1
    (omegaModelReducible_iff.1 h REC isTuringIdeal_REC (modelsProblem_id REC)))

/-- `Problem.wkl` computably reduces to `Problem.tj`. -/
theorem wkl_computableReducible_tj : Problem.wkl ≤_c Problem.tj :=
  codesPA_iff_wkl_computableReducible.1 Problem.tj_codesPA

/-- `Problem.tj` does not `ω`-model reduce to `Problem.wkl` (witnessed by a low Scott set). -/
theorem not_tj_omegaModelReducible_wkl : ¬Problem.tj ≤_ω Problem.wkl := by
  intro h
  obtain ⟨S, hS, hlow⟩ := exists_low_scottSet
  have htj := omegaModelReducible_iff.1 h S hS.toIsTuringIdeal
    ((modelsProblem_wkl_iff_isScottSet hS.toIsTuringIdeal).2 hS)
  exact Set.not_low_jump ∅ (hlow _ (modelsProblem_tj_iff.1 htj ∅ hS.empty_mem))

/-- `Problem.wkl` computably reduces to `Problem.kl`. -/
theorem wkl_computableReducible_kl : Problem.wkl ≤_c Problem.kl :=
  codesPA_iff_wkl_computableReducible.1 Problem.kl_codesPA

/-- `Problem.kl` does not `ω`-model reduce to `Problem.wkl`. -/
theorem not_kl_omegaModelReducible_wkl : ¬Problem.kl ≤_ω Problem.wkl := fun h =>
  not_tj_omegaModelReducible_wkl
    ((codesJump_iff_tj_computableReducible.1 Problem.kl_codesJump).omegaModelReducible.trans h)

/-- `Problem.kl` does not computably reduce to `Problem.wkl`. -/
theorem not_kl_computableReducible_wkl : ¬Problem.kl ≤_c Problem.wkl :=
  fun h => not_kl_omegaModelReducible_wkl h.omegaModelReducible

/-! ### Multi-application closure for `Problem.wkl` -/

/-- Any target computable from `A` using `m` adaptive calls to `Problem.wkl` has a member
computable in every set `D` of PA degree over `A` (by density of PA degrees). -/
theorem ComputesInApps.exists_turingReducible_of_isPAOver {m : ℕ} {A D : Set ℕ} {T : Set (Set ℕ)}
    (h : ComputesInApps Problem.wkl m A T) (hDA : IsPAOver D A) :
    ∃ Y ∈ T, TuringReducible Y.oracle D.oracle := by
  induction m generalizing A D with
  | zero =>
    obtain ⟨Y, hY, hYA⟩ := computesInApps_zero.1 h
    exact ⟨Y, hY, hYA.trans hDA.turingReducible⟩
  | succ m ih =>
    obtain ⟨X', hX', hX'A, hcont⟩ := computesInApps_succ.1 h
    obtain ⟨B, hBA, hDB⟩ := hDA.exists_between
    obtain ⟨Y', hY', hY'B⟩ := Problem.wkl_admitsPASolutions A B hBA X' hX' hX'A
    have hswap : TuringReducible (A.join Y').oracle B.oracle :=
      Set.join_turingReducible (Set.turingReducible_join_right.trans hY'B)
        (Set.turingReducible_join_left.trans hY'B)
    exact ih (hcont Y' hY') (hDB.mono .rfl hswap)

/-- Any problem computably reducible to finitely many adaptive applications of `Problem.wkl`
already computably reduces to a single application of `Problem.wkl`
(Dzhafarov–Mummert, Proposition 4.5.5). -/
theorem computableReducible_wkl_of_computableReducibleIter {m : ℕ} {P : Problem}
    (h : ComputableReducibleIter m P Problem.wkl) : P ≤_c Problem.wkl :=
  admitsPASolutions_iff_computableReducible_wkl.1 <|
    Problem.admitsPASolutions_iff_turingReducible.2 fun _ _ hDA X hX hXA =>
      ((computableReducibleIter_iff.1 h X hX).of_turingReducible hXA)
        |>.exists_turingReducible_of_isPAOver hDA

/-- For every `m ≥ 1`, adaptive reducibility to `m` applications of `Problem.wkl` is equivalent
to computable reducibility to `Problem.wkl`. -/
theorem computableReducibleIter_wkl_iff {m : ℕ} (hm : 1 ≤ m) {P : Problem} :
    ComputableReducibleIter m P Problem.wkl ↔ P ≤_c Problem.wkl := by
  refine ⟨computableReducible_wkl_of_computableReducibleIter, fun h => ?_⟩
  have hcomp : ComputablePred (· ∈ encodeTree (Set.univ : Set (List Bool))) :=
    (Set.turingReducible_empty_iff _).1 <| turingReducible_encodeTree_iff.2 <|
      ArithmeticalHierarchy.isSigma_zero_iff.2
        ⟨fun _ => true, ComputableIn.const true, fun _ => by simp⟩
  exact (computableReducibleIter_one_iff.2 h).of_le hm
    (Problem.encodeTree_mem_instances_wkl.2 isInfiniteTree_univ) hcomp

/-- The Turing jump does not computably reduce to any finite number of adaptive applications of
`Problem.wkl`. -/
theorem not_computableReducibleIter_tj_wkl (m : ℕ) :
    ¬ComputableReducibleIter m Problem.tj Problem.wkl :=
  fun h => not_tj_omegaModelReducible_wkl
    (computableReducible_wkl_of_computableReducibleIter h).omegaModelReducible

/-- König's lemma does not computably reduce to any finite number of adaptive applications of
`Problem.wkl` (Dzhafarov–Mummert, Corollary 4.5.6). -/
theorem not_computableReducibleIter_kl_wkl (m : ℕ) :
    ¬ComputableReducibleIter m Problem.kl Problem.wkl :=
  fun h => not_kl_omegaModelReducible_wkl
    (computableReducible_wkl_of_computableReducibleIter h).omegaModelReducible

end TauCeti.ReverseMathematics
