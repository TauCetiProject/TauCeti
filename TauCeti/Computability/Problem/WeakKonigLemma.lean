/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Problem.PA
import TauCeti.SecondOrderArithmetic.OmegaModels.ConeAvoidance
import TauCeti.SecondOrderArithmetic.OmegaModels.KleeneTree
import TauCeti.SecondOrderArithmetic.OmegaModels.LowBasis

/-!
# Weak König's lemma: PA characterizations, basis properties, and multi-application closure

This file develops the reverse-mathematics theory of weak König's lemma `Problem.wkl` as an
instance–solution problem. Combined with the relativized Low Basis Theorem and the Relativized
Simultaneous Cone Avoidance Basis Theorem, `Problem.wkl` admits low solutions, cone avoidance, and
PA solutions, codes PA degrees (in fact, relative to every `A` some `A`-computable instance has
every solution itself of PA degree over `A`), and does not code the jump.

These facts yield universal characterizations of the computable degree of `Problem.wkl` from both
sides: `P ≤_c Problem.wkl` (equivalently `P ≤_sc Problem.wkl`) iff `P.AdmitsPASolutions`, and
`Problem.wkl ≤_c P` iff `P.CodesPA`. Together with the `ω`-model characterizations of `Problem.wkl`
and `Problem.tj` (in `ScottSet.lean` and `JumpIdeal.lean`), this yields the strict `ω`-model
separations `Id <_ω WKL <_ω TJ` and `WKL <_ω KL` (with `Id ≤_sW WKL`, `WKL ≤_c TJ`, and
`WKL ≤_c KL`).

Finally, applying the PA-preservation theorem for finite adaptive reductions
(`ComputableReducibleIter.admitsPASolutions`, in `TauCeti.Computability.Problem.PA`) collapses any
finite number of adaptive calls to `Problem.wkl` back to a single call, and the `ω`-model
separations imply that neither `Problem.tj` nor `Problem.kl` reduces to any finite number of
adaptive applications of `Problem.wkl`.

## Main results

* `TauCeti.ReverseMathematics.Problem.exists_mem_instances_wkl_forall_isPAOver`: relative to every
  `A`, some `A`-computable instance of `WKL` has every solution of PA degree over `A`.
* `TauCeti.ReverseMathematics.Problem.wkl_admitsLowSolutions`,
  `TauCeti.ReverseMathematics.Problem.wkl_admitsConeAvoidance`,
  `TauCeti.ReverseMathematics.Problem.wkl_admitsPASolutions`,
  `TauCeti.ReverseMathematics.Problem.wkl_codesPA`,
  `TauCeti.ReverseMathematics.Problem.wkl_not_admitsPreservation_not_isPAOver`,
  `TauCeti.ReverseMathematics.Problem.wkl_not_codesJump`: basis and PA properties of `WKL`.
* `TauCeti.ReverseMathematics.admitsPASolutions_iff_computableReducible_wkl`,
  `TauCeti.ReverseMathematics.admitsPASolutions_iff_strongComputableReducible_wkl`,
  `TauCeti.ReverseMathematics.codesPA_iff_wkl_computableReducible`: universal characterizations of
  `Problem.wkl`.
* `TauCeti.ReverseMathematics.Problem.CodesJump.not_admitsPASolutions`,
  `TauCeti.ReverseMathematics.Problem.tj_not_admitsPASolutions`,
  `TauCeti.ReverseMathematics.Problem.kl_not_admitsPASolutions`: problems coding the jump (in
  particular `TJ` and `KL`) do not admit solutions in PA degrees.
* `TauCeti.ReverseMathematics.id_strongWeihrauchReducible_wkl`,
  `TauCeti.ReverseMathematics.not_wkl_omegaModelReducible_id`,
  `TauCeti.ReverseMathematics.wkl_computableReducible_tj`,
  `TauCeti.ReverseMathematics.not_tj_omegaModelReducible_wkl`,
  `TauCeti.ReverseMathematics.wkl_computableReducible_kl`,
  `TauCeti.ReverseMathematics.not_kl_omegaModelReducible_wkl`: strict separations.
* `TauCeti.ReverseMathematics.computableReducible_wkl_of_computableReducibleIter`,
  `TauCeti.ReverseMathematics.computableReducibleIter_wkl_iff`,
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

/-! ### Basis and PA properties of `Problem.wkl` -/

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
  refine admitsPASolutions_iff.2 fun A D hDA X hX hXA => ?_
  obtain ⟨T, hT, rfl⟩ := mem_instances_wkl.1 hX
  obtain ⟨f, hf, hfD⟩ := isPAOver_iff.1 hDA T hT hXA
  exact ⟨pathSet f, pathSet_mem_solutions_wkl.2 ⟨hT, hf⟩,
    Set.join_turingReducible hfD hDA.turingReducible⟩

/-- Relative to every set `A`, the relativized binary tree of `DNC₂(A)` functions gives an
`A`-computable instance of `Problem.wkl` whose every solution `Y` has PA degree over `A`. -/
theorem exists_mem_instances_wkl_forall_isPAOver (A : Set ℕ) :
    ∃ X ∈ wkl.instances, TuringReducible X.oracle A.oracle ∧
      ∀ Y ∈ wkl.solutions X, IsPAOver Y A := by
  obtain ⟨T, hT, hred, hpath⟩ := exists_isInfiniteBinaryTree_isPath_iff_isDNC2 A
  refine ⟨encodeTree T, encodeTree_mem_instances_wkl.2 hT, hred, fun Y hY => ?_⟩
  obtain ⟨S, -, hST, f, hf, rfl⟩ := mem_solutions_wkl.1 hY
  obtain rfl := encodeTree_injective hST
  exact ((hpath f).1 hf).isPAOver_pathSet

/-- Weak König's lemma codes PA degrees (via the relativized binary tree of `DNC₂` functions). -/
theorem wkl_codesPA : wkl.CodesPA := by
  refine codesPA_iff.2 fun A => ?_
  obtain ⟨X, hX, hXA, hsol⟩ := exists_mem_instances_wkl_forall_isPAOver A
  exact ⟨X, hX, hXA, fun Y hY => (hsol Y hY).mono Set.turingReducible_join_left .rfl⟩

/-- Weak König's lemma does not admit computable solutions. -/
theorem wkl_not_admitsComputableSolutions : ¬wkl.AdmitsComputableSolutions :=
  wkl_codesPA.not_admitsComputableSolutions

/-- Weak König's lemma does not preserve avoidance of PA degrees over a base set `A`. -/
theorem wkl_not_admitsPreservation_not_isPAOver (A : Set ℕ) :
    ¬wkl.AdmitsPreservation {X | ¬IsPAOver X A} :=
  wkl_codesPA.not_admitsPreservation_not_isPAOver A

/-- Weak König's lemma does not code the jump (it admits low solutions). -/
theorem wkl_not_codesJump : ¬wkl.CodesJump :=
  fun h => h.not_admitsLowSolutions wkl_admitsLowSolutions

end Problem

/-! ### Universal characterizations of `Problem.wkl` -/

/-- A problem admits solutions in PA degrees iff it strongly computably reduces to `Problem.wkl`. -/
theorem admitsPASolutions_iff_strongComputableReducible_wkl {P : Problem} :
    P.AdmitsPASolutions ↔ P ≤_sc Problem.wkl := by
  constructor
  · intro h
    refine strongComputableReducible_iff.2 fun X hX => ?_
    obtain ⟨X', hX', hX'X, hsol⟩ := Problem.exists_mem_instances_wkl_forall_isPAOver X
    refine ⟨X', hX', hX'X, fun Y' hY' => ?_⟩
    exact Problem.admitsPASolutions_iff_turingReducible.1 h X Y' (hsol Y' hY') X hX .rfl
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

namespace Problem

/-- No problem coding the jump admits solutions in PA degrees. -/
theorem CodesJump.not_admitsPASolutions {P : Problem} (hP : P.CodesJump) :
    ¬P.AdmitsPASolutions :=
  fun h => wkl_not_codesJump ((admitsPASolutions_iff_computableReducible_wkl.1 h).codesJump hP)

/-- The Turing jump problem does not admit solutions in PA degrees. -/
theorem tj_not_admitsPASolutions : ¬tj.AdmitsPASolutions :=
  tj_codesJump.not_admitsPASolutions

/-- König's lemma does not admit solutions in PA degrees. -/
theorem kl_not_admitsPASolutions : ¬kl.AdmitsPASolutions :=
  kl_codesJump.not_admitsPASolutions

end Problem

/-! ### Strict `ω`-model separations -/

/-- The identity problem strongly Weihrauch-reduces to `Problem.wkl`. -/
theorem id_strongWeihrauchReducible_wkl : Problem.id ≤_sW Problem.wkl := by
  obtain ⟨Φ, hΦ⟩ := exists_code_computesCharFun_encodeTree_extendsBits
  refine strongWeihrauchReducible_iff.2 ⟨Φ, .oracle, fun X _ => ?_⟩
  refine ⟨encodeTree {w : List Bool | X.ExtendsBits w},
    Problem.encodeTree_mem_instances_wkl.2 (isInfiniteBinaryTree_setOf_extendsBits X),
    hΦ X, fun Y hY => ?_⟩
  obtain ⟨S, -, hST, f, hf, rfl⟩ := Problem.mem_solutions_wkl.1 hY
  obtain rfl := encodeTree_injective hST
  rw [isPath_setOf_extendsBits_iff.1 hf]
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

/-- Any problem computably reducible to finitely many adaptive applications of `Problem.wkl`
already computably reduces to a single application of `Problem.wkl`
(Dzhafarov–Mummert, Proposition 4.5.5). -/
theorem computableReducible_wkl_of_computableReducibleIter {m : ℕ} {P : Problem}
    (h : ComputableReducibleIter m P Problem.wkl) : P ≤_c Problem.wkl :=
  admitsPASolutions_iff_computableReducible_wkl.1
    (h.admitsPASolutions Problem.wkl_admitsPASolutions)

/-- For every `m ≥ 1`, adaptive reducibility to `m` applications of `Problem.wkl` is equivalent
to computable reducibility to `Problem.wkl`. -/
@[simp]
theorem computableReducibleIter_wkl_iff {m : ℕ} (hm : 1 ≤ m) {P : Problem} :
    ComputableReducibleIter m P Problem.wkl ↔ P ≤_c Problem.wkl :=
  ⟨computableReducible_wkl_of_computableReducibleIter,
   fun h => (computableReducibleIter_one_iff.2 h).of_le Nat.zero_lt_one hm⟩

/-- The Turing jump does not computably reduce to any finite number of adaptive applications of
`Problem.wkl`. -/
theorem not_computableReducibleIter_tj_wkl (m : ℕ) :
    ¬ComputableReducibleIter m Problem.tj Problem.wkl :=
  fun h => not_tj_omegaModelReducible_wkl h.omegaModelReducible

/-- König's lemma does not computably reduce to any finite number of adaptive applications of
`Problem.wkl` (Dzhafarov–Mummert, Corollary 4.5.6). -/
theorem not_computableReducibleIter_kl_wkl (m : ℕ) :
    ¬ComputableReducibleIter m Problem.kl Problem.wkl :=
  fun h => not_kl_omegaModelReducible_wkl h.omegaModelReducible

end TauCeti.ReverseMathematics
