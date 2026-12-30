/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Problem.Cohesive.JockuschStephan
public import TauCeti.Computability.Problem.Preservation
import TauCeti.SecondOrderArithmetic.OmegaModels.KleeneTree

/-!
# Incomparability of weak König's lemma and cohesiveness

This file establishes full `ω`-model and computable incomparability between `Problem.wkl` and
`Problem.coh`:

* `COH ≰_ω WKL` (and hence `COH ≰_c WKL`): by `exists_low_scottSet` there is a Scott set `S`
  consisting entirely of low sets. It models `WKL` (`IsScottSet.modelsProblem_wkl`), yet cannot
  model `COH`, because by the Jockusch–Stephan characterization any `ω`-model of `COH` contains a
  set `X` with `X'` of PA degree over `∅'`, contradicting `X' ≤ᵀ ∅'`.
* `WKL ≰_ω COH` (and hence `WKL ≰_c COH`): starting from any set `A` that is not of PA degree
  over `∅`, `exists_isPAOver_jump_join_not_isPAOver` (in
  `TauCeti.SecondOrderArithmetic.OmegaModels.PA`) produces a set `X` such that `(X ⊕ A)'` has PA
  degree over `A'` while `X ⊕ A` is still not of PA degree over `∅`. By the Jockusch–Stephan
  characterization, `COH` therefore preserves `{X | ¬ IsPAOver X ∅}`, whereas `WKL` does not.
  The general `ω`-model separation theorem yields `WKL ≰_ω COH`.

## Main results

* `TauCeti.ReverseMathematics.coh_not_omegaModelReducible_wkl`,
  `TauCeti.ReverseMathematics.coh_not_computableReducible_wkl`: `COH ≰_ω WKL` and `COH ≰_c WKL`.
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

open TauCeti.SecondOrderArithmetic
open scoped Computability

namespace TauCeti.ReverseMathematics

/-! ### `COH ≰_ω WKL` -/

/-- Cohesiveness is not `ω`-model reducible to weak König's lemma: a low Scott set models `WKL`
but fails `COH` by the Jockusch–Stephan characterization. -/
theorem coh_not_omegaModelReducible_wkl : ¬ Problem.coh ≤_ω Problem.wkl := by
  intro hred
  obtain ⟨S, hS, hlow⟩ := exists_low_scottSet
  have hcoh := omegaModelReducible_iff.1 hred S hS.toIsTuringIdeal hS.modelsProblem_wkl
  obtain ⟨X, hXS, hPA⟩ := (modelsProblem_coh_iff hS.toIsTuringIdeal).1 hcoh ∅ hS.empty_mem
  exact hPA.not_turingReducible (Set.low_iff_jump_turingReducible.1 (hlow X hXS))

/-- Cohesiveness is not computably reducible to weak König's lemma. -/
theorem coh_not_computableReducible_wkl : ¬ Problem.coh ≤_c Problem.wkl :=
  fun h => coh_not_omegaModelReducible_wkl h.omegaModelReducible

/-! ### `WKL ≰_ω COH` -/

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
