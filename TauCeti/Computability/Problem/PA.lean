/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Problem.Iteration
public import TauCeti.SecondOrderArithmetic.OmegaModels.PA

/-!
# PA complexity predicates for instance–solution problems

This file introduces the two PA-degree complexity predicates on instance–solution problems:

* `P.CodesPA`: relative to every set `A`, some `A`-computable instance has only solutions `Y`
  for which `Y ⊕ A` has PA degree over `A`;
* `P.AdmitsPASolutions`: for every `A` and every `D` of PA degree over `A`, every `A`-computable
  instance has a solution `Y` with `Y ⊕ A ≤_T D`.

It establishes the equivalence of `AdmitsPASolutions` with requiring only `Y ≤_T D`, the
implications with `CodesJump` and `AdmitsComputableSolutions`, preservation of `CodesPA` under
`≤_c`, preservation of `AdmitsPASolutions` under finite adaptive computable reducibility (and hence
under `≤_c`, using PA-degree density `IsPAOver.exists_between`), and the immediate consequences for
`Problem.tj` and `Problem.kl`.

## Main definitions

* `TauCeti.ReverseMathematics.Problem.CodesPA`: `P` codes PA degrees.
* `TauCeti.ReverseMathematics.Problem.AdmitsPASolutions`: `P` admits solutions in every PA degree.

## Main results

* `TauCeti.ReverseMathematics.Problem.admitsPASolutions_iff_turingReducible`: equivalence with
  requiring only `Y ≤_T D`.
* `TauCeti.ReverseMathematics.Problem.CodesJump.codesPA`,
  `TauCeti.ReverseMathematics.Problem.CodesPA.not_admitsComputableSolutions`,
  `TauCeti.ReverseMathematics.Problem.AdmitsComputableSolutions.admitsPASolutions`,
  `TauCeti.ReverseMathematics.Problem.CodesJump.not_admitsPASolutions`: relations among complexity
  predicates.
* `TauCeti.ReverseMathematics.ComputesInApps.exists_turingReducible_of_isPAOver`,
  `TauCeti.ReverseMathematics.ComputableReducibleIter.admitsPASolutions`,
  `TauCeti.ReverseMathematics.ComputableReducible.codesPA`,
  `TauCeti.ReverseMathematics.ComputableReducible.admitsPASolutions`: preservation under `≤_c`
  and finite adaptive computable reducibility.
* `TauCeti.ReverseMathematics.Problem.tj_codesPA`,
  `TauCeti.ReverseMathematics.Problem.kl_codesPA`,
  `TauCeti.ReverseMathematics.Problem.tj_not_admitsPASolutions`,
  `TauCeti.ReverseMathematics.Problem.kl_not_admitsPASolutions`: PA properties of `TJ` and `KL`.

## References

* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, Sections 2.8, 3.6, 4.2, 4.5, and 4.6.
* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, Section VIII.2.
-/

public section

open TauCeti.SecondOrderArithmetic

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

/-! ### Preservation under computable and adaptive reducibility -/

/-- If `Q` admits solutions in PA degrees, then every set `D` of PA degree over `A` computes some
member of `T` whenever `ComputesInApps Q m A T` holds (by density of PA degrees). -/
theorem ComputesInApps.exists_turingReducible_of_isPAOver {Q : Problem} {m : ℕ} {A D : Set ℕ}
    {T : Set (Set ℕ)} (hQ : Q.AdmitsPASolutions) (h : ComputesInApps Q m A T)
    (hDA : IsPAOver D A) : ∃ Y ∈ T, TuringReducible Y.oracle D.oracle := by
  induction m generalizing A D with
  | zero =>
    obtain ⟨Y, hY, hYA⟩ := computesInApps_zero.1 h
    exact ⟨Y, hY, hYA.trans hDA.turingReducible⟩
  | succ m ih =>
    obtain ⟨X', hX', hX'A, hcont⟩ := computesInApps_succ.1 h
    obtain ⟨B, hBA, hDB⟩ := hDA.exists_between
    obtain ⟨Y', hY', hY'B⟩ := Problem.admitsPASolutions_iff.1 hQ A B hBA X' hX' hX'A
    have hswap : TuringReducible (A.join Y').oracle B.oracle :=
      Set.join_turingReducible (Set.turingReducible_join_right.trans hY'B)
        (Set.turingReducible_join_left.trans hY'B)
    exact ih (hcont Y' hY') (hDB.mono .rfl hswap)

/-- Finite adaptive computable reducibility preserves admitting solutions in PA degrees downward
(by density of PA degrees). -/
theorem ComputableReducibleIter.admitsPASolutions {m : ℕ} {P Q : Problem}
    (h : ComputableReducibleIter m P Q) (hQ : Q.AdmitsPASolutions) : P.AdmitsPASolutions :=
  Problem.admitsPASolutions_iff_turingReducible.2 fun _ _ hDA X hX hXA =>
    ((computableReducibleIter_iff.1 h X hX).of_turingReducible hXA)
      |>.exists_turingReducible_of_isPAOver hQ hDA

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
    (hQ : Q.AdmitsPASolutions) : P.AdmitsPASolutions :=
  (computableReducibleIter_one_iff.2 h).admitsPASolutions hQ

end TauCeti.ReverseMathematics
