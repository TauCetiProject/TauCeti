/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootProfile.Candidate
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E8.Coefficient
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootProfile.Certificate
-- The finite certificate evaluates the positive coroot table, whose body is not exposed.
import all TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E8.Basic

/-!
# Support bounds and injectivity of the E₈ adjoint root profile

The highest-root coefficients `(2, 3, 4, 6, 5, 4, 3, 2)` bound the absolute values of every root
coefficient. Consequently a diagram with labels `0, 1, 2` has its adjoint profile supported
between `−58` and `58`. Its nonnegative-degree multiplicity inequalities need only be
checked from `0` through `58`. These are necessary tests for characteristics of sl₂ triples;
no assertion that every diagram passing them is realized is made here.

The adjoint root profile separates all `6561` diagrams labelled by `0`, `1`, `2`, with no
opposition condition (opposition is trivial in type E₈) and without the multiplicity
inequalities. This holds in particular on the candidate characteristics
(`TauCeti.DynkinType.candidateCharacteristics`). The proof is the finite certificate of
`TauCeti.DynkinType.adjointRootProfile_injective_of_setBits?_isSome`, evaluated by the kernel on
the positive coroot table. The principal labelling, with every label `2`, is a candidate: on the
positive coroot table, the numbers of roots of the successive heights do not increase.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plate VII.
* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300v1, Appendix, Lemma 10.9.
-/

public noncomputable section

namespace TauCeti.DynkinType

/-- A root-counting formula for the profile using the explicit E₈ coroot table, which lists the
simple-root coefficients since the type is simply laced. -/
theorem adjointRootProfile_E8_apply (ht : E8.Valid) (a : Fin 8 → ℤ) (m : ℤ) :
    E8.adjointRootProfile ht a m = (if m = 0 then 8 else 0) +
      (Finset.univ.filter fun k : Fin 240 ↦ ∑ i, e8Coroot k i * a i = m).card := by
  simpa +instances only [rank, numRoots, simpleRootCoefficients_E8] using
    E8.adjointRootProfile_apply ht a m

/-- The absolute-value weighting of the highest-root coefficients bounds the support,
including for negative integral labels. -/
theorem adjointRootProfile_E8_eq_zero_of_bound_lt_abs (ht : E8.Valid)
    (a : Fin 8 → ℤ) {m : ℤ} (hm : (∑ i, |a i| * ![2, 3, 4, 6, 5, 4, 3, 2] i) < |m|) :
    E8.adjointRootProfile ht a m = 0 :=
  E8.adjointRootProfile_eq_zero_of_bound_lt_abs ht (simpleRootCoefficients_E8_le ht) a hm

/-- The profile of any E₈ diagram labelled by `0, 1, 2` vanishes outside `[-58, 58]`. -/
theorem adjointRootProfile_E8_eq_zero_of_58_lt_abs (ht : E8.Valid)
    (a : Fin 8 → Fin 3) {m : ℤ} (hm : 58 < |m|) :
    E8.adjointRootProfile ht (fun i ↦ (a i : ℤ)) m = 0 := by
  apply E8.adjointRootProfile_eq_zero_of_two_mul_sum_lt_abs ht
    (simpleRootCoefficients_E8_le ht) a
  simpa +instances [rank, Fin.sum_univ_succ] using hm

/-- The adjoint multiplicity inequalities for an E₈ diagram with labels `0, 1, 2` are
equivalent to the finitely many tests in degrees `0` through `58`. -/
theorem forall_adjointRootProfile_E8_add_two_le_iff (ht : E8.Valid)
    (a : Fin 8 → Fin 3) :
    (∀ m : ℤ, 0 ≤ m → E8.adjointRootProfile ht (fun i ↦ (a i : ℤ)) (m + 2) ≤
      E8.adjointRootProfile ht (fun i ↦ (a i : ℤ)) m) ↔
    ∀ m : Fin 59,
      E8.adjointRootProfile ht (fun i ↦ (a i : ℤ)) ((m : ℤ) + 2) ≤
        E8.adjointRootProfile ht (fun i ↦ (a i : ℤ)) (m : ℤ) :=
  E8.forall_adjointRootProfile_add_two_le_iff ht _
    (fun _ hm ↦ adjointRootProfile_E8_eq_zero_of_58_lt_abs ht a hm)

/-- In E₈ the adjoint root profile separates all diagrams with labels `0`, `1`, `2`, without
needing the inequalities satisfied by characteristics of triples. -/
theorem adjointRootProfile_E8_injective (ht : E8.Valid) :
    Function.Injective fun a : Fin 8 → Fin 3 ↦
      E8.adjointRootProfile ht (fun i ↦ (a i : ℤ)) :=
  -- The modulus `1920091` comes from a search; the kernel checks that the remainders modulo it of
  -- the profile codes of the `6561` label vectors are pairwise distinct.
  E8.adjointRootProfile_injective_of_setBits?_isSome ht e8PositiveCoroot e8PositiveCoroot_nonneg
    (sum_comp_simpleRootCoefficients_E8 ht) (by decide +kernel) (M := 1920091) (by decide +kernel)

/-- In E₈ the adjoint root profile is injective on the candidate characteristics. -/
theorem adjointRootProfile_E8_injOn_candidateCharacteristics (ht : E8.Valid) :
    Set.InjOn (fun a : Fin 8 → Fin 3 ↦ E8.adjointRootProfile ht (fun i ↦ (a i : ℤ)))
      (E8.candidateCharacteristics ht) :=
  (adjointRootProfile_E8_injective ht).injOn

/-- The principal labelling, with every label `2`, is a candidate characteristic of E₈: the
numbers of positive roots of the successive heights do not increase. -/
theorem two_mem_candidateCharacteristics_E8 (ht : E8.Valid) :
    2 ∈ E8.candidateCharacteristics ht :=
  E8.two_mem_candidateCharacteristics_of_card_le ht e8PositiveCoroot e8PositiveCoroot_nonneg
    (sum_comp_simpleRootCoefficients_E8 ht) (simpleRootCoefficients_E8_le ht) (B := 58)
    (by decide) (by decide +kernel) (by decide +kernel)

end TauCeti.DynkinType
