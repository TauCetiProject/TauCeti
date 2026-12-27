/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootProfile.Candidate
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E7.Coefficient
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootProfile.Certificate

/-!
# Support bounds and injectivity of the E₇ adjoint root profile

The highest-root coefficients `(2, 2, 3, 4, 3, 2, 1)` bound the absolute values of every root
coefficient. Consequently a diagram with labels `0, 1, 2` has its adjoint profile supported
between `−34` and `34`. Its nonnegative-degree multiplicity inequalities need only be
checked from `0` through `34`. These are necessary tests for characteristics of sl₂ triples;
no assertion that every diagram passing them is realized is made here.

The adjoint root profile separates all `2187` diagrams labelled by `0`, `1`, `2`, with no
opposition condition (opposition is trivial in type E₇) and without the multiplicity
inequalities. This holds in particular on the candidate characteristics
(`TauCeti.DynkinType.candidateCharacteristics`). The proof is the finite certificate of
`TauCeti.DynkinType.adjointRootProfile_injective_of_setBits?_isSome`, evaluated by the kernel on
the positive coroot table. The principal labelling, with every label `2`, is a candidate: on the
positive coroot table, the numbers of roots of the successive heights do not increase.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plate VI.
* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300v1, Appendix, Lemma 10.9.
-/

public noncomputable section

namespace TauCeti.DynkinType

/-- A root-counting formula for the profile using the explicit E₇ coroot table, which lists the
simple-root coefficients since the type is simply laced. -/
theorem adjointRootProfile_E7_apply (ht : E7.Valid) (a : Fin 7 → ℤ) (m : ℤ) :
    E7.adjointRootProfile ht a m = (if m = 0 then 7 else 0) +
      (Finset.univ.filter fun k : Fin 126 ↦ ∑ i, e7Coroot k i * a i = m).card := by
  simpa +instances only [rank, numRoots, simpleRootCoefficients_E7] using
    E7.adjointRootProfile_apply ht a m

/-- The absolute-value weighting of the highest-root coefficients bounds the support,
including for negative integral labels. -/
theorem adjointRootProfile_E7_eq_zero_of_bound_lt_abs (ht : E7.Valid)
    (a : Fin 7 → ℤ) {m : ℤ} (hm : (∑ i, |a i| * ![2, 2, 3, 4, 3, 2, 1] i) < |m|) :
    E7.adjointRootProfile ht a m = 0 :=
  E7.adjointRootProfile_eq_zero_of_bound_lt_abs ht (simpleRootCoefficients_E7_le ht) a hm

/-- The profile of any E₇ diagram labelled by `0, 1, 2` vanishes outside `[-34, 34]`. -/
theorem adjointRootProfile_E7_eq_zero_of_34_lt_abs (ht : E7.Valid)
    (a : Fin 7 → Fin 3) {m : ℤ} (hm : 34 < |m|) :
    E7.adjointRootProfile ht (fun i ↦ (a i : ℤ)) m = 0 := by
  apply E7.adjointRootProfile_eq_zero_of_two_mul_sum_lt_abs ht
    (simpleRootCoefficients_E7_le ht) a
  simpa +instances [rank, Fin.sum_univ_succ] using hm

/-- The adjoint multiplicity inequalities for an E₇ diagram with labels `0, 1, 2` are
equivalent to the finitely many tests in degrees `0` through `34`. -/
theorem forall_adjointRootProfile_E7_add_two_le_iff (ht : E7.Valid)
    (a : Fin 7 → Fin 3) :
    (∀ m : ℤ, 0 ≤ m → E7.adjointRootProfile ht (fun i ↦ (a i : ℤ)) (m + 2) ≤
      E7.adjointRootProfile ht (fun i ↦ (a i : ℤ)) m) ↔
    ∀ m : Fin 35,
      E7.adjointRootProfile ht (fun i ↦ (a i : ℤ)) ((m : ℤ) + 2) ≤
        E7.adjointRootProfile ht (fun i ↦ (a i : ℤ)) (m : ℤ) :=
  E7.forall_adjointRootProfile_add_two_le_iff ht _
    (fun _ hm ↦ adjointRootProfile_E7_eq_zero_of_34_lt_abs ht a hm)

/-- In E₇ the adjoint root profile separates all diagrams with labels `0`, `1`, `2`, without
needing the inequalities satisfied by characteristics of triples. -/
theorem adjointRootProfile_E7_injective (ht : E7.Valid) :
    Function.Injective fun a : Fin 7 → Fin 3 ↦
      E7.adjointRootProfile ht (fun i ↦ (a i : ℤ)) :=
  -- The modulus `208123` comes from a search; the kernel checks that the remainders modulo it of
  -- the profile codes of the `2187` label vectors are pairwise distinct.
  E7.adjointRootProfile_injective_of_setBits?_isSome ht e7PositiveCoroot
    e7PositiveCoroot_nonneg
    (sum_comp_simpleRootCoefficients_E7 ht) (by decide +kernel) (M := 208123) (by decide +kernel)

/-- In E₇ the adjoint root profile is injective on the candidate characteristics. -/
theorem adjointRootProfile_E7_injOn_candidateCharacteristics (ht : E7.Valid) :
    Set.InjOn (fun a : Fin 7 → Fin 3 ↦ E7.adjointRootProfile ht (fun i ↦ (a i : ℤ)))
      (E7.candidateCharacteristics ht) :=
  (adjointRootProfile_E7_injective ht).injOn

/-- The principal labelling, with every label `2`, is a candidate characteristic of E₇: the
numbers of positive roots of the successive heights do not increase. -/
theorem two_mem_candidateCharacteristics_E7 (ht : E7.Valid) :
    2 ∈ E7.candidateCharacteristics ht :=
  E7.two_mem_candidateCharacteristics_of_card_le ht e7PositiveCoroot
    e7PositiveCoroot_nonneg
    (sum_comp_simpleRootCoefficients_E7 ht) (simpleRootCoefficients_E7_le ht) (B := 34)
    (by decide) (by decide +kernel) (by decide +kernel)

end TauCeti.DynkinType
