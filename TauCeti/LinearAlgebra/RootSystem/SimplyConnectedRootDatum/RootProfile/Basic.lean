/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Coefficient
public import Mathlib.Data.Finsupp.Weight

/-!
# Adjoint root profiles

The root profile of a labelled Dynkin diagram counts roots by the value of the corresponding
linear functional, and adds the rank in degree zero for the Cartan subalgebra. It is a finitely
supported function on the integers, retaining graded multiplicities rather than cumulative
filtration dimensions. The construction uses the Bourbaki-numbered simple-root coefficients
of the pinned root datum. It applies to every valid Dynkin type, including the exceptional types.

The profile is symmetric, has total mass equal to the rank plus the number of roots, and at the
zero diagram is concentrated in degree zero. More generally, its sum against any weighting of the
degrees is computed root by root (`TauCeti.DynkinType.weight_adjointRootProfile`); when the
roots are listed as a table of positive roots and its negatives, the profile in a positive degree
counts the rows of the table (`TauCeti.DynkinType.adjointRootProfile_apply_of_pos`). These
properties are independent of whether the labels are the characteristic of an sl₂ triple. In
particular, no orbit classification is assumed.

## References

* W. A. de Graaf, *Computing with nilpotent orbits in simple Lie algebras of exceptional type*,
  §2: dimensions of the graded pieces from the root values.
* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300v1, Appendix, Lemma 10.9 and Tables 2–4.
-/

public noncomputable section

open scoped BigOperators

namespace TauCeti.DynkinType

variable (t : DynkinType) (ht : t.Valid)

/-- The graded adjoint root multiplicities of an integral labelled diagram. The rank term in
degree zero accounts for the Cartan subalgebra. -/
def adjointRootProfile (a : Fin t.rank → ℤ) : ℤ →₀ ℕ :=
  Finsupp.single 0 t.rank +
    ∑ k : Fin t.numRoots, Finsupp.single (∑ i, t.simpleRootCoefficients ht k i * a i) 1

/-- A profile coefficient is the Cartan contribution plus the number of roots taking that value. -/
theorem adjointRootProfile_apply (a : Fin t.rank → ℤ) (m : ℤ) :
    t.adjointRootProfile ht a m = (if m = 0 then t.rank else 0) +
      (Finset.univ.filter fun k : Fin t.numRoots ↦
        ∑ i, t.simpleRootCoefficients ht k i * a i = m).card := by
  classical
  simp [adjointRootProfile, Finsupp.single_apply, eq_comm]

/-- The total graded multiplicity is the rank plus the number of roots. -/
@[simp]
theorem degree_adjointRootProfile (a : Fin t.rank → ℤ) :
    (t.adjointRootProfile ht a).degree = t.rank + t.numRoots := by
  classical
  simp [adjointRootProfile]

/-- Weighting the degrees by `w`, the profile sums to the rank times `w 0` plus `w` of the value of
the labels on each root. -/
theorem weight_adjointRootProfile {M : Type*} [AddCommMonoid M] (w : ℤ → M)
    (a : Fin t.rank → ℤ) :
    Finsupp.weight w (t.adjointRootProfile ht a) =
      t.rank • w 0 + ∑ k : Fin t.numRoots, w (∑ i, t.simpleRootCoefficients ht k i * a i) := by
  simp [adjointRootProfile, Finsupp.weight_single]

/-- **The profile in positive degree, from a table of positive roots.** Suppose the roots of `t`
are the rows of a table `P` with nonnegative entries and their negatives. At nonnegative labels,
the profile in a positive degree `m` is the number of rows on which the labels take the value
`m`. -/
theorem adjointRootProfile_apply_of_pos {p : ℕ} (P : Fin p → Fin t.rank → ℤ)
    (hP : ∀ k i, 0 ≤ P k i)
    (hroots : ∀ f : (Fin t.rank → ℤ) → ℕ, ∑ k, f (t.simpleRootCoefficients ht k) =
      ∑ k, f (P k) + ∑ k, f (-P k))
    (a : Fin t.rank → ℕ) {m : ℤ} (hm : 0 < m) :
    t.adjointRootProfile ht (fun i ↦ (a i : ℤ)) m =
      (Finset.univ.filter fun k ↦ ∑ i, P k i * a i = m).card := by
  classical
  have h := t.weight_adjointRootProfile ht (fun n : ℤ ↦ if n = m then 1 else 0)
    (fun i ↦ (a i : ℤ))
  rw [hroots fun c ↦ if ∑ i, c i * (a i : ℤ) = m then 1 else 0] at h
  -- On a negative root the labels take a value at most `0`, so never the positive value `m`.
  have hneg (k : Fin p) : ¬-∑ i, P k i * (a i : ℤ) = m := by
    have : 0 ≤ ∑ i, P k i * (a i : ℤ) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hP k i) (Int.natCast_nonneg (a i))
    omega
  simp [hneg, hm.ne, Finsupp.weight_apply, Finset.sum_boole] at h
  split_ifs at h <;> omega

/-- The zero diagram has the whole adjoint dimension in degree zero. -/
@[simp]
theorem adjointRootProfile_zero :
    t.adjointRootProfile ht 0 = Finsupp.single 0 (t.rank + t.numRoots) := by
  classical
  ext m
  by_cases hm : m = 0 <;> simp [adjointRootProfile_apply, hm, eq_comm]

/-- Negating the labels reverses the grading. -/
@[simp]
theorem adjointRootProfile_neg_apply (a : Fin t.rank → ℤ) (m : ℤ) :
    t.adjointRootProfile ht (-a) m = t.adjointRootProfile ht a (-m) := by
  classical
  simp only [adjointRootProfile_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib,
    neg_eq_iff_eq_neg]
  simp

/-- Opposite degrees have equal graded adjoint root multiplicities. -/
@[simp]
theorem adjointRootProfile_apply_neg (a : Fin t.rank → ℤ) (m : ℤ) :
    t.adjointRootProfile ht a (-m) = t.adjointRootProfile ht a m := by
  classical
  let P := t.simplyConnectedRootDatum ht
  let := P.indexNeg
  let σ := Equiv.neg (Fin t.numRoots)
  have hv (k : Fin t.numRoots) :
      (∑ i, t.simpleRootCoefficients ht (σ k) i * a i) =
        -(∑ i, t.simpleRootCoefficients ht k i * a i) :=
    by simp [σ, RootPairing.indexNeg_neg, P, Finset.sum_neg_distrib]
  simp only [adjointRootProfile, add_apply, sum_apply, Finsupp.single_apply]
  congr 1
  · simp
  · exact Fintype.sum_equiv σ _ _ (fun k ↦ by simp only [hv, neg_eq_iff_eq_neg])

end TauCeti.DynkinType
