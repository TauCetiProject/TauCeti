/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootProfile.Bounds
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E7.Coefficient
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E7.HighestRoot

/-!
# Support bounds for the E₇ adjoint root profile

The highest-root coefficients `(2, 2, 3, 4, 3, 2, 1)` bound the absolute values of every root
coefficient. Consequently a diagram with labels `0, 1, 2` has its adjoint profile supported
between `−34` and `34`. Its nonnegative-degree multiplicity inequalities need only be
checked from `0` through `34`. These are necessary tests for characteristics of sl₂ triples;
no assertion that every diagram passing them is realized is made here.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plate VI.
* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300v1, Appendix, Lemma 10.9.
-/

public noncomputable section

namespace TauCeti.DynkinType

private theorem simpleRootCoefficients_E7_le (ht : E7.Valid) (k : Fin 126) (i : Fin 7) :
    E7.simpleRootCoefficients ht k i ≤ ![2, 2, 3, 4, 3, 2, 1] i := by
  rw [simpleRootCoefficients_E7]
  simpa only [e7Coroot_apply_62] using e7Coroot_le_apply_62 k i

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

end TauCeti.DynkinType
