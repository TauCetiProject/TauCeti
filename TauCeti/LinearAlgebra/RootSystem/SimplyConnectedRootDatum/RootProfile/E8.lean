/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootProfile.Bounds
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E8.Coefficient
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E8.HighestRoot

/-!
# Support bounds for the E₈ adjoint root profile

The highest-root coefficients `(2, 3, 4, 6, 5, 4, 3, 2)` bound the absolute values of every root
coefficient. Consequently a diagram with labels `0, 1, 2` has its adjoint profile supported
between `−58` and `58`. Its nonnegative-degree multiplicity inequalities need only be
checked from `0` through `58`. These are necessary tests for characteristics of sl₂ triples;
no assertion that every diagram passing them is realized is made here.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plate VII.
* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300v1, Appendix, Lemma 10.9.
-/

public noncomputable section

namespace TauCeti.DynkinType

private theorem simpleRootCoefficients_E8_le (ht : E8.Valid) (k : Fin 240) (i : Fin 8) :
    E8.simpleRootCoefficients ht k i ≤ ![2, 3, 4, 6, 5, 4, 3, 2] i := by
  rw [simpleRootCoefficients_E8]
  simpa only [e8Coroot_apply_last_positive] using e8Coroot_le_apply_119 k i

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

end TauCeti.DynkinType
