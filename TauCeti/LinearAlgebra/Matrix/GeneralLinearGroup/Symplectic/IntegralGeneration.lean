/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Transvection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Generation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.SumRootGeneration
import TauCeti.LinearAlgebra.Matrix.Transvection.Invariant
import Mathlib.Algebra.EuclideanDomain.Int

/-!
# Generation by coordinate and adjacent-sum transvections

Over a Euclidean domain the transvections along the coordinate vectors and sums of adjacent
upper coordinate vectors generate the symplectic group when all parameters are allowed.
Over the integers, parameter one suffices. To prove a symplectic representation surjective,
it therefore suffices to show that its image contains this finite list.

## References

* Benson Farb and Dan Margalit, *A Primer on Mapping Class Groups*, §6.1.1, Theorem 6.1,
  on elementary generation, and §6.3, first proof of Theorem 6.4, for Burkhardt's
  factor mix as a product of three transvections.
-/

public section

open Matrix

namespace TauCeti.GLSymplecticFin

variable {m : ℕ}

private theorem upper_sum_to_mixed {R : Type*} [CommRing R] {i j : Fin m} (h : i ≠ j) :
    (positiveLongRootTransvectionUnit j (-1 : R) *
        negativeLongRootTransvectionUnit j 1).val.val *ᵥ
      (Pi.single (finSumFinEquiv (Sum.inl i)) 1 + Pi.single (finSumFinEquiv (Sum.inl j)) 1) =
      Pi.single (finSumFinEquiv (Sum.inl i)) 1 + Pi.single (finSumFinEquiv (Sum.inr j)) 1 := by
  rw [Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec]
  -- The lower shear inserts the lower coordinate paired with j.
  rw [coe_negativeLongRootTransvectionUnit, coe_transvectionUnit, Matrix.transvection_mulVec]
  simp only [Pi.add_apply, Pi.single_eq_of_ne (differenceShortRoot_first_indices_ne h).symm,
    Pi.single_eq_same, zero_add, one_mul]
  -- The upper shear then cancels the original upper j-coordinate.
  rw [coe_positiveLongRootTransvectionUnit, coe_transvectionUnit, Matrix.transvection_mulVec]
  simp only [Pi.add_apply, Pi.single_eq_of_ne (Fin.finSumFinEquiv_inr_ne_inl j i),
    Pi.single_eq_of_ne (Fin.finSumFinEquiv_inr_ne_inl j j), Pi.single_eq_same,
    zero_add, mul_one, Pi.single_neg]
  abel

/-- Transvections of arbitrary parameter along the standard basis vectors and the sums
of adjacent upper basis vectors generate the symplectic group over a Euclidean domain. -/
theorem eq_top_of_coordinate_and_adjacent_sum_transvection_mem {R : Type*} [EuclideanDomain R]
    (H : Subgroup (GLSymplecticFin m R))
    (hcoord : ∀ (i : Fin (m + m)) (c : R), symplecticTransvection (Pi.single i 1) c ∈ H)
    (hsum : ∀ i j : Fin m, i.val + 1 = j.val → ∀ c : R,
      symplecticTransvection (Pi.single (finSumFinEquiv (Sum.inl i)) 1 +
        Pi.single (finSumFinEquiv (Sum.inl j)) 1) c ∈ H) : H = ⊤ := by
  have hu (i : Fin m) (c : R) : positiveLongRootTransvectionUnit i c ∈ H := by
    rw [positiveLongRootTransvectionUnit_eq_symplecticTransvection]
    exact hcoord _ _
  have hl (i : Fin m) (c : R) : negativeLongRootTransvectionUnit i c ∈ H := by
    rw [negativeLongRootTransvectionUnit_eq_symplecticTransvection]
    exact hcoord _ _
  apply eq_top_of_root_subgroups H
  refine rootSubgroupHom_mem_of_difference_long H ?_ hu hl
  refine fun {_ _} hij c ↦ differenceShortRootUnit_mem_of_adjacent H ?_ hij c
  intro i j hij c hadj
  have hs : symplecticTransvection (Pi.single (finSumFinEquiv (Sum.inl i)) 1 +
      Pi.single (finSumFinEquiv (Sum.inl j)) 1) c ∈ H := by
    rcases hadj with h | h
    · exact hsum i j h c
    rw [add_comm (Pi.single _ _)]
    exact hsum j i h c
  have hw := H.mul_mem (hu j (-1)) (hl j 1)
  have he := H.mul_mem (H.mul_mem hw hs) (H.inv_mem hw)
  rw [mul_symplecticTransvection_mul_inv, upper_sum_to_mixed hij] at he
  rw [differenceShortRootUnit_eq_symplecticTransvection]
  exact H.mul_mem (H.mul_mem he (hcoord _ _)) (hcoord _ _)

/-- Over the integers the coordinate and adjacent-sum transvections of parameter one
generate the full symplectic group. Replacing `JFin` by `-JFin` replaces each listed
transvection by its inverse and preserves the generated subgroup. -/
theorem eq_top_of_coordinate_and_adjacent_sum_transvection_one_mem
    (H : Subgroup (GLSymplecticFin m ℤ))
    (hcoord : ∀ i : Fin (m + m), symplecticTransvection (Pi.single i 1) 1 ∈ H)
    (hsum : ∀ i j : Fin m, i.val + 1 = j.val →
      symplecticTransvection (Pi.single (finSumFinEquiv (Sum.inl i)) 1 +
        Pi.single (finSumFinEquiv (Sum.inl j)) 1) 1 ∈ H) : H = ⊤ :=
  eq_top_of_coordinate_and_adjacent_sum_transvection_mem H
    (fun i ↦ symplecticTransvection_mem_of_one (hcoord i))
    (fun i j h ↦ symplecticTransvection_mem_of_one (hsum i j h))

end TauCeti.GLSymplecticFin
