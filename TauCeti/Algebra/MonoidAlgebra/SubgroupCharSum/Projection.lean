/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.GroupTheory.Index
public import TauCeti.Algebra.MonoidAlgebra.Star
public import TauCeti.Algebra.MonoidAlgebra.SubgroupCharSum.Mul

/-!
# Differences of subgroup averages

Write `e_H` for the normalized average of a finite subgroup `H`. For `H ≤ K`, both products
of `e_H` and `e_K` equal `e_K`, so `e_H - e_K` and its complement are idempotents. The
group algebra involution fixes these elements. Multiplication by the order of `K` clears
the denominators of the complementary idempotent when this order is invertible.

Taking `K` to be the affine group of a finite field and `H` the stabilizer of zero gives
the integral operator used in the reduced Prym construction of Lawrence and Venkatesh,
§7.2. The ambient group need not be finite.
-/

public section

open scoped Pointwise
open MonoidAlgebra

namespace TauCeti

variable {G : Type*} [Group G] {H K : Subgroup G} [Fintype H] [Fintype K]

section Semiring

variable (R : Type*) [CommSemiring R]

/-- A subgroup average is self-adjoint since the subgroup is closed under inversion. -/
@[simp] theorem star_groupAlgebraSubgroupAverage [StarRing R] (H : Subgroup G) [Fintype H] :
    star (groupAlgebraSubgroupAverage R H) = groupAlgebraSubgroupAverage R H := by
  classical
  ext g
  simp [apply_ite star, ← Ring.inverse_star]

/-- Averaging over the smaller subgroup first leaves the larger average unchanged. -/
theorem groupAlgebraSubgroupAverage_mul_of_le (h : H ≤ K) :
    groupAlgebraSubgroupAverage R K * groupAlgebraSubgroupAverage R H =
      groupAlgebraSubgroupAverage R K := by
  apply groupAlgebraSubgroupAverage_mul_groupAlgebraSubgroupAverage
  exact Set.Subset.antisymm (Set.mul_subset_iff.mpr fun _ hx _ hy ↦ K.mul_mem hx (h hy))
    (Set.subset_mul_left _ H.one_mem)

/-- The larger average also absorbs the smaller average on the left. -/
theorem mul_groupAlgebraSubgroupAverage_of_le (h : H ≤ K) :
    groupAlgebraSubgroupAverage R H * groupAlgebraSubgroupAverage R K =
      groupAlgebraSubgroupAverage R K := by
  apply groupAlgebraSubgroupAverage_mul_groupAlgebraSubgroupAverage
  exact Set.Subset.antisymm (Set.mul_subset_iff.mpr fun _ hx _ hy ↦ K.mul_mem (h hx) hy)
    (Set.subset_mul_right _ H.one_mem)

variable {R} in
/-- Multiplication by the subgroup order recovers the unnormalized sum when the order
is invertible. -/
theorem card_smul_groupAlgebraSubgroupAverage (hH : IsUnit (Nat.card H : R)) :
    Nat.card H • groupAlgebraSubgroupAverage R H = subgroupCharSum (1 : G →* R) H := by
  rw [groupAlgebraSubgroupAverage_eq_ringInverse_natCard_smul_subgroupCharSum,
    ← Nat.cast_smul_eq_nsmul R, smul_smul, Ring.mul_inverse_cancel _ hH, one_smul]

end Semiring

/-- The difference of the two averages for nested subgroups is idempotent. -/
theorem isIdempotentElem_groupAlgebraSubgroupAverage_sub (R : Type*) [CommRing R] (h : H ≤ K) :
    IsIdempotentElem (groupAlgebraSubgroupAverage R H - groupAlgebraSubgroupAverage R K) :=
  (isIdempotentElem_groupAlgebraSubgroupAverage R K).sub
    (isIdempotentElem_groupAlgebraSubgroupAverage R H)
    (groupAlgebraSubgroupAverage_mul_of_le R h) (mul_groupAlgebraSubgroupAverage_of_le R h)

/-- The integral operator `|K| - [K : H] ∑ h + ∑ k`. For `H ≤ K` this clears the
denominators of the complement of the difference of the two averages. -/
noncomputable def integralSubgroupAverageComplement (H K : Subgroup G) [Fintype H] [Fintype K] :
    ℤ[G] :=
  Nat.card K • (1 : ℤ[G]) - H.relIndex K • subgroupCharSum (1 : G →* ℤ) H +
    subgroupCharSum (1 : G →* ℤ) K

/-- The integral operator is fixed by the group algebra involution. -/
@[simp] theorem star_integralSubgroupAverageComplement (H K : Subgroup G)
    [Fintype H] [Fintype K] :
    star (integralSubgroupAverageComplement H K) = integralSubgroupAverageComplement H K := by
  classical
  have hs (P : Subgroup G) [Fintype P] :
      star (subgroupCharSum (1 : G →* ℤ) P) = subgroupCharSum (1 : G →* ℤ) P := by
    ext g
    simp
  simp only [integralSubgroupAverageComplement, star_add, star_sub, star_nsmul, star_one, hs]

/-- Extension of coefficients sends the integral operator to the complementary idempotent
multiplied by the order of the larger subgroup. -/
theorem mapRingHom_integralSubgroupAverageComplement {R : Type*} [CommRing R] (h : H ≤ K)
    (hK : IsUnit (Nat.card K : R)) :
    mapRingHom G (Int.castRingHom R) (integralSubgroupAverageComplement H K) =
      Nat.card K • (1 - (groupAlgebraSubgroupAverage R H - groupAlgebraSubgroupAverage R K)) := by
  have hcard : H.relIndex K * Nat.card H = Nat.card K := by
    simpa only [inf_of_le_left h] using H.relIndex_mul_card K
  have hH : IsUnit (Nat.card H : R) :=
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Subgroup.card_dvd_of_le h)) hK
  have hmul : Nat.card K • groupAlgebraSubgroupAverage R H =
      H.relIndex K • subgroupCharSum (1 : G →* R) H := by
    rw [← hcard, mul_smul, card_smul_groupAlgebraSubgroupAverage hH]
  have hmap (P : Subgroup G) [Fintype P] :
      mapRingHom G (Int.castRingHom R) (subgroupCharSum (1 : G →* ℤ) P) =
        subgroupCharSum (1 : G →* R) P := by
    simp only [subgroupCharSum_def, MonoidHom.one_apply, one_smul, MonoidAlgebra.of_apply,
      map_sum, mapRingHom_single, map_one]
  rw [integralSubgroupAverageComplement, map_add, map_sub, map_nsmul, map_one, map_nsmul,
    hmap, hmap, smul_sub, smul_sub, hmul, card_smul_groupAlgebraSubgroupAverage hK,
    sub_sub_eq_add_sub, add_sub_right_comm]

end TauCeti
