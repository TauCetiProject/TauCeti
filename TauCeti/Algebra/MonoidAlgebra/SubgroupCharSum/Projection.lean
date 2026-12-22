/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.GroupTheory.Index
public import TauCeti.Algebra.MonoidAlgebra.Star
public import TauCeti.Algebra.MonoidAlgebra.SubgroupCharSum.Mul
import Mathlib.Tactic.Abel
import TauCeti.GroupTheory.Index.Basic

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

open MonoidAlgebra

namespace TauCeti

variable {G : Type*} [Group G] {H K : Subgroup G} [Fintype H] [Fintype K]

/-- The involution fixes the trivial character sum because inversion preserves the subgroup. -/
@[simp] theorem star_subgroupCharSum_one {R : Type*} [Semiring R] [StarRing R]
    (H : Subgroup G) [Fintype H] :
    star (subgroupCharSum (1 : G →* R) H) = subgroupCharSum (1 : G →* R) H := by
  classical
  ext g
  simp [apply_ite star]

/-- A subgroup average is self-adjoint since the subgroup is closed under inversion. -/
@[simp] theorem star_groupAlgebraSubgroupAverage (R : Type*) [CommSemiring R] [StarRing R]
    (H : Subgroup G) [Fintype H] :
    star (groupAlgebraSubgroupAverage R H) = groupAlgebraSubgroupAverage R H := by
  simp [groupAlgebraSubgroupAverage_eq_ringInverse_natCard_smul_subgroupCharSum,
    star_smul, ← Ring.inverse_star]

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

/-- Expand the integral complement without assuming containment or invertibility. -/
theorem integralSubgroupAverageComplement_def (H K : Subgroup G) [Fintype H] [Fintype K] :
    integralSubgroupAverageComplement H K =
      Nat.card K • (1 : ℤ[G]) - H.relIndex K • subgroupCharSum (1 : G →* ℤ) H +
        subgroupCharSum (1 : G →* ℤ) K :=
  (rfl)

/-- The integral operator is fixed by the group algebra involution. -/
@[simp] theorem star_integralSubgroupAverageComplement (H K : Subgroup G)
    [Fintype H] [Fintype K] :
    star (integralSubgroupAverageComplement H K) = integralSubgroupAverageComplement H K := by
  simp only [integralSubgroupAverageComplement_def, star_add, star_sub, star_nsmul, star_one,
    star_subgroupCharSum_one]

/-- Extension of coefficients sends the integral operator to the complementary idempotent
multiplied by the order of the larger subgroup. -/
theorem mapRingHom_integralSubgroupAverageComplement {R : Type*} [CommRing R] (h : H ≤ K)
    (hK : IsUnit (Nat.card K : R)) :
    mapRingHom G (Int.castRingHom R) (integralSubgroupAverageComplement H K) =
      Nat.card K • (1 - (groupAlgebraSubgroupAverage R H - groupAlgebraSubgroupAverage R K)) := by
  have hcard : H.relIndex K * Nat.card H = Nat.card K := by
    simpa only [inf_of_le_left h] using H.relIndex_mul_card K
  have hmul : Nat.card K • groupAlgebraSubgroupAverage R H =
      H.relIndex K • subgroupCharSum (1 : G →* R) H := by
    rw [← hcard, mul_smul, natCard_smul_groupAlgebraSubgroupAverage (isUnit_natCard_of_le h hK)]
  simp only [integralSubgroupAverageComplement_def, map_add, map_sub, map_nsmul, map_one,
    mapRingHom_subgroupCharSum, MonoidHom.comp_one, smul_sub, hmul,
    natCard_smul_groupAlgebraSubgroupAverage hK]
  abel

end TauCeti
