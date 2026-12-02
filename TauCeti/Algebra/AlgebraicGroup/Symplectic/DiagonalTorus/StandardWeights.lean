/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.DiagonalTorus.RootDatum
public import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# The weights of the standard representations of `Sp₂ₙ` and `SO_{2n+1}`

The root data of `Sp₂ₙ` (`TauCeti.Symplectic.diagonalRootDatum`) and of `SO_{2n+1}`
(`TauCeti.soOddRootDatum`) are dual to each other, on the lattices `X = ULift (Fin n) →₀ ℤ` and
`X^∨ = ULift (Fin n) → ℤ`. This file records the weights of the standard representation of each
group, as a finite set of characters of its diagonal torus:

* the standard representation of `Sp₂ₙ`, on the `2n`-dimensional symplectic space, has the weights
  `±εᵢ` (`TauCeti.Symplectic.standardWeights`);
* the standard representation of `SO_{2n+1}`, on the `(2n + 1)`-dimensional quadratic space, has
  the weights `±εᵢ` and `0` (`TauCeti.soOddStandardWeights`).

Each weight occurs once. Through the duality, the second is the standard representation of the
Langlands dual group of `Sp₂ₙ`, whose weights are cocharacters of the diagonal torus of `Sp₂ₙ`; the
first is that of the dual group of `SO_{2n+1}`. They number `2n` and `2n + 1`, and they sum to
zero, so both standard representations have trivial determinant on the torus.

The reflections and coreflections of `Sp₂ₙ` are signed permutations of the coordinates
(`TauCeti.Symplectic.diagonalRootDatum_reflection_positiveLong_apply` and its companions), so they
preserve the standard dot product; the two sets of weights are the vectors of norm one, together
with `0` for `SO_{2n+1}`, so the Weyl group permutes them.

## Main definitions

* `TauCeti.Symplectic.standardWeights`: the weights `±εᵢ` of the standard representation of
  `Sp₂ₙ`.
* `TauCeti.soOddStandardWeights`: the weights `±εᵢ`, `0` of the standard representation of
  `SO_{2n+1}`.

## Main results

* `TauCeti.Symplectic.coe_diagonalRootDatum_reflection`: in coordinates, the reflections of `Sp₂ₙ`
  are its coreflections.
* `TauCeti.Symplectic.dotProduct_self_diagonalRootDatum_reflection` and
  `TauCeti.Symplectic.dotProduct_self_diagonalRootDatum_coreflection`: the reflections and the
  coreflections of `Sp₂ₙ` preserve the dot product.
* `TauCeti.Symplectic.mem_standardWeights` and `TauCeti.mem_soOddStandardWeights`: the weights
  are `±εₐ`, with `0` added for `SO_{2n+1}`; with
  `TauCeti.Symplectic.mem_standardWeights_iff_dotProduct_self_eq_one` and
  `TauCeti.mem_soOddStandardWeights_iff_dotProduct_self_le_one`, they are the vectors of norm one,
  together with `0` for `SO_{2n+1}`.
* `TauCeti.Symplectic.weylGroup_smul_mem_standardWeights_iff` and
  `TauCeti.weylGroup_smul_mem_soOddStandardWeights_iff`: the Weyl groups permute the weights.
* `TauCeti.Symplectic.card_standardWeights` and `TauCeti.card_soOddStandardWeights`: the degrees
  are `2n` and `2n + 1`.
* `TauCeti.Symplectic.sum_standardWeights` and `TauCeti.sum_soOddStandardWeights`: the weights sum
  to zero.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, part 2 (1979), §2 and §I.2.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 7–9*, Ch. VIII, §13.2 and §13.3.
-/

public section

open Finset Matrix

namespace TauCeti

universe u

variable {n : ℕ}

namespace Symplectic

/-- **The coreflections of `Sp₂ₙ` preserve the dot product**: each is a signed permutation of the
coordinates. -/
@[simp]
theorem dotProduct_self_diagonalRootDatum_coreflection (p : GLSymplecticFin.RootSubgroupIndex n)
    (y : ULift.{u} (Fin n) → ℤ) :
    (diagonalRootDatum.{u} n).coreflection p y ⬝ᵥ (diagonalRootDatum.{u} n).coreflection p y =
      y ⬝ᵥ y := by
  simp only [dotProduct]
  cases p with
  | positiveLong i | negativeLong i =>
    refine Fintype.sum_congr _ _ fun a ↦ ?_
    simp only [diagonalRootDatum_coreflection_positiveLong_apply,
      diagonalRootDatum_coreflection_negativeLong_apply]
    split_ifs <;> ring
  | difference i j hij =>
    simp only [diagonalRootDatum_coreflection_difference_apply]
    exact Fintype.sum_equiv (Equiv.swap _ _) _ _ fun _ ↦ rfl
  | positiveSum i j hij | negativeSum i j hij =>
    simp only [diagonalRootDatum_coreflection_positiveSum_apply,
      diagonalRootDatum_coreflection_negativeSum_apply]
    refine Fintype.sum_equiv (Equiv.swap (ULift.up i) (ULift.up j)) _ _ fun a ↦ ?_
    split_ifs with h
    · ring
    · rw [not_or] at h
      rw [Equiv.swap_apply_of_ne_of_ne h.1 h.2]

/-- In coordinates, the reflections of `Sp₂ₙ` are its coreflections: both are the same signed
permutations of the coordinates. -/
theorem coe_diagonalRootDatum_reflection (p : GLSymplecticFin.RootSubgroupIndex n)
    (y : ULift.{u} (Fin n) →₀ ℤ) :
    ⇑((diagonalRootDatum.{u} n).reflection p y) = (diagonalRootDatum.{u} n).coreflection p ⇑y := by
  ext a
  cases p with
  | positiveLong i => rw [diagonalRootDatum_reflection_positiveLong_apply,
      diagonalRootDatum_coreflection_positiveLong_apply]
  | negativeLong i => rw [diagonalRootDatum_reflection_negativeLong_apply,
      diagonalRootDatum_coreflection_negativeLong_apply]
  | difference i j hij => rw [diagonalRootDatum_reflection_difference_apply,
      diagonalRootDatum_coreflection_difference_apply]
  | positiveSum i j hij => rw [diagonalRootDatum_reflection_positiveSum_apply,
      diagonalRootDatum_coreflection_positiveSum_apply]
  | negativeSum i j hij => rw [diagonalRootDatum_reflection_negativeSum_apply,
      diagonalRootDatum_coreflection_negativeSum_apply]

/-- **The reflections of `Sp₂ₙ` preserve the dot product**: in coordinates they are its
coreflections. -/
@[simp]
theorem dotProduct_self_diagonalRootDatum_reflection (p : GLSymplecticFin.RootSubgroupIndex n)
    (y : ULift.{u} (Fin n) →₀ ℤ) :
    ⇑((diagonalRootDatum.{u} n).reflection p y) ⬝ᵥ ⇑((diagonalRootDatum.{u} n).reflection p y) =
      ⇑y ⬝ᵥ ⇑y := by
  rw [coe_diagonalRootDatum_reflection, dotProduct_self_diagonalRootDatum_coreflection]

/-! ### The standard representation of `Sp₂ₙ` -/

variable (n) in
/-- The weights `±εᵢ` of the standard representation of `Sp₂ₙ`, in the character lattice of its
diagonal torus: the signed coordinate vectors. -/
noncomputable def standardWeights : Finset (ULift.{u} (Fin n) →₀ ℤ) :=
  (signedCoordinateVectors (ULift.{u} (Fin n))).map
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (ULift.{u} (Fin n))).symm.toEquiv.toEmbedding

/-- The standard weights of `Sp₂ₙ` are the characters `εₐ` and `-εₐ`. -/
theorem mem_standardWeights {y : ULift.{u} (Fin n) →₀ ℤ} :
    y ∈ standardWeights.{u} n ↔ ∃ a, y = Finsupp.single a 1 ∨ y = -Finsupp.single a 1 := by
  simp only [standardWeights, mem_map_equiv, ← DFunLike.coe_fn_eq, Finsupp.coe_neg,
    Finsupp.single_eq_pi_single]
  exact mem_signedCoordinateVectors

/-- The standard weights of `Sp₂ₙ` are the characters of norm one. -/
theorem mem_standardWeights_iff_dotProduct_self_eq_one {y : ULift.{u} (Fin n) →₀ ℤ} :
    y ∈ standardWeights.{u} n ↔ ⇑y ⬝ᵥ ⇑y = 1 := by
  rw [mem_standardWeights, ← mem_signedCoordinateVectors_iff_dotProduct_self_eq_one,
    mem_signedCoordinateVectors]
  simp only [← DFunLike.coe_fn_eq, Finsupp.coe_neg, Finsupp.single_eq_pi_single]

/-- The character `εₐ` is a standard weight of `Sp₂ₙ`. -/
@[simp]
theorem single_mem_standardWeights (a : ULift.{u} (Fin n)) :
    Finsupp.single a 1 ∈ standardWeights.{u} n :=
  mem_standardWeights.2 ⟨a, .inl rfl⟩

/-- The character `-εₐ` is a standard weight of `Sp₂ₙ`. -/
@[simp]
theorem neg_single_mem_standardWeights (a : ULift.{u} (Fin n)) :
    -Finsupp.single a 1 ∈ standardWeights.{u} n :=
  mem_standardWeights.2 ⟨a, .inr rfl⟩

/-- **The degree of the standard representation of `Sp₂ₙ` is `2n`.** -/
@[simp]
theorem card_standardWeights : #(standardWeights.{u} n) = 2 * n := by
  rw [standardWeights, card_map, card_signedCoordinateVectors, Fintype.card_ulift,
    Fintype.card_fin]

/-- **The standard representation of `Sp₂ₙ` has trivial determinant**: its weights sum to zero. -/
@[simp]
theorem sum_standardWeights : ∑ y ∈ standardWeights.{u} n, y = 0 := by
  rw [standardWeights, sum_map, Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv, ← map_sum,
    sum_signedCoordinateVectors, map_zero]

/-- **The Weyl group of `Sp₂ₙ` permutes the weights of its standard representation.** -/
@[simp]
theorem weylGroup_smul_mem_standardWeights_iff (w : (diagonalRootDatum.{u} n).weylGroup)
    {y : ULift.{u} (Fin n) →₀ ℤ} :
    w • y ∈ standardWeights.{u} n ↔ y ∈ standardWeights.{u} n := by
  refine RootPairing.weylGroup.smul_mem_iff_of_forall_mapsTo
    (S := (standardWeights.{u} n : Set (ULift.{u} (Fin n) →₀ ℤ))) (fun p y hy ↦ ?_) w
  simp only [mem_coe, mem_standardWeights_iff_dotProduct_self_eq_one,
    dotProduct_self_diagonalRootDatum_reflection] at hy ⊢
  exact hy

end Symplectic

/-! ### The standard representation of `SO_{2n+1}` -/

variable (n) in
/-- The weights `±εᵢ` and `0` of the standard representation of `SO_{2n+1}`, in the character
lattice of its diagonal torus. This lattice is the cocharacter lattice of the diagonal torus of
`Sp₂ₙ`, of which `SO_{2n+1}` is the dual group. -/
def soOddStandardWeights : Finset (ULift.{u} (Fin n) → ℤ) :=
  insert 0 (signedCoordinateVectors (ULift.{u} (Fin n)))

variable (n) in
/-- The standard weights of `SO_{2n+1}` are `0` together with the signed coordinate vectors. -/
theorem soOddStandardWeights_def :
    soOddStandardWeights.{u} n = insert 0 (signedCoordinateVectors (ULift.{u} (Fin n))) :=
  (rfl)

/-- The zero character is a standard weight of `SO_{2n+1}`. -/
@[simp]
theorem zero_mem_soOddStandardWeights : (0 : ULift.{u} (Fin n) → ℤ) ∈ soOddStandardWeights.{u} n :=
  mem_insert_self _ _

/-- The standard weights of `SO_{2n+1}` are `0` and the vectors `εₐ` and `-εₐ`. -/
theorem mem_soOddStandardWeights {y : ULift.{u} (Fin n) → ℤ} :
    y ∈ soOddStandardWeights.{u} n ↔ y = 0 ∨ ∃ a, y = Pi.single a 1 ∨ y = -Pi.single a 1 := by
  rw [soOddStandardWeights, mem_insert, mem_signedCoordinateVectors]

/-- The vector `εₐ` is a standard weight of `SO_{2n+1}`. -/
@[simp]
theorem single_mem_soOddStandardWeights (a : ULift.{u} (Fin n)) :
    Pi.single a 1 ∈ soOddStandardWeights.{u} n :=
  mem_soOddStandardWeights.2 (.inr ⟨a, .inl rfl⟩)

/-- The vector `-εₐ` is a standard weight of `SO_{2n+1}`. -/
@[simp]
theorem neg_single_mem_soOddStandardWeights (a : ULift.{u} (Fin n)) :
    -Pi.single a 1 ∈ soOddStandardWeights.{u} n :=
  mem_soOddStandardWeights.2 (.inr ⟨a, .inr rfl⟩)

/-- The standard weights of `SO_{2n+1}` are the vectors of norm at most one. -/
theorem mem_soOddStandardWeights_iff_dotProduct_self_le_one {y : ULift.{u} (Fin n) → ℤ} :
    y ∈ soOddStandardWeights.{u} n ↔ y ⬝ᵥ y ≤ 1 := by
  rw [soOddStandardWeights, mem_insert, mem_signedCoordinateVectors_iff_dotProduct_self_eq_one,
    ← dotProduct_self_eq_zero]
  have := dotProduct_self_nonneg y
  omega

/-- **The degree of the standard representation of `SO_{2n+1}` is `2n + 1`.** -/
@[simp]
theorem card_soOddStandardWeights : #(soOddStandardWeights.{u} n) = 2 * n + 1 := by
  rw [soOddStandardWeights, card_insert_of_notMem zero_notMem_signedCoordinateVectors,
    card_signedCoordinateVectors, Fintype.card_ulift, Fintype.card_fin]

/-- **The standard representation of `SO_{2n+1}` has trivial determinant**: its weights sum to
zero. -/
@[simp]
theorem sum_soOddStandardWeights : ∑ y ∈ soOddStandardWeights.{u} n, y = 0 := by
  rw [soOddStandardWeights, sum_insert zero_notMem_signedCoordinateVectors, zero_add,
    sum_signedCoordinateVectors]

/-- **The Weyl group of `SO_{2n+1}` permutes the weights of its standard representation.** Its
reflections are the coreflections of `Sp₂ₙ`. -/
@[simp]
theorem weylGroup_smul_mem_soOddStandardWeights_iff (w : (soOddRootDatum.{u} n).weylGroup)
    {y : ULift.{u} (Fin n) → ℤ} :
    w • y ∈ soOddStandardWeights.{u} n ↔ y ∈ soOddStandardWeights.{u} n := by
  refine RootPairing.weylGroup.smul_mem_iff_of_forall_mapsTo
    (S := (soOddStandardWeights.{u} n : Set (ULift.{u} (Fin n) → ℤ))) (fun p y hy ↦ ?_) w
  rw [← Symplectic.flip_diagonalRootDatum, ← RootPairing.coreflection_eq_flip_reflection]
  simp only [mem_coe, mem_soOddStandardWeights_iff_dotProduct_self_le_one,
    Symplectic.dotProduct_self_diagonalRootDatum_coreflection] at hy ⊢
  exact hy

/-! ### Checks -/

/-- The standard representation of the dual group `SO₃` of `Sp₂ = SL₂` has degree `3`, not `2`. -/
example : #(soOddStandardWeights.{0} 1) = 3 := by simp

/-- The standard representation of the dual group `Sp₂` of `SO₃` has degree `2`, not `3`. -/
example : #(Symplectic.standardWeights.{0} 1) = 2 := by simp

end TauCeti
