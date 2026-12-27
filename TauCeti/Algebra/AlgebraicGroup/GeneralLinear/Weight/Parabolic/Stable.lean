/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.BlockWeight
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Duality
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Stable
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order

/-!
# Standard parabolic subgroups of `GLₙ₊₁` stable under a unitary action

For a unitary group in `n + 1` variables, the Galois group acts on `GLₙ₊₁` through a quadratic
extension by `g ↦ t w₀ (g⁻¹)ᵀ w₀⁻¹ t⁻¹`, where `w₀` is the permutation matrix reversing the
coordinates and `t` is an upper-triangular matrix. The automorphism that preserves the standard
pinning is the case of the diagonal matrix `t` with alternating entries `1` and `-1`.

This automorphism carries the standard block parabolic subgroup `P_J` of a label `J` in `Fin n` onto
`P_{J*}`, where `J* = {n - 1 - j | j ∈ J}`. So `P_J` is stable under the action exactly when `J` is
symmetric under the reversal `j ↦ n - 1 - j`. In particular the upper-triangular subgroup is stable.

## Main results

* `TauCeti.GeneralLinear.comapOfSurjective_conj_reverseInverseTranspose_standardWeight`: the
  automorphism carries `P_J` onto `P_{J*}`.
* `TauCeti.GeneralLinear.isStable_standardWeight_iff_map_revPerm_eq`: the stable standard
  parabolic subgroups.
* `TauCeti.GeneralLinear.isStable_upperTriangular_of_unitary`: the upper-triangular subgroup is
  stable.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat

namespace TauCeti.GeneralLinear

universe u v

variable {k : Type u} [CommRing k] {n : ℕ}

/-- Let `t` be an upper-triangular matrix. The inverse image of the standard block parabolic `P_J`
under the coordinate automorphism of `g ↦ t w₀ (g⁻¹)ᵀ w₀⁻¹ t⁻¹` is the standard block parabolic of
the reversed label `J* = {n - 1 - j | j ∈ J}`. -/
theorem comapOfSurjective_conj_reverseInverseTranspose_standardWeight (J : Finset (Fin n))
    {t : GL (Fin (n + 1)) k} (ht : t ∈ upperTriangularGroup (Fin (n + 1)) k) :
    (weightParabolicDefiningHopfIdeal k (standardWeight J)).comapOfSurjective
        (conjCoordinateIso t ≪≫ reverseInverseTransposeCoordinateIso k n).hom.hom
        (ConcreteCategory.bijective_of_isIso
          (conjCoordinateIso t ≪≫ reverseInverseTransposeCoordinateIso k n).hom).2 =
      weightParabolicDefiningHopfIdeal k (standardWeight (J.map Fin.revPerm.toEmbedding)) := by
  -- Conjugation by `t` fixes `P_{J*}`, since `t` is a point of it.
  have ht' := HopfIdeal.conjugate_eq_self_of_mem_quotientPointsSubgroup _
    (quotientPointsSubgroup_le_of_le _
      (weightParabolicDefiningHopfIdeal_standardWeight_le_upperTriangular k
        (J.map Fin.revPerm.toEmbedding)) _
      ((UpperTriangular.mem_definingPointsSubgroup_iff k (n + 1) _).mpr
        (((pointsMulEquiv (R := k) (A := k) (n + 1)).apply_symm_apply t).symm ▸ ht)))
  refine HopfIdeal.ext fun x ↦ ?_
  rw [← ht', ← comapOfSurjective_conjCoordinateIso_eq_conjugate,
    ← comapOfSurjective_reverseInverseTransposeCoordinateIso_standardWeight]
  simp [HopfIdeal.mem_comapOfSurjective]

variable {W : Type v} [Group W] {σ : W →* Aut (coordinateHopfAlgebra k (n + 1))}

/-- **Stable standard parabolic subgroups for a unitary group.** Suppose that each element of `W`
acts on `GLₙ₊₁` trivially or by `g ↦ t w₀ (g⁻¹)ᵀ w₀⁻¹ t⁻¹` for an upper-triangular matrix `t`, where
`w₀` reverses the coordinates, and that `W` does not act trivially. Then the standard block
parabolic subgroup `P_J` is stable exactly when its label `J` is symmetric under `j ↦ n - 1 - j`. -/
theorem isStable_standardWeight_iff_map_revPerm_eq [Nontrivial k] (J : Finset (Fin n))
    (hσ : ∀ w, σ w = 1 ∨ ∃ t : GL (Fin (n + 1)) k, t ∈ upperTriangularGroup (Fin (n + 1)) k ∧
      (σ w).asIso = conjCoordinateIso t ≪≫ reverseInverseTransposeCoordinateIso k n)
    (hne : σ ≠ 1) :
    (weightParabolicDefiningHopfIdeal k (standardWeight J)).IsStable σ ↔
      J.map Fin.revPerm.toEmbedding = J := by
  rw [HopfIdeal.isStable_iff_comapOfSurjective_eq]
  constructor
  · intro h
    obtain ⟨w, hw⟩ : ∃ w, σ w ≠ 1 := by
      by_contra! hc
      exact hne (MonoidHom.ext hc)
    obtain ⟨t, ht, hwt⟩ := (hσ w).resolve_left hw
    have h' := h w
    simp only [hwt, comapOfSurjective_conj_reverseInverseTranspose_standardWeight J ht] at h'
    exact (standardWeightParabolicOrderEmbedding k).injective (by simpa using h')
  · intro h w
    rcases hσ w with hw | ⟨t, ht, hwt⟩
    · refine HopfIdeal.ext fun x ↦ ?_
      simp [hw]
    · simp only [hwt, comapOfSurjective_conj_reverseInverseTranspose_standardWeight J ht, h]

/-- **The upper-triangular subgroup is stable for a unitary group.** Suppose that each element of
`W` acts on `GLₙ₊₁` trivially or by `g ↦ t w₀ (g⁻¹)ᵀ w₀⁻¹ t⁻¹` for an upper-triangular matrix `t`,
where `w₀` reverses the coordinates. Then the upper-triangular subgroup is stable. -/
theorem isStable_upperTriangular_of_unitary [Nontrivial k]
    (hσ : ∀ w, σ w = 1 ∨ ∃ t : GL (Fin (n + 1)) k, t ∈ upperTriangularGroup (Fin (n + 1)) k ∧
      (σ w).asIso = conjCoordinateIso t ≪≫ reverseInverseTransposeCoordinateIso k n) :
    (UpperTriangular.definingHopfIdeal k (n + 1)).IsStable σ := by
  by_cases hne : σ = 1
  · exact hne ▸ HopfIdeal.isStable_one _
  · rw [← weightParabolicDefiningHopfIdeal_standardWeight_empty,
      isStable_standardWeight_iff_map_revPerm_eq _ hσ hne, Finset.map_empty]

end TauCeti.GeneralLinear
