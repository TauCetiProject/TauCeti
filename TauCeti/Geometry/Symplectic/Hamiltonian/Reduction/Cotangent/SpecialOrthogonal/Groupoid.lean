/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Groupoid.CoadjointOrbit
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Cotangent.SpecialOrthogonal
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Stabilizer
public import TauCeti.Topology.CategoryTheory.ActionGroupoid.Isotropy

import TauCeti.Data.Matrix.DotProduct

/-!
# Groupoid reduction of `T*ℝ³` by the rotations

The rotation group `SO(3)` acts on `T*ℝ³` by the cotangent lift, with the coadjoint-equivariant
moment map `μ(q, p) = ν_(q ⨯₃ p)`, the angular momentum read in the dual of the Lie algebra of
`SO(3)` (`TauCeti.CotangentBundle.momentMap_specialOrthogonalGroup_eq`). Here `ν_m` is the
functional `TauCeti.specialOrthogonalThreeDualEquiv m` attached to `m ∈ ℝ³`, and the coadjoint
action of a rotation `g` is `Ad*_g ν_m = ν_(g m)`. Equivalently, the cotangent
groupoid `T*SO(3) ⇉ 𝔰𝔬(3)*`, the action groupoid of the coadjoint action, acts on `T*ℝ³` along
`μ` (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isLieGroupoidAction`), and reduction by this
groupoid at a value `ν` is the quotient of the level `μ⁻¹(ν)` by the isotropy group of the groupoid
at `ν`, which recovers the Marsden–Weinstein–Meyer reduced space `μ⁻¹(ν) / G_ν`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isotropyQuotientDiffeomorphOrbitRelQuotient`). This
file computes the groupoid data of this example at a nonzero value `ν = ν_m`, `m ≠ 0`. The
statements about the groupoid alone are in the namespace `TauCeti.CotangentGroupoid`, the others in
`TauCeti.CotangentBundle`.

* **The groupoid orbit is a sphere.** There is an arrow of the cotangent groupoid from `ν_m` to
  `ν_m'` exactly when `|m'| = |m|` (`nonempty_hom_objOf_specialOrthogonalThreeDualEquiv_iff`): the
  orbit `O` of `ν_m` is the sphere of radius `|m|`.
* **The isotropy is `SO(2)`.** The labels of the isotropy arrows at `ν_m` are exactly the rotations
  fixing `m` (`range_isotropy_label_objOf_specialOrthogonalThreeDualEquiv`), so for `m ≠ 0` the
  isotropy group is isomorphic to `SO(2)`
  (`nonempty_isotropy_mulEquiv_specialOrthogonalGroup_fin_two`).
* **The level is not invariant.** Every covector is an angular momentum
  (`momentMap_specialOrthogonalGroup_surjective`), so every level is nonempty, and the level
  `μ⁻¹(ν_m)` is invariant under all of `SO(3)` only for `m = 0`
  (`forall_momentMap_specialOrthogonalGroup_smul_eq_iff`). So for `m ≠ 0` the whole group does not
  act on `μ⁻¹(ν_m)` and the naive quotient `μ⁻¹(ν_m) / SO(3)` is not defined: it is the isotropy
  group `G_ν ≅ SO(2)` that acts on the level.
* **Dimensions.** At a point of nonzero angular momentum, the tangent space `dμ⁻¹(𝔤 · μ(z))` of
  the preimage `μ⁻¹(O)` of the orbit
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.range_mfderiv_fst_orbitFiberProduct`) has
  dimension `6 - 3 + 2 = 5`
  (`finrank_comap_differential_range_coadjointTangentMap_specialOrthogonalGroup`). `SO(3)` acts
  freely there (`TauCeti.CotangentBundle.stabilizer_specialOrthogonalGroup_eq_bot`), so
  `μ⁻¹(O) / SO(3)` has dimension `5 - 3 = 2`, that of the reduced space `μ⁻¹(ν_m) / G_ν`
  (`TauCeti.CotangentBundle.finrank_quotientModelSpace_specialOrthogonalGroup`), to which it is
  diffeomorphic
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductQuotientDiffeomorph`).

## References

* K. Mikami and A. Weinstein, *Moments and reduction for symplectic groupoids*, Publ. Res. Inst.
  Math. Sci. 24 (1988), 121–140 (reduction by the cotangent groupoid and its comparison with
  Marsden–Weinstein reduction).
* J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Sections 11.4 and 14.2 (the angular momentum and the coadjoint
  orbits of `SO(3)`).
-/

public section

noncomputable section

open Module Matrix CategoryTheory MulAction
open scoped Manifold ContDiff Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti

/-- The rotation group `SO(3)`. -/
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The model of the rotation group `SO(3)`. -/
local notation "I₃" => Matrix.specialUnitaryGroup.model (Fin 3) ℝ

/-- The Lie algebra of the rotation group `SO(3)`. -/
local notation "𝔰𝔬₃" => GroupLieAlgebra I₃ SO₃

/-- The cotangent bundle `T*ℝ³`. -/
local notation "T*ℝ³" => CotangentBundle 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)

namespace CotangentGroupoid

/-! ### The orbit and the isotropy of the cotangent groupoid -/

/-- **The orbits of the cotangent groupoid of `SO(3)` are spheres**: there is an arrow of
`T*SO(3) ⇉ 𝔰𝔬(3)*` from `ν_m` to `ν_m'` exactly when `m'` and `m` have the same length. -/
theorem nonempty_hom_objOf_specialOrthogonalThreeDualEquiv_iff {m m' : Fin 3 → ℝ} :
    Nonempty (objOf I₃ SO₃ (specialOrthogonalThreeDualEquiv m) ⟶
      objOf I₃ SO₃ (specialOrthogonalThreeDualEquiv m')) ↔ m' ⬝ᵥ m' = m ⬝ᵥ m := by
  rw [nonempty_hom_objOf_iff, ← Set.mem_range (f := fun g ↦
      Lie.coadjointRepresentation ℝ I₃ SO₃ g (specialOrthogonalThreeDualEquiv m)),
    range_coadjointRepresentation_specialOrthogonalThreeDualEquiv,
    specialOrthogonalThreeDualEquiv.injective.mem_set_image, Set.mem_ofPred_eq]

/-- **The isotropy of the cotangent groupoid of `SO(3)` at `ν_m` consists of the rotations about
`m`**: the labels of the arrows of `T*SO(3) ⇉ 𝔰𝔬(3)*` from `ν_m` to itself are exactly the
rotations fixing `m`. -/
theorem range_isotropy_label_objOf_specialOrthogonalThreeDualEquiv (m : Fin 3 → ℝ) :
    Set.range (fun g : Isotropy (ActionCategory SO₃ (Lie.CoadjointModule I₃ SO₃))
        (objOf I₃ SO₃ (specialOrthogonalThreeDualEquiv m)) ↦ g.arrow.hom.hom) =
      {g : SO₃ | (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ m = m} := by
  have h : (fun g : Isotropy (ActionCategory SO₃ (Lie.CoadjointModule I₃ SO₃))
        (objOf I₃ SO₃ (specialOrthogonalThreeDualEquiv m)) ↦ g.arrow.hom.hom) =
      Subtype.val ∘ ActionGroupoid.isotropyContinuousMulEquivStabilizer SO₃ _ :=
    funext fun g ↦ (ActionGroupoid.coe_isotropyContinuousMulEquivStabilizer_apply _ g).symm
  rw [h, Set.range_comp,
    (ActionGroupoid.isotropyContinuousMulEquivStabilizer SO₃ _).surjective.range_eq,
    Set.image_univ, Subtype.range_coe]
  ext g
  -- The stabilizer of the object `ν_m` is the coadjoint stabilizer of `ν_m`.
  exact (SetLike.ext_iff.1 (stabilizer_back_objOf (I := I₃) (G := SO₃)
    (specialOrthogonalThreeDualEquiv m)) g).trans
      mem_stabilizer_coadjointRepresentation_specialOrthogonalThreeDualEquiv_iff

/-- **The isotropy of the cotangent groupoid of `SO(3)` at a nonzero `ν_m` is `SO(2)`**: the group
of arrows of `T*SO(3) ⇉ 𝔰𝔬(3)*` from `ν_m` to itself, the group of rotations about `m`, is
isomorphic to the rotation group of the plane. -/
theorem nonempty_isotropy_mulEquiv_specialOrthogonalGroup_fin_two {m : Fin 3 → ℝ} (hm : m ≠ 0) :
    Nonempty (Isotropy (ActionCategory SO₃ (Lie.CoadjointModule I₃ SO₃))
        (objOf I₃ SO₃ (specialOrthogonalThreeDualEquiv m)) ≃*
      specialOrthogonalGroup (Fin 2) ℝ) := by
  have hmm : 0 ≤ m ⬝ᵥ m := dotProduct_self_nonneg m
  obtain ⟨e⟩ := Matrix.SpecialOrthogonalGroup.nonempty_mulEquiv_stabilizer
    (dotProduct_self_eq_zero.not.2 hm) ⟨√(m ⬝ᵥ m), (Real.mul_self_sqrt hmm).symm⟩
  -- The coadjoint stabilizer of `ν_m` is the stabilizer of `m`.
  have hstab : (Lie.coadjointRepresentation ℝ I₃ SO₃).stabilizer
      (specialOrthogonalThreeDualEquiv m) = stabilizer SO₃ m := by
    ext g
    rw [mem_stabilizer_coadjointRepresentation_specialOrthogonalThreeDualEquiv_iff,
      SpecialOrthogonalGroup.mem_stabilizer_iff_mulVec_eq_self]
  exact ⟨((ActionGroupoid.isotropyContinuousMulEquivStabilizer SO₃ _).toMulEquiv.trans
    (MulEquiv.subgroupCongr ((stabilizer_back_objOf _).trans hstab))).trans e.symm⟩

end CotangentGroupoid

namespace CotangentBundle

/-! ### The levels of the angular momentum -/

/-- **Every covector is an angular momentum**: the moment map `μ(q, p) = ν_(q ⨯₃ p)` of the
rotations of `T*ℝ³` is onto `𝔰𝔬(3)*`, so each of its levels is nonempty. -/
theorem momentMap_specialOrthogonalGroup_surjective :
    Function.Surjective (momentMap I₃ SO₃ : T*ℝ³ → Module.Dual ℝ 𝔰𝔬₃) := by
  intro c
  obtain ⟨ℓ, rfl⟩ := specialOrthogonalThreeDualEquiv.surjective c
  -- The point `q = e₀`, `p = r e₁` has angular momentum `r e₂`, where `r = |ℓ|`.
  set r := √(ℓ ⬝ᵥ ℓ)
  set z₀ : T*ℝ³ := (modelSpaceDiffeomorph (Fin 3 → ℝ)).symm
    (Pi.single 0 1, LinearMap.toContinuousLinearMap (dotProductEquiv ℝ (Fin 3) (r • Pi.single 1 1)))
  have hz₀ : momentMap I₃ SO₃ z₀ = specialOrthogonalThreeDualEquiv (r • Pi.single 2 1) := by
    rw [momentMap_specialOrthogonalGroup_eq, Diffeomorph.apply_symm_apply,
      cotangentAngularMomentum_apply]
    congr 1
    ext i
    fin_cases i <;> simp [cross_apply]
  -- A rotation carries `r e₂` to `ℓ`, which has the same length.
  obtain ⟨g, hg⟩ : ∃ g : SO₃, Lie.coadjointRepresentation ℝ I₃ SO₃ g
      (specialOrthogonalThreeDualEquiv (r • Pi.single 2 1)) =
        specialOrthogonalThreeDualEquiv ℓ := by
    rw [← Set.mem_range, range_coadjointRepresentation_specialOrthogonalThreeDualEquiv]
    refine ⟨ℓ, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, smul_dotProduct, dotProduct_smul, dotProduct_single_one,
      Pi.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one,
      Real.mul_self_sqrt (dotProduct_self_nonneg ℓ)]
  exact ⟨g • z₀, by rw [isEquivariantMomentMap_momentMap.apply_smul, hz₀, hg]⟩

/-- **The levels of nonzero angular momentum are not invariant**: the level `μ⁻¹(ν_m)` of the
moment map of the rotations of `T*ℝ³` is preserved by every rotation exactly when `m = 0`. So for
`m ≠ 0` the group `SO(3)` does not act on `μ⁻¹(ν_m)`; only the stabilizer of `ν_m` does. -/
theorem forall_momentMap_specialOrthogonalGroup_smul_eq_iff {m : Fin 3 → ℝ} :
    (∀ (g : SO₃) (z : T*ℝ³), momentMap I₃ SO₃ z = specialOrthogonalThreeDualEquiv m →
      momentMap I₃ SO₃ (g • z) = specialOrthogonalThreeDualEquiv m) ↔ m = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨z, hz⟩ := momentMap_specialOrthogonalGroup_surjective
      (specialOrthogonalThreeDualEquiv m)
    obtain ⟨g, hg⟩ : ∃ g : SO₃, Lie.coadjointRepresentation ℝ I₃ SO₃ g
        (specialOrthogonalThreeDualEquiv m) = specialOrthogonalThreeDualEquiv (-m) := by
      rw [← Set.mem_range, range_coadjointRepresentation_specialOrthogonalThreeDualEquiv]
      exact ⟨-m, by simp, rfl⟩
    have hgz := h g z hz
    rw [isEquivariantMomentMap_momentMap.apply_smul, hz, hg,
      specialOrthogonalThreeDualEquiv.injective.eq_iff] at hgz
    exact funext fun i ↦ CharZero.neg_eq_self_iff.1 (congrFun hgz i)
  · rintro rfl g z hz
    rw [isEquivariantMomentMap_momentMap.apply_smul, hz, map_zero, map_zero]

/-- **The preimage of a nonzero coadjoint orbit is five-dimensional.** At a point `z` of `T*ℝ³`
with `μ(z) ≠ 0`, the vectors that `dμ_z` sends into the tangent space `𝔤 · μ(z)` of the coadjoint
orbit `O` of `μ(z)`, which form the tangent space of the preimage `μ⁻¹(O)`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.range_mfderiv_fst_orbitFiberProduct`), have
dimension `dim ker dμ_z + dim O = 3 + 2 = 5`. -/
theorem finrank_comap_differential_range_coadjointTangentMap_specialOrthogonalGroup
    {z : T*ℝ³} (hz : momentMap I₃ SO₃ z ≠ 0) :
    finrank ℝ ((LinearMap.range (momentMap I₃ SO₃ z).coadjointTangentMap).comap
      (isEquivariantMomentMap_momentMap.differential z)) = 5 := by
  have hℓ : cotangentAngularMomentum (modelSpaceDiffeomorph (Fin 3 → ℝ) z) ≠ 0 := fun h0 ↦
    hz (by rw [momentMap_specialOrthogonalGroup_eq, h0, map_zero])
  -- The tangent space of the orbit is the quotient of `𝔰𝔬(3)` by the line `𝔤_(μ z)`.
  have hrange : finrank ℝ (LinearMap.range (momentMap I₃ SO₃ z).coadjointTangentMap) = 2 := by
    have hq := Submodule.finrank_quotient_add_finrank
      (lieAnnihilator ℝ 𝔰𝔬₃ (momentMap I₃ SO₃ z)).toSubmodule
    have h1 : finrank ℝ (lieAnnihilator ℝ 𝔰𝔬₃ (momentMap I₃ SO₃ z)).toSubmodule = 1 := by
      rw [momentMap_specialOrthogonalGroup_eq]
      exact finrank_lieAnnihilator_specialOrthogonalThreeDualEquiv hℓ
    rw [LinearMap.finrank_range_of_inj (Module.Dual.coadjointTangentMap_injective _)]
    rw [finrank_groupLieAlgebra_specialOrthogonalGroup_fin_three] at hq
    omega
  have hsurj := differential_surjective_momentMap_specialOrthogonalGroup
    isEquivariantMomentMap_momentMap hz
  rw [LinearMap.finrank_comap_of_surjective hsurj, hrange,
    finrank_ker_differential_momentMap_specialOrthogonalGroup isEquivariantMomentMap_momentMap hℓ]

end CotangentBundle

end TauCeti
