/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Map
public import TauCeti.Geometry.Lie.Subgroup.Unitary.SpecialOrthogonal
public import TauCeti.Geometry.Lie.Tangent.Differential
public import TauCeti.Geometry.Manifold.Instances.Unitary.Special
public import TauCeti.RepresentationTheory.SU2.Adjoint

import TauCeti.Geometry.Lie.Covering

/-!
# The differential of the double cover `SU(2) → SO(3)` and coadjoint stabilizers

The double cover `φ = TauCeti.SU2.toSO3 : SU(2) → SO(3)` is a homomorphism between the Lie groups
`SU(2)` and `SO(3)`, both with the native structure of the special unitary groups
(`Matrix.specialUnitaryGroup.instLieGroup`). This file shows that its differential at the
identity `dφ : Lie(SU(2)) → Lie(SO(3))` is bijective
(`TauCeti.SU2.bijective_groupLieAlgebraMap_toSO3`): the double cover is a covering map
(`TauCeti.SU2.isCoveringMap_toSO3`), hence a local homeomorphism, and a locally homeomorphic
homomorphism of finite-dimensional real Lie groups is a local diffeomorphism
(`MonoidHom.isLocalDiffeomorph_of_isLocalHomeomorph`).

In particular `dφ` is surjective, which is the hypothesis under which coadjoint stabilizers and
coadjoint orbits pass along a homomorphism
(`MonoidHom.stabilizer_coadjointRepresentation_comp_groupLieAlgebraMap`). The coadjoint stabilizer
of `ν_m ∘ dφ` in `SU(2)`, for the functional `ν_m` of the Lie algebra of `SO(3)`
(`TauCeti.specialOrthogonalThreeDualEquiv`), is the preimage of the group of rotations fixing `m`
(`TauCeti.SU2.mem_stabilizer_comp_groupLieAlgebraMap_toSO3_iff`), so it contains the kernel
`{±1}` of the double cover. For `ν_(c e₃)` with `c ≠ 0` it is the diagonal maximal torus
`{diag(z, z⁻¹)}` of `SU(2)`
(`TauCeti.SU2.stabilizer_comp_groupLieAlgebraMap_toSO3_smul_single_two`), which double covers the
circle of rotations about `e₃`. Its generator `-iσ₃/2` has period `4π`, while the rotations about
`e₃` have period `2π` (`TauCeti.lieExp_smul_suTwoEquiv_single_two_eq_one_iff`,
`TauCeti.toSO3_eq_one_iff_of_coe_eq_lieExp`).

As for the special unitary groups, matrices carry the `ℓ²` operator norm: the statements are made
with `open scoped Matrix.Norms.L2Operator` and the local instance `Matrix.l2OpNormedAlgebraReal`.

## Main results

* `TauCeti.SU2.bijective_groupLieAlgebraMap_toSO3`: the differential of `SU(2) → SO(3)` at the
  identity is bijective.
* `TauCeti.SU2.mem_stabilizer_comp_groupLieAlgebraMap_toSO3_iff`,
  `TauCeti.SU2.stabilizer_comp_groupLieAlgebraMap_toSO3_smul_single_two`: the coadjoint
  stabilizers of `ν_m ∘ dφ`, and the maximal torus as the stabilizer of `ν_(c e₃) ∘ dφ`.

## References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Springer GTM 222 (2015),
  Section 1.4 (the homomorphism `SU(2) → SO(3)`).
* J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, second edition, Springer,
  1999, Sections 9.2 and 14.2 (`SU(2)`, `SO(3)` and their coadjoint actions).
-/

public section

open Function Matrix
open scoped ContDiff Manifold Matrix.Norms.L2Operator

namespace TauCeti.SU2

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  Matrix.l2OpNormedAlgebraReal

/-- The model space of `SU(2)`. -/
local notation "I₂" => Matrix.specialUnitaryGroup.model (Fin 2) ℂ

/-- The model space of `SO(3)`. -/
local notation "I₃" => Matrix.specialUnitaryGroup.model (Fin 3) ℝ

/-- **The differential of the double cover `SU(2) → SO(3)` at the identity is bijective.** The
double cover is a covering map, hence a local homeomorphism and so a local diffeomorphism of Lie
groups, whose differential is invertible. -/
theorem bijective_groupLieAlgebraMap_toSO3 : Bijective (toSO3.groupLieAlgebraMap I₂ I₃) := by
  -- The Lie algebra map is the differential at the identity.
  have h : ⇑(toSO3.groupLieAlgebraMap I₂ I₃) = mfderiv I₂ I₃ toSO3 1 :=
    funext (toSO3.groupLieAlgebraMap_apply I₂)
  rw [h]
  exact ((toSO3.isLocalDiffeomorph_of_isLocalHomeomorph I₂ I₃
    isCoveringMap_toSO3.isLocalHomeomorph 1).isInvertible_mfderiv (by simp)).bijective

/-- The differential of the double cover at the identity, as a linear map. -/
local notation "dφ" => ContinuousLinearMap.toLinearMap (MonoidHom.groupLieAlgebraMap toSO3 I₂ I₃)

/-- The coadjoint stabilizers in `SU(2)`. -/
local notation "Stab" => Representation.stabilizer (Lie.coadjointRepresentation ℝ I₂ SU2)

/-- **The coadjoint stabilizer of `ν_m ∘ dφ` in `SU(2)` is the preimage of the rotations fixing
`m`.** -/
theorem mem_stabilizer_comp_groupLieAlgebraMap_toSO3_iff {m : Fin 3 → ℝ} {g : SU2} :
    g ∈ Stab ((specialOrthogonalThreeDualEquiv m).comp dφ) ↔
      (toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ m = m := by
  rw [toSO3.stabilizer_coadjointRepresentation_comp_groupLieAlgebraMap
      bijective_groupLieAlgebraMap_toSO3.surjective, Subgroup.mem_comap,
    mem_stabilizer_coadjointRepresentation_specialOrthogonalThreeDualEquiv_iff]

/-- **The coadjoint stabilizer of `ν_(c e₃) ∘ dφ` in `SU(2)` is the diagonal maximal torus**, for
`c ≠ 0`. It contains the kernel `{±1}` of the double cover and double covers the circle of
rotations about `e₃`. -/
theorem stabilizer_comp_groupLieAlgebraMap_toSO3_smul_single_two {c : ℝ} (hc : c ≠ 0) :
    Stab ((specialOrthogonalThreeDualEquiv (c • Pi.single 2 1)).comp dφ) = torus := by
  ext g
  rw [mem_stabilizer_comp_groupLieAlgebraMap_toSO3_iff, mulVec_smul,
    smul_right_injective _ hc |>.eq_iff, toSO3_mulVec_single_two_eq_self_iff]

end TauCeti.SU2
