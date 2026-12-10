/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.LieAlgebra
public import TauCeti.Geometry.Lie.Tangent.LieEquiv

/-!
# The Lie algebra of a subgroup, read in the tangent Lie algebra

Let `K` be a subgroup of a Lie group `G` without boundary, with Lie algebra
`𝔨 = TauCeti.Lie.lieSubalgebraOfSubgroup K` inside the left-invariant derivations, and let
`e : LeftInvariantDerivation I G ≃ GroupLieAlgebra I G` be evaluation at the identity
(`TauCeti.Lie.leftInvariantDerivationLieEquivGroupLieAlgebra`). A submodule `t` of
`GroupLieAlgebra I G` that is known to be the image `e 𝔨` is identified with `𝔨` by the
restriction of `e⁻¹` (`TauCeti.Lie.equivLieSubalgebraOfSubgroup`), with coercion lemmas
`TauCeti.Lie.coe_equivLieSubalgebraOfSubgroup` and
`TauCeti.Lie.coe_equivLieSubalgebraOfSubgroup_symm`.
-/

public section

noncomputable section

open Manifold
open scoped ContDiff

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {K : Subgroup G} {t : Submodule ℝ (GroupLieAlgebra I G)}

/-- **The image `t` of `𝔨`, identified with `𝔨`.** When `t` is the image of the Lie algebra `𝔨`
of `K` under `e`, the inverse `e⁻¹` restricts to a linear equivalence `t ≃ 𝔨`. -/
def equivLieSubalgebraOfSubgroup
    (ht : t = (lieSubalgebraOfSubgroup (I := I) K).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap) :
    t ≃ₗ[ℝ] (lieSubalgebraOfSubgroup (I := I) K).toSubmodule :=
  (((leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint).toLinearEquiv.submoduleMap _).trans
      (LinearEquiv.ofEq _ _ ht.symm)).symm

/-- The inverse of the identification `t ≃ 𝔨` is `e`. -/
@[simp]
theorem coe_equivLieSubalgebraOfSubgroup_symm
    (ht : t = (lieSubalgebraOfSubgroup (I := I) K).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (D : (lieSubalgebraOfSubgroup (I := I) K).toSubmodule) :
    ((equivLieSubalgebraOfSubgroup ht).symm D : GroupLieAlgebra I G) =
      leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint D :=
  (rfl)

/-- The identification `t ≃ 𝔨` is `e⁻¹`. -/
@[simp]
theorem coe_equivLieSubalgebraOfSubgroup
    (ht : t = (lieSubalgebraOfSubgroup (I := I) K).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap) (H : t) :
    (equivLieSubalgebraOfSubgroup ht H : LeftInvariantDerivation I G) =
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).symm H := by
  conv_rhs => rw [← (equivLieSubalgebraOfSubgroup ht).symm_apply_apply H,
    coe_equivLieSubalgebraOfSubgroup_symm, LieEquiv.symm_apply_apply]

end TauCeti.Lie
