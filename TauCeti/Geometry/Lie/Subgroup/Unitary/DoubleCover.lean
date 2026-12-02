/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Tangent.Differential
public import TauCeti.Geometry.Manifold.Instances.Unitary.Special
public import TauCeti.RepresentationTheory.SU2.Adjoint

import TauCeti.Geometry.Lie.AutomaticSmoothness
import TauCeti.Geometry.Lie.Subgroup.NormalQuotient

/-!
# The differential of the double cover `SU(2) → SO(3)`

The double cover `TauCeti.SU2.toSO3 : SU(2) → SO(3)` is a homomorphism between the Lie groups
`SU(2)` and `SO(3)`, both with the native structure of the special unitary groups
(`Matrix.specialUnitaryGroup.instLieGroup`). This file shows that its differential at the
identity `dφ : Lie(SU(2)) → Lie(SO(3))` is surjective
(`TauCeti.SU2.surjective_groupLieAlgebraMap_toSO3`).

The double cover factors as the projection `π : SU(2) → SU(2) ⧸ {±1}` onto the quotient Lie group
by its closed kernel, followed by the isomorphism of topological groups
`SU(2) ⧸ {±1} ≃ₜ* SO(3)` (`TauCeti.SU2.quotientKerToSO3`). The differential of `π` at the
identity is surjective (`Subgroup.surjective_groupLieAlgebraMap_mk'`). An isomorphism of
topological groups between Lie groups is a diffeomorphism
(`ContinuousMulEquiv.toDiffeomorph`), so its differential is invertible. By the chain rule
(`MonoidHom.groupLieAlgebraMap_comp`), `dφ` is surjective.

This is the hypothesis under which coadjoint orbits pass along a homomorphism
(`MonoidHom.coadjointOrbitDiffeomorph`), so that the coadjoint orbits of `SU(2)` are those of
`SO(3)`.

As for the special unitary groups, matrices carry the `ℓ²` operator norm: the statement is made
with `open scoped Matrix.Norms.L2Operator` and the local instance `Matrix.l2OpNormedAlgebraReal`.

## Main results

* `TauCeti.SU2.surjective_groupLieAlgebraMap_toSO3`: the differential of `SU(2) → SO(3)` at the
  identity is surjective.

## References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Springer GTM 222 (2015),
  Section 1.4 (the homomorphism `SU(2) → SO(3)`).
-/

public section

open Function
open scoped ContDiff Manifold Matrix.Norms.L2Operator

namespace TauCeti.SU2

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  Matrix.l2OpNormedAlgebraReal

/-- The model space of `SU(2)`. -/
local notation "I₂" => Matrix.specialUnitaryGroup.model (Fin 2) ℂ

/-- The model space of `SO(3)`. -/
local notation "I₃" => Matrix.specialUnitaryGroup.model (Fin 3) ℝ

/-- **The differential of the double cover `SU(2) → SO(3)` at the identity is surjective.** The
double cover is the projection onto `SU(2) ⧸ {±1}`, whose differential is surjective, followed by
the isomorphism `SU(2) ⧸ {±1} ≃ₜ* SO(3)`, which is a diffeomorphism. -/
theorem surjective_groupLieAlgebraMap_toSO3 : Surjective (toSO3.groupLieAlgebraMap I₂ I₃) := by
  have hN : IsClosed (toSO3.ker : Set SU2) := isClosed_singleton.preimage continuous_toSO3
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I₂ hN
  have := Subgroup.lieGroup_quotientOfIsClosed (I := I₂) hN
  have := Subgroup.isManifold_quotientOfIsClosed (I := I₂) hN
  let ψ : SU2 ⧸ toSO3.ker →* Matrix.specialOrthogonalGroup (Fin 3) ℝ := quotientKerToSO3
  have hcomp : toSO3 = ψ.comp (QuotientGroup.mk' toSO3.ker) :=
    MonoidHom.ext fun g ↦ (quotientKerToSO3_mk g).symm
  have hπ : MDifferentiableAt I₂ 𝓘(ℝ, Subgroup.QuotientModelSpace I₂ toSO3.ker)
      (QuotientGroup.mk' toSO3.ker) 1 :=
    (Subgroup.isSubmersion_quotientMk (I := I₂) hN).contMDiff.mdifferentiableAt (by simp)
  have hψ : MDifferentiableAt 𝓘(ℝ, Subgroup.QuotientModelSpace I₂ toSO3.ker) I₃ ψ 1 :=
    (Lie.contMDiff_of_continuous_monoidHom ψ quotientKerToSO3.continuous).mdifferentiableAt
      (by simp)
  rw [hcomp, MonoidHom.groupLieAlgebraMap_comp _ _ hψ hπ, ContinuousLinearMap.coe_comp]
  refine Surjective.comp (fun v ↦ ?_) (Subgroup.surjective_groupLieAlgebraMap_mk' (I := I₂) hN)
  -- The isomorphism `SU(2) ⧸ {±1} ≃ₜ* SO(3)` is a diffeomorphism, with invertible differential.
  obtain ⟨w, hw⟩ := (((quotientKerToSO3.toDiffeomorph
    𝓘(ℝ, Subgroup.QuotientModelSpace I₂ toSO3.ker) I₃).isLocalDiffeomorph 1).isInvertible_mfderiv
      (by simp)).surjective v
  rw [ContinuousMulEquiv.coe_toDiffeomorph] at hw
  exact ⟨w, by rw [MonoidHom.groupLieAlgebraMap_apply]; exact hw⟩

end TauCeti.SU2
