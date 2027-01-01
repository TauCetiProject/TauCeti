/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Data
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePoints.LieGroup
import TauCeti.Geometry.Lie.Adjoint.Growth
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePoints.Matrix

/-!
# Growth of the adjoint representation at the infinite places

Let `G = Spec H` be a smooth affine group over a number field `K`. The matrix coefficients of the
adjoint representation of the real Lie group `∏_{w | ∞} G(K_w)` are bounded by powers of the height
of an `AutomorphicData`. This is the hypothesis under which the group acts with moderate growth on
spaces of functions of uniform moderate growth
(`TauCeti.UniformGrowthStage.exists_seminorm_contRepresentation_le_pow`).

## Main results

* `TauCeti.AdelicPoints.AutomorphicData.hasModerateGrowth_tangentAd`: the adjoint representation of
  `∏_w G(K_w)` has moderate growth for the height.
-/

public section

open NumberField
open scoped NumberField ContDiff Manifold Matrix.Norms.Operator
open scoped NumberField.InfinitePlace.Completion

namespace TauCeti.AdelicPoints.AutomorphicData

open PointTopology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

universe u
variable {K H : Type u} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  [Algebra.Smooth K H] (d : AutomorphicData K H)

/-- **The adjoint representation of `∏_w G(K_w)` has moderate growth for the height.** For every
`X` in the Lie algebra and every linear map `l` from the Lie algebra to a normed space, the norm of
`l (Ad(g) X)` is bounded by a constant times a power of the height of `(g, 1)`. -/
theorem hasModerateGrowth_tangentAd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : GroupLieAlgebra (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w))
    (l : GroupLieAlgebra (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w) →ₗ[ℝ] F) :
    HasModerateGrowth d.groupHeight.restrictFst
      fun g ↦ l (Lie.tangentAd (I := infinitePointsModel K H) g X) := by
  -- The closed immersion of the data embeds the group in the units of `∏_w M_n(K_w)`. There `Ad(g)`
  -- is `X ↦ g X g⁻¹`, and the norm of the matrix of `g` is at most `n` times the height.
  let ρ := (infiniteMatrix d.embedding).comp (infinitePlacesEmbed (𝓞 K) K H)
  have hρ : Continuous ρ := by
    rw [MonoidHom.coe_comp]
    exact (isInducing_infiniteMatrix_comp d.embedding
      isInducing_infinitePlaceProjection_infinitePlacesEmbed).continuous
  have : DiscreteTopology ρ.ker := by
    rw [ρ.ker_eq_bot (infiniteMatrix_infinitePlacesEmbed_injective d.embedding)]
    exact Subsingleton.discreteTopology
  have hH : HasModerateGrowth d.groupHeight.restrictFst ρ :=
    ((HasModerateGrowth.height d.groupHeight.restrictFst.nonneg).const_smul
      (d.embedding.dim : ℝ)).of_norm_le fun g ↦ by
        rw [MonoidHom.comp_apply]
        refine (norm_infiniteMatrix_le d.embedding _).trans ?_
        rw [infinitePlacesEmbed_apply, ← height_def, Pi.smul_apply, smul_eq_mul,
          GroupHeight.restrictFst_apply, coe_groupHeight]
        exact Real.le_norm_self _
  simpa only [Lie.tangentAd_apply] using
    ρ.hasModerateGrowth_adjointContinuousLinearMap_of_discreteTopology_ker hρ hH X l

end TauCeti.AdelicPoints.AutomorphicData
