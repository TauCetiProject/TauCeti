/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Functor
public import TauCeti.Geometry.Lie.Subgroup.Stabilizer

/-!
# The exponential map of a stabilizer

Let a Lie group `G` act smoothly on a manifold `M`, and give the stabilizer `G_x` of a point `x` an
embedded Lie subgroup structure, such as the one given by the closed-subgroup theorem. The
differential at `1` of the inclusion `G_x → G` identifies the Lie algebra of `G_x` with the
isotropy algebra `𝔤_x` (`TauCeti.Lie.range_groupLieAlgebraMap_subtype_stabilizer`). This file
records that this identification intertwines the exponential maps of `G_x` and `G`.

## Main statements

* `TauCeti.Lie.exists_linearEquiv_isotropy`: the Lie algebra of `G_x` is `𝔤_x`, compatibly with
  the exponential maps.
-/

public section

noncomputable section

open MulAction
open scoped ContDiff Manifold

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]

/-- **The exponential map of a stabilizer.** The Lie algebra of the stabilizer `G_x`, for an
embedded Lie subgroup structure on it, is the isotropy algebra `𝔤_x`, by an isomorphism which is
the differential at `1` of the inclusion `G_x → G` and is compatible with the exponential maps. -/
theorem exists_linearEquiv_isotropy (x : M) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (d : EmbeddedLieSubgroupData I (stabilizer G x) F) :
    letI := d.chartedSpace
    haveI := d.lieGroup
    ∃ e : F ≃ₗ[ℝ] (InfinitesimalAction.fundamental I G I' M).isotropy x, ∀ η : F,
      (e η : GroupLieAlgebra I G) = (stabilizer G x).subtype.groupLieAlgebraMap 𝓘(ℝ, F) I η ∧
      ((mulInvariantExp (I := 𝓘(ℝ, F)) (G := stabilizer G x) η : stabilizer G x) : G) =
        mulInvariantExp (I := I) (e η : GroupLieAlgebra I G) := by
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have hrange := range_groupLieAlgebraMap_subtype_stabilizer (I' := I') d
  let e : F ≃ₗ[ℝ] (InfinitesimalAction.fundamental I G I' M).isotropy x :=
    (LinearEquiv.ofInjective _ d.injective_groupLieAlgebraMap_subtype).trans
      (LinearEquiv.ofEq _ _ hrange)
  have he (η : F) :
      (e η : GroupLieAlgebra I G) = (stabilizer G x).subtype.groupLieAlgebraMap 𝓘(ℝ, F) I η :=
    -- `GroupLieAlgebra 𝓘(ℝ, F) G_x` is the model space `F` by definition.
    (LinearEquiv.coe_ofEq_apply hrange _).trans
      (LinearEquiv.ofInjective_apply _ (show GroupLieAlgebra 𝓘(ℝ, F) (stabilizer G x) from η))
  refine ⟨e, fun η ↦ ⟨he η, ?_⟩⟩
  rw [he]
  exact (stabilizer G x).subtype.map_mulInvariantExp d.contMDiff_subtypeVal η

end TauCeti.Lie
