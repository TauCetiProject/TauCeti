/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Functor
public import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Homomorphisms of Lie groups with surjective Lie map are submersions

A smooth homomorphism `φ : G → G'` of finite-dimensional real Lie groups with boundaryless source
model whose Lie map is surjective is a submersion
(`ContMDiffMonoidMorphism.isSubmersion_of_surjective_lieMap`): its differential at every point is
surjective (`ContMDiffMonoidMorphism.surjective_mfderiv_of_surjective_groupLieAlgebraMap`), and a
smooth map with surjective differentials is a submersion.
-/

public section

noncomputable section

open Function Manifold
open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']

/-- **A homomorphism of Lie groups with surjective Lie map is a submersion**: its differential at
every point is surjective
(`ContMDiffMonoidMorphism.surjective_mfderiv_of_surjective_groupLieAlgebraMap`). -/
theorem ContMDiffMonoidMorphism.isSubmersion_of_surjective_lieMap
    (φ : ContMDiffMonoidMorphism I I' ∞ G G') (hlie : Surjective (lieMap φ)) :
    IsSubmersion I I' ∞ φ := by
  have hφ : Surjective (φ.toMonoidHom.groupLieAlgebraMap I I') := fun v ↦ by
    obtain ⟨D, hD⟩ := hlie ((leftInvariantDerivationLieEquivGroupLieAlgebra
      (ContMDiffMul.isInteriorPoint (I := I') (n := ∞) (by simp) (1 : G'))).symm v)
    rw [← leftInvariantDerivationLieEquivGroupLieAlgebra_symm_groupLieAlgebraMap] at hD
    exact ⟨_, LieEquiv.injective _ hD⟩
  exact (φ.contMDiff_toFun.isSubmersionOfComplement_of_surjective_mfderiv (by simp)
    (φ.surjective_mfderiv_of_surjective_groupLieAlgebraMap hφ)).isSubmersion
