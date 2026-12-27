/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Tangent.LieEquiv
public import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Bilinear forms on the tangent space at the identity

For a finite-dimensional smooth real Lie group `G`, a bilinear form on the Lie algebra
`LeftInvariantDerivation I G` is transported to a continuous bilinear form on the tangent space at
the identity, across the canonical equivalence between the two.

## Main definitions

* `TauCeti.Lie.tangentBilinForm`: a bilinear form on left-invariant derivations, read on the tangent
  space at the identity.

## Main results

* `TauCeti.Lie.tangentBilinForm_apply`: its value on two tangent vectors.
* `TauCeti.Lie.tangentBilinForm_leftInvariantDerivationEquivGroupLieAlgebra`: its value on the
  values at the identity of two left-invariant derivations.
-/

public section

noncomputable section

namespace TauCeti.Lie

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- A bilinear form on the Lie algebra of left-invariant derivations, read on `T_1 G` through
evaluation at the identity. It is continuous because `T_1 G` is finite-dimensional. -/
def tangentBilinForm (β : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)) :
    TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ :=
  haveI : FiniteDimensional ℝ (TangentSpace I (1 : G)) := inferInstanceAs (FiniteDimensional ℝ E)
  LinearMap.toContinuousBilinearMap (β.compl₁₂
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp)
        (1 : G))).symm.toLinearEquiv.toLinearMap
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp)
        (1 : G))).symm.toLinearEquiv.toLinearMap)

/-- The transported form on two tangent vectors is the original form on their left-invariant
derivations. -/
@[simp]
theorem tangentBilinForm_apply (β : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G))
    (a c : TangentSpace I (1 : G)) :
    tangentBilinForm β a c =
      β (tangentToLeftInvariantDerivation a) (tangentToLeftInvariantDerivation c) := by
  refine (LinearMap.toContinuousBilinearMap_apply _ _ _).trans ?_
  simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv,
    leftInvariantDerivationLieEquivGroupLieAlgebra_symm_apply]

/-- The transported form on the values at the identity of two left-invariant derivations is the
original form on the derivations. -/
theorem tangentBilinForm_leftInvariantDerivationEquivGroupLieAlgebra [T2Space G]
    (β : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)) (h₁ : I.IsInteriorPoint (1 : G))
    (X Y : LeftInvariantDerivation I G) :
    tangentBilinForm β (leftInvariantDerivationEquivGroupLieAlgebra h₁ X)
      (leftInvariantDerivationEquivGroupLieAlgebra h₁ Y) = β X Y := by
  simp

end TauCeti.Lie
