/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.Geometry.Lie.Tangent.Differential

/-!
# The differential of a subgroup inclusion with complexified target

The map used by `TauCeti.RealPoints.Model.compactDifferential` makes sense for
any subgroup of a charted real group equipped with its own charts. Define it
here without a compactness assumption or a choice of algebraic group.
-/

public section

noncomputable section

open scoped Manifold TensorProduct

namespace Subgroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {K : Subgroup G} {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [ChartedSpace H' K]
  {I : ModelWithCorners ℝ E H}

variable (K J I) in
/-- Compose the differential of the inclusion at one with the canonical map from
the ambient tangent space to its complexification. -/
def complexifiedSubtypeDifferential :
    GroupLieAlgebra J K →ₗ[ℝ] (ℂ ⊗[ℝ] GroupLieAlgebra I G) :=
  (TensorProduct.mk ℝ ℂ _ 1).comp (K.subtype.groupLieAlgebraMap J I).toLinearMap

@[simp]
theorem complexifiedSubtypeDifferential_apply (X : GroupLieAlgebra J K) :
    K.complexifiedSubtypeDifferential J I X =
      (1 : ℂ) ⊗ₜ[ℝ] K.subtype.groupLieAlgebraMap J I X :=
  (rfl)

end Subgroup
