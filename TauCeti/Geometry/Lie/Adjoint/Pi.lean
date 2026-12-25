/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.Geometry.Lie.Tangent.Pi

/-!
# The adjoint representation of a finite product of Lie groups

The differentials of evaluation intertwine the adjoint action on the product
with the adjoint action on each factor. This describes the action of the product
of maximal compact subgroups at the infinite places on the tangent Lie algebra.
-/

public noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.Lie

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} [Fintype ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {H : ι → Type*} [∀ i, TopologicalSpace (H i)]
  (I : ∀ i, ModelWithCorners 𝕜 (E i) (H i))
  (G : ι → Type*) [∀ i, TopologicalSpace (G i)] [∀ i, ChartedSpace (H i) (G i)]
  [∀ i, Group (G i)]

local notation "prodModel" => ModelWithCorners.pi I

variable [∀ i, LieGroup (I i) (minSmoothness 𝕜 3) (G i)]
variable [∀ i, CompleteSpace (E i)]

attribute [local instance] lieGroupOne in
/-- The adjoint representation of the product acts componentwise. -/
theorem groupLieAlgebraPiEquiv_tangentAd (g : ∀ i, G i) (X : GroupLieAlgebra prodModel (∀ i, G i))
    (i : ι) :
    groupLieAlgebraPiEquiv I G (tangentAd (I := prodModel) g X) i =
      tangentAd (I := I i) (g i) (groupLieAlgebraPiEquiv I G X i) := by
  rw [groupLieAlgebraPiEquiv_apply, groupLieAlgebraPiEquiv_apply, tangentAd_apply,
    tangentAd_apply, MonoidHom.groupLieAlgebraMap_adjointContinuousLinearMap,
    Pi.evalMonoidHom_apply]

end TauCeti.Lie
