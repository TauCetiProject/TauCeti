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

For a finite product of Lie groups over a nontrivially normed field,
the adjoint action of `g` on the i-th coordinate is the adjoint action
of `g i` on that factor. Restricting to a product of subgroups gives
their componentwise action, for example for maximal compact subgroups
of real Lie groups.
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

/-- Conjugation on a finite product differentiates coordinatewise. -/
@[simp]
theorem adjointContinuousLinearMap_pi [∀ i, LieGroup (I i) 1 (G i)] (g : ∀ i, G i) :
    adjointContinuousLinearMap (I := prodModel) g =
      ContinuousLinearMap.piMap fun i ↦ adjointContinuousLinearMap (I := I i) (g i) := by
  ext1 X
  funext i
  have h := (Pi.evalMonoidHom G i).groupLieAlgebraMap_adjointContinuousLinearMap
    (I := I i) (J := prodModel) g X
  rw [MonoidHom.groupLieAlgebraMap_evalMonoidHom, Pi.evalMonoidHom_apply] at h
  -- The product model identifies the tangent space with the product of the tangent spaces.
  exact h

variable [∀ i, LieGroup (I i) (minSmoothness 𝕜 3) (G i)]
variable [∀ i, CompleteSpace (E i)]

attribute [local instance] lieGroupOne in
/-- The adjoint representation of the product acts componentwise. -/
theorem groupLieAlgebraPiEquiv_tangentAd (g : ∀ i, G i) (X : GroupLieAlgebra prodModel (∀ i, G i))
    (i : ι) :
    groupLieAlgebraPiEquiv I G (tangentAd (I := prodModel) g X) i =
      tangentAd (I := I i) (g i) (groupLieAlgebraPiEquiv I G X i) := by
  rw [groupLieAlgebraPiEquiv_apply, groupLieAlgebraPiEquiv_apply, tangentAd_apply,
    tangentAd_apply, adjointContinuousLinearMap_pi, MonoidHom.groupLieAlgebraMap_evalMonoidHom]
  -- The tangent space at one in the product model reduces to the family of model spaces.
  erw [ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_piMap', Pi.map_apply]

end TauCeti.Lie
