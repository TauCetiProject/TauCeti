/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Basic

/-!
# The adjoint action of a product of Lie groups

The tangent Lie algebra of a product `G × K` at the identity is the product `𝔤 × 𝔨` of those of
`G` and `K`, with the differentials of the projections as the linear projections
(`MonoidHom.groupLieAlgebraMap_fst`, `MonoidHom.groupLieAlgebraMap_snd`). The adjoint action of
`(g, k)` on it is componentwise, `Ad_{(g, k)} (ξ, η) = (Ad_g ξ, Ad_k η)`
(`TauCeti.Lie.adjointContinuousLinearMap_prod`): the projections are homomorphisms, so they
intertwine the adjoint actions (`MonoidHom.groupLieAlgebraMap_adjointContinuousLinearMap`).

## Main results

* `TauCeti.Lie.adjointContinuousLinearMap_prod`: the adjoint action of a product of Lie groups is
  the product of the adjoint actions.
-/

public section

noncomputable section

open scoped Manifold

namespace TauCeti.Lie

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {HK : Type*} [TopologicalSpace HK] {J : ModelWithCorners 𝕜 F HK}
  {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] [Group K] [LieGroup J 1 K]

/-- **The adjoint action of a product is componentwise**: on the Lie algebra `𝔤 × 𝔨` of `G × K`,
`Ad_{(g, k)} = Ad_g × Ad_k`. -/
@[simp]
theorem adjointContinuousLinearMap_prod (g : G × K) :
    adjointContinuousLinearMap (I := I.prod J) g =
      (adjointContinuousLinearMap (I := I) g.1).prodMap
        (adjointContinuousLinearMap (I := J) g.2) := by
  ext1 ζ
  -- The two components of `Ad_{(g, k)} ζ` are its images under the differentials of the
  -- projections, which intertwine the adjoint actions.
  have h₁ := (MonoidHom.fst G K).groupLieAlgebraMap_adjointContinuousLinearMap (I := I)
    (J := I.prod J) g ζ
  have h₂ := (MonoidHom.snd G K).groupLieAlgebraMap_adjointContinuousLinearMap (I := J)
    (J := I.prod J) g ζ
  rw [MonoidHom.groupLieAlgebraMap_fst, MonoidHom.coe_fst] at h₁
  rw [MonoidHom.groupLieAlgebraMap_snd, MonoidHom.coe_snd] at h₂
  -- `GroupLieAlgebra (I.prod J) (G × K)` is `GroupLieAlgebra I G × GroupLieAlgebra J K` by
  -- definition, so `ContinuousLinearMap.fst` and `snd` applied to `ζ` are `ζ.1` and `ζ.2`, and
  -- `prodMap` acts componentwise, all definitionally. Mathlib's `coe_fst'` and `coe_prodMap'`
  -- cannot be rewritten here: they are stated for the product type, not `GroupLieAlgebra`.
  exact Prod.ext h₁ h₂

end TauCeti.Lie
