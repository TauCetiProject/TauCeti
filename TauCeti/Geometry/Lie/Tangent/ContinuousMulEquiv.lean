/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.AutomaticSmoothness
public import TauCeti.Geometry.Lie.Functor

/-!
# The tangent Lie algebra of an isomorphism of topological groups

An isomorphism `e : G ≃ₜ* G'` of topological groups between finite-dimensional real Lie groups is a
diffeomorphism, by automatic smoothness. So its differential at the identity is an isomorphism
`Lie(G) ≃ₗ⁅ℝ⁆ Lie(G')` of the tangent Lie algebras. This is the counterpart, on the tangent space at
the identity, of `ContinuousMulEquiv.lieEquiv`, which is about left-invariant derivations.

In particular, the identity of a topological group compares the Lie algebras of two smooth
structures on it, with different model spaces: a statement about the Lie algebra of a classical
group which is proved for its standard smooth structure holds for every other one, for instance for
one whose model space carries an `Ad`-invariant inner product.

## Main definitions

* `ContinuousMulEquiv.groupLieAlgebraLieEquiv`: the isomorphism `Lie(G) ≃ₗ⁅ℝ⁆ Lie(G')`, which is the
  differential of `e` at the identity (`ContinuousMulEquiv.groupLieAlgebraLieEquiv_apply`).
-/

public section

noncomputable section

open Manifold
open scoped ContDiff

namespace ContinuousMulEquiv

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']

variable (I I') in
/-- **The isomorphism of Lie algebras of a topological group isomorphism** between
finite-dimensional real Lie groups: its differential at the identity. Applied to the identity of one
topological group, it compares the Lie algebras of two Lie group structures on it. -/
def groupLieAlgebraLieEquiv (e : G ≃ₜ* G') : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ GroupLieAlgebra I' G' :=
  let φ := (ContinuousMonoidHom.ofClass e).toContMDiffMonoidMorphism I I'
  have hφ : IsLocalDiffeomorphAt I I' ∞ φ 1 := by
    have h := (e.toDiffeomorph I I').isLocalDiffeomorph 1
    rw [coe_toDiffeomorph] at h
    rw [ContinuousMonoidHom.coe_toContMDiffMonoidMorphism]
    exact h
  { φ.toMonoidHom.groupLieAlgebraEquivOfIsLocalDiffeomorphAt hφ (by simp) with
    map_lie' := φ.groupLieAlgebraEquivOfIsLocalDiffeomorphAt_lie hφ (by simp) _ _ }

@[simp]
theorem groupLieAlgebraLieEquiv_apply (e : G ≃ₜ* G') (ξ : GroupLieAlgebra I G) :
    e.groupLieAlgebraLieEquiv I I' ξ =
      ((e : G ≃* G') : G →* G').groupLieAlgebraMap I I' ξ := by
  have h : (((ContinuousMonoidHom.ofClass e).toContMDiffMonoidMorphism I I' :
      ContMDiffMonoidMorphism I I' ∞ G G').toMonoidHom) = ((e : G ≃* G') : G →* G') :=
    MonoidHom.ext fun g ↦
      congrFun (ContinuousMonoidHom.coe_toContMDiffMonoidMorphism (ContinuousMonoidHom.ofClass e)) g
  rw [← h]
  exact DFunLike.congr_fun (MonoidHom.coe_groupLieAlgebraEquivOfIsLocalDiffeomorphAt _ _ _) ξ

end ContinuousMulEquiv

