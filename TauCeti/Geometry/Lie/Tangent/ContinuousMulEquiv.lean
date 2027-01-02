/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.AutomaticSmoothness
public import TauCeti.Geometry.Lie.Functor
import TauCeti.Topology.Algebra.ContinuousMulEquiv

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
  differential of `e` at the identity (`ContinuousMulEquiv.groupLieAlgebraLieEquiv_apply`, and
  `ContinuousMulEquiv.toLinearMap_groupLieAlgebraLieEquiv` for `e` as a smooth homomorphism). It is
  functorial in `e` (`ContinuousMulEquiv.groupLieAlgebraLieEquiv_refl`,
  `ContinuousMulEquiv.groupLieAlgebraLieEquiv_symm`,
  `ContinuousMulEquiv.groupLieAlgebraLieEquiv_trans`).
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
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {G'' : Type*} [TopologicalSpace G''] [ChartedSpace H'' G''] [Group G''] [LieGroup I'' ∞ G'']

variable (I I') in
/-- **The isomorphism of Lie algebras of a topological group isomorphism** between
finite-dimensional real Lie groups: its differential at the identity. Applied to the identity of one
topological group, it compares the Lie algebras of two Lie group structures on it. -/
def groupLieAlgebraLieEquiv (e : G ≃ₜ* G') : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ GroupLieAlgebra I' G' :=
  let φ := (ContinuousMonoidHom.ofClass e).toContMDiffMonoidMorphism I I'
  have hφ : IsLocalDiffeomorphAt I I' ∞ φ 1 := by
    have h := (e.toDiffeomorph I I').isLocalDiffeomorph 1
    rw [coe_toDiffeomorph] at h
    rw [ContinuousMonoidHom.coe_toContMDiffMonoidMorphism, ContinuousMonoidHom.coe_ofClass]
    exact h
  { φ.toMonoidHom.groupLieAlgebraEquivOfIsLocalDiffeomorphAt hφ (by simp) with
    map_lie' := φ.groupLieAlgebraEquivOfIsLocalDiffeomorphAt_lie hφ (by simp) _ _ }

/-- The isomorphism of Lie algebras induced by `e` is, as a linear map, the differential at the
identity of `e` as a smooth homomorphism. -/
theorem toLinearMap_groupLieAlgebraLieEquiv (e : G ≃ₜ* G') :
    ((e.groupLieAlgebraLieEquiv I I' : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ GroupLieAlgebra I' G') :
      GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I' G') =
      (((ContinuousMonoidHom.ofClass e).toContMDiffMonoidMorphism
        I I').toMonoidHom.groupLieAlgebraMap I I').toLinearMap :=
  LinearMap.ext fun ξ ↦
    DFunLike.congr_fun (MonoidHom.coe_groupLieAlgebraEquivOfIsLocalDiffeomorphAt _ _ _) ξ

@[simp]
theorem groupLieAlgebraLieEquiv_apply (e : G ≃ₜ* G') (ξ : GroupLieAlgebra I G) :
    e.groupLieAlgebraLieEquiv I I' ξ = (e : G →* G').groupLieAlgebraMap I I' ξ := by
  have h : (((ContinuousMonoidHom.ofClass e).toContMDiffMonoidMorphism I I' :
      ContMDiffMonoidMorphism I I' ∞ G G').toMonoidHom) = (e : G →* G') :=
    MonoidHom.ext fun _ ↦ by simp
  rw [← h]
  exact DFunLike.congr_fun e.toLinearMap_groupLieAlgebraLieEquiv ξ

/-- The identity of a Lie group induces the identity of its Lie algebra. -/
@[simp]
theorem groupLieAlgebraLieEquiv_refl :
    (ContinuousMulEquiv.refl G).groupLieAlgebraLieEquiv I I = LieEquiv.refl := by
  ext ξ
  rw [groupLieAlgebraLieEquiv_apply, LieEquiv.refl_apply, toMonoidHom_refl,
    MonoidHom.groupLieAlgebraMap_id, ContinuousLinearMap.id_apply]

/-- The homomorphism underlying an isomorphism of topological groups is differentiable at the
identity, by automatic smoothness. -/
private theorem mdifferentiableAt_toMonoidHom (e : G ≃ₜ* G') :
    MDifferentiableAt I I' (e : G →* G') 1 := by
  rw [MonoidHom.coe_ofClass]
  exact (TauCeti.Lie.contMDiff_of_continuous_monoidHom e e.continuous 1).mdifferentiableAt
    (by simp)

/-- The isomorphism of Lie algebras induced by a composition is the composition of the induced
isomorphisms. -/
theorem groupLieAlgebraLieEquiv_trans (e : G ≃ₜ* G') (e' : G' ≃ₜ* G'') :
    (e.trans e').groupLieAlgebraLieEquiv I I'' =
      (e.groupLieAlgebraLieEquiv I I').trans (e'.groupLieAlgebraLieEquiv I' I'') := by
  have h : (e.trans e' : G →* G'') = (e' : G' →* G'').comp (e : G →* G') :=
    MonoidHom.ext fun _ ↦ by simp
  ext ξ
  rw [LieEquiv.trans_apply, groupLieAlgebraLieEquiv_apply, groupLieAlgebraLieEquiv_apply,
    groupLieAlgebraLieEquiv_apply, h, MonoidHom.groupLieAlgebraMap_comp (J := I') _ _
      e'.mdifferentiableAt_toMonoidHom e.mdifferentiableAt_toMonoidHom,
    ContinuousLinearMap.comp_apply]

/-- The inverse of the isomorphism of Lie algebras induced by `e` is induced by `e⁻¹`. -/
@[simp]
theorem groupLieAlgebraLieEquiv_symm (e : G ≃ₜ* G') :
    (e.groupLieAlgebraLieEquiv I I').symm = e.symm.groupLieAlgebraLieEquiv I' I := by
  ext ξ
  rw [LieEquiv.symm_apply_eq, ← LieEquiv.trans_apply, ← groupLieAlgebraLieEquiv_trans,
    symm_trans_self, groupLieAlgebraLieEquiv_refl, LieEquiv.refl_apply]

end ContinuousMulEquiv

