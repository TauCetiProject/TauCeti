/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Exponential.Basic
public import TauCeti.Geometry.Lie.ContinuousFunctor
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic
import TauCeti.Geometry.Lie.Exponential.Classification

/-!
# Lie maps and the adjoint action

Let `φ : K → G` be a smooth homomorphism of Lie groups and `g ∈ G`. The homomorphism
`ψ x = g φ(x) g⁻¹` has differential `dψ = Ad g ∘ dφ` at the identity
(`ContMDiffMonoidMorphism.lieMap_eq_Ad_comp_of_apply_eq`, and `ContMDiffMonoidMorphism.lieMap_conj`
for `ContMDiffMonoidMorphism.conj`): both
sides carry the one-parameter subgroup `exp(t X)` of `K` to the one-parameter subgroup
`g exp(t dφ X) g⁻¹ = exp(t Ad g (dφ X))` of `G`, and a one-parameter subgroup determines its
generator. In particular, conjugating a homomorphism by `g` transports the
data read off from its differential, for instance the coroot and root vectors of a rank-one
homomorphism `SU(2) → G`, by `Ad g`.

The Lie map is also natural for the adjoint action of the source: `dφ ∘ Ad k = Ad (φ k) ∘ dφ`
(`ContMDiffMonoidMorphism.lieMap_Ad`, with versions `ContinuousMonoidHom.lieMap_Ad` for continuous
homomorphisms and `ContinuousMulEquiv.lieEquiv_Ad` for isomorphisms).
-/

public section

noncomputable section

open TauCeti.Lie
open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {K : Type*} [TopologicalSpace K] [ChartedSpace H' K] [Group K]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [LieGroup I ∞ G] [LieGroup I' ∞ K]

namespace ContMDiffMonoidMorphism

/-- **The Lie map of a conjugated homomorphism.** If the smooth homomorphisms `φ ψ : K → G`
satisfy `ψ x = g φ(x) g⁻¹` for every `x`, then `dψ = Ad g ∘ dφ`. -/
theorem lieMap_eq_Ad_comp_of_apply_eq (φ ψ : ContMDiffMonoidMorphism I' I ∞ K G) (g : G)
    (h : ∀ x, ψ x = g * φ x * g⁻¹) :
    lieMap ψ = (Ad (I := I) g).toLieHom.comp (lieMap φ) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : T2Space K := I'.t2Space_of_lieGroup ∞
  refine LieHom.ext fun X ↦ oneParameterSubgroup_injective (I := I) (G := G) ?_
  ext t
  rw [← ofAdd_toAdd t, oneParameterSubgroup_apply, oneParameterSubgroup_apply, ← map_smul,
    ← map_lieExp, h, map_lieExp, conj_lieExp, LieHom.comp_apply, LieEquiv.coe_toLieHom,
    ← map_smul, ← map_smul]

/-- **The Lie map of a conjugate.** The differential of `φ.conj g : x ↦ g φ(x) g⁻¹` is
`Ad g ∘ dφ`. -/
theorem lieMap_conj (φ : ContMDiffMonoidMorphism I' I ∞ K G) (g : G) :
    lieMap (φ.conj g) = (Ad (I := I) g).toLieHom.comp (lieMap φ) :=
  lieMap_eq_Ad_comp_of_apply_eq φ _ g (φ.conj_apply g)

/-- **Naturality of the adjoint action.** A smooth homomorphism `φ : K → G` intertwines the adjoint
actions: `dφ (Ad k X) = Ad (φ k) (dφ X)`. -/
theorem lieMap_Ad (φ : ContMDiffMonoidMorphism I' I ∞ K G) (k : K)
    (X : LeftInvariantDerivation I' K) :
    lieMap φ (Ad (I := I') k X) = Ad (I := I) (φ k) (lieMap φ X) := by
  refine EquivLike.injective (leftInvariantDerivationLieEquivGroupLieAlgebra
    (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))) ?_
  rw [leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap,
    leftInvariantDerivationLieEquivGroupLieAlgebra_Ad,
    leftInvariantDerivationLieEquivGroupLieAlgebra_Ad,
    leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap, tangentAd_apply]
  have h := φ.toMonoidHom.groupLieAlgebraMap_adjointContinuousLinearMap (I := I) (J := I') k
    (leftInvariantDerivationLieEquivGroupLieAlgebra
      (ContMDiffMul.isInteriorPoint (I := I') (n := ∞) (by simp) (1 : K)) X)
  rw [MonoidHom.groupLieAlgebraMap_apply, MonoidHom.groupLieAlgebraMap_apply] at h
  exact h.trans (tangentAd_apply (I := I) (φ k) _).symm

end ContMDiffMonoidMorphism

/-- **Naturality of the adjoint action** for a continuous homomorphism `f` of Lie groups:
`df (Ad k X) = Ad (f k) (df X)`. -/
@[simp]
theorem ContinuousMonoidHom.lieMap_Ad (f : K →ₜ* G) (k : K) (X : LeftInvariantDerivation I' K) :
    ContinuousMonoidHom.lieMap (I := I') (I' := I) f (Ad (I := I') k X) =
      Ad (I := I) (f k) (ContinuousMonoidHom.lieMap (I := I') (I' := I) f X) := by
  rw [ContinuousMonoidHom.lieMap_def, ContMDiffMonoidMorphism.lieMap_Ad,
    ContinuousMonoidHom.coe_toContMDiffMonoidMorphism]

/-- **Naturality of the adjoint action** for an isomorphism `e` of Lie groups:
`de (Ad k X) = Ad (e k) (de X)`. -/
@[simp]
theorem ContinuousMulEquiv.lieEquiv_Ad (e : K ≃ₜ* G) (k : K) (X : LeftInvariantDerivation I' K) :
    e.lieEquiv I' I (Ad (I := I') k X) = Ad (I := I) (e k) (e.lieEquiv I' I X) := by
  rw [lieEquiv_apply, lieEquiv_apply, ContinuousMonoidHom.lieMap_Ad,
    ContinuousMonoidHom.coe_ofClass]

/-- The differential of conjugation by `g` is the adjoint action of `g`. -/
@[simp]
theorem TauCeti.ContinuousAut.lieEquiv_conj [SeparatelyContinuousMul G] (g : G) :
    (TauCeti.ContinuousAut.conj g).lieEquiv I I = Ad (I := I) g := by
  have := I.t2Space_of_lieGroup (G := G) ∞
  refine LieEquiv.ext fun X ↦ ?_
  rw [ContinuousMulEquiv.lieEquiv_apply]
  exact ContinuousMonoidHom.lieMap_apply_eq_of_lieExp _
    (Ad (I := I) g).toLinearEquiv.toLinearMap (fun Y ↦ by simp) X
