/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic

import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Map
import TauCeti.Geometry.Lie.Exponential.Generation
import TauCeti.Geometry.Manifold.GroupAction.InvariantForm
import TauCeti.Geometry.Symplectic.Hamiltonian.CommutingFlow

/-!
# Restricting moment maps to subgroups and along homomorphisms

Let a Lie group `G` act on a manifold `M` with a moment map `μ : M → 𝔤*` for a two-form `σ`, and
let a second Lie group `K` act on `M` through a homomorphism `φ : K →* G` that is differentiable at
the identity: `k • x = φ k • x`. Write `dφ : 𝔨 → 𝔤` for the differential of `φ` at the identity
(`MonoidHom.groupLieAlgebraMap`). Then the composite of `μ` with the dual map `dφ^* : 𝔤* → 𝔨*`,

`x ↦ μ x ∘ dφ`,

is a moment map of the action of `K`. Indeed, the fundamental vector field of `ξ ∈ 𝔨` is that of
`dφ ξ ∈ 𝔤` (`MonoidHom.fundamentalVectorField_groupLieAlgebraMap`), so the component
`⟨μ ∘ dφ, ξ⟩` is the component `⟨μ, dφ ξ⟩`, whose Hamiltonian vector field is `(dφ ξ)_M = ξ_M`.

Coadjoint equivariance is preserved, because `dφ` intertwines the adjoint actions,
`dφ (Ad_k ξ) = Ad_{φ k} (dφ ξ)` (`MonoidHom.groupLieAlgebraMap_adjointContinuousLinearMap`), so
pulling back along `dφ` intertwines the coadjoint actions
(`MonoidHom.coadjointRepresentation_comp_groupLieAlgebraMap`).
More precisely, the defect from equivariance of the restricted map is the restriction of the
defect of `μ`,

`θ_K(k, x) = θ_G(φ k, x) ∘ dφ`

(`TauCeti.momentDefect_comp_groupLieAlgebraMap`), so a coadjoint-equivariant moment map restricts
to a coadjoint-equivariant moment map
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.comp_monoidHom`). The main instance is the
restriction of a Hamiltonian action to a Lie subgroup `L ≤ G`, where `φ` is the inclusion and
`μ ∘ dφ` is `μ` followed by restriction of covectors from `𝔤` to the Lie algebra of `L`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.comp_subtype`). This is the moment map of a normal
subgroup used in reduction in stages, and the moment map of a subtorus of a torus action.

## Main results

* `TauCeti.momentDefect_comp_groupLieAlgebraMap`: the defect of `μ ∘ dφ` is the restriction of
  the defect of `μ`.
* `TauCeti.SmoothTwoForm.IsMomentMap.comp_monoidHom`: `μ ∘ dφ` is a moment map of the action of
  `K` by fundamental vector fields.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.comp_monoidHom`: restriction of a group-level
  moment map along a homomorphism.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.comp_subtype`: restriction of a group-level moment
  map to a Lie subgroup.
* `TauCeti.SmoothTwoForm.isMomentMap_comp_monoidHom_iff`,
  `TauCeti.SmoothTwoForm.isEquivariantMomentMap_comp_monoidHom_iff`: conversely, along a surjective
  homomorphism with surjective differential, `μ` is a (group-level) moment map as soon as
  `μ ∘ dφ` is one.
* `TauCeti.SmoothTwoForm.IsMomentMap.mpullback_smul_of_mem_connectedComponent`: the identity
  component acts by transformations preserving the closed two-form.

## References

* Ana Cannas da Silva, *Lectures on Symplectic Geometry*, §22 (restriction of Hamiltonian actions
  to subgroups).
* Jerrold Marsden and Tudor Ratiu, *Introduction to Mechanics and Symmetry*, second edition,
  §12.3 (momentum maps of subgroup actions).
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

section Defect

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I 1 G]
  {F HK : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace HK]
  {J : ModelWithCorners 𝕜 F HK} {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] [Group K]
  [LieGroup J 1 K]
  {M : Type*} [MulAction G M] [MulAction K M] {μ : M → Module.Dual 𝕜 (GroupLieAlgebra I G)}

/-- **The defect of a restricted map.** If `K` acts through a homomorphism `φ : K →* G`, the defect
from coadjoint equivariance of `x ↦ μ x ∘ dφ` is the defect of `μ` at `φ k`, restricted along
`dφ`. -/
theorem momentDefect_comp_groupLieAlgebraMap {φ : K →* G}
    (hsmul : ∀ (k : K) (x : M), k • x = φ k • x) (k : K) (x : M) :
    momentDefect (fun y ↦ (μ y).comp (φ.groupLieAlgebraMap J I).toLinearMap) k x =
      (momentDefect μ (φ k) x).comp (φ.groupLieAlgebraMap J I).toLinearMap := by
  simp only [momentDefect_def, hsmul, LinearMap.sub_comp,
    φ.coadjointRepresentation_comp_groupLieAlgebraMap]

end Defect

namespace SmoothTwoForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I (minSmoothness ℝ 3) G]
  {F HK : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace HK] {J : ModelWithCorners ℝ F HK}
  {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] [Group K] [LieGroup J (minSmoothness ℝ 3) K]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] [MulAction K M] [ContMDiffSMul J I' ∞ K M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

attribute [local instance] lieGroupOne

/-- **Restriction of a moment map along a homomorphism.** If `K` acts through a homomorphism
`φ : K →* G` that is differentiable at the identity, and `μ` is a moment map of the action of `G`
by fundamental vector fields, then `x ↦ μ x ∘ dφ` is a moment map of the action of `K` by
fundamental vector fields. -/
theorem IsMomentMap.comp_monoidHom
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (φ : K →* G)
    (hφ : MDifferentiableAt J I φ 1) (hsmul : ∀ (k : K) (x : M), k • x = φ k • x) :
    σ.IsMomentMap (InfinitesimalAction.fundamental J K I' M) fun x ↦
      (μ x).comp (φ.groupLieAlgebraMap J I).toLinearMap where
  contMDiff ξ := by
    simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe] using
      h.contMDiff (φ.groupLieAlgebraMap J I ξ)
  isHamiltonianVectorField ξ := by
    have hX := h.isHamiltonianVectorField (φ.groupLieAlgebraMap J I ξ)
    rw [InfinitesimalAction.fundamental_apply,
      φ.fundamentalVectorField_groupLieAlgebraMap hφ hsmul] at hX
    simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      InfinitesimalAction.fundamental_apply] using hX

/-- **Moment maps along a homomorphism with surjective differential.** Let `K` act through a
homomorphism `φ : K →* G` that is differentiable at the identity, with surjective differential
`dφ`. If `x ↦ μ x ∘ dφ` is a moment map of the action of `K` by fundamental vector fields, then `μ`
is a moment map of the action of `G`. -/
theorem IsMomentMap.of_comp_monoidHom (φ : K →* G) (hφ : MDifferentiableAt J I φ 1)
    (hsmul : ∀ (k : K) (x : M), k • x = φ k • x)
    (hdφ : Function.Surjective (φ.groupLieAlgebraMap J I))
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental J K I' M) fun x ↦
      (μ x).comp (φ.groupLieAlgebraMap J I).toLinearMap) :
    σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ where
  contMDiff ξ := by
    obtain ⟨ζ, rfl⟩ := hdφ ξ
    simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe] using h.contMDiff ζ
  isHamiltonianVectorField ξ := by
    obtain ⟨ζ, rfl⟩ := hdφ ξ
    have hX := h.isHamiltonianVectorField ζ
    rw [InfinitesimalAction.fundamental_apply,
      ← φ.fundamentalVectorField_groupLieAlgebraMap hφ hsmul] at hX
    simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      InfinitesimalAction.fundamental_apply] using hX

/-- **Moment maps along a homomorphism with surjective differential.** For an action through a
homomorphism `φ : K →* G` that is differentiable at the identity with surjective differential `dφ`,
the map `μ` is a moment map of the action of `G` exactly when `x ↦ μ x ∘ dφ` is a moment map of the
action of `K`. -/
theorem isMomentMap_comp_monoidHom_iff (φ : K →* G) (hφ : MDifferentiableAt J I φ 1)
    (hsmul : ∀ (k : K) (x : M), k • x = φ k • x)
    (hdφ : Function.Surjective (φ.groupLieAlgebraMap J I)) :
    σ.IsMomentMap (InfinitesimalAction.fundamental J K I' M)
        (fun x ↦ (μ x).comp (φ.groupLieAlgebraMap J I).toLinearMap) ↔
      σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ :=
  ⟨IsMomentMap.of_comp_monoidHom φ hφ hsmul hdφ, fun h ↦ h.comp_monoidHom φ hφ hsmul⟩

namespace IsEquivariantMomentMap

/-- **Restriction of a group-level moment map along a homomorphism.** If `K` acts through a
homomorphism `φ : K →* G` that is differentiable at the identity, `k • x = φ k • x`, and `μ` is a
coadjoint-equivariant moment map of the action of `G`, then `x ↦ μ x ∘ dφ` is a
coadjoint-equivariant moment map of the action of `K`, where `dφ` is the differential of `φ` at the
identity. -/
theorem comp_monoidHom (h : σ.IsEquivariantMomentMap μ) (φ : K →* G)
    (hφ : MDifferentiableAt J I φ 1) (hsmul : ∀ (k : K) (x : M), k • x = φ k • x) :
    σ.IsEquivariantMomentMap fun x ↦
      (μ x).comp (φ.groupLieAlgebraMap J I).toLinearMap := by
  have hμ := (isEquivariantMomentMap_iff_momentDefect_eq_zero.1 h).2
  refine isEquivariantMomentMap_iff_momentDefect_eq_zero.2
    ⟨h.toIsMomentMap.comp_monoidHom φ hφ hsmul, fun k x ↦ ?_⟩
  rw [momentDefect_comp_groupLieAlgebraMap hsmul, hμ, LinearMap.zero_comp]

/-- **Group-level moment maps along a surjective homomorphism.** Let `K` act through a surjective
homomorphism `φ : K →* G` that is differentiable at the identity, with surjective differential
`dφ`. If `x ↦ μ x ∘ dφ` is a coadjoint-equivariant moment map of the action of `K`, then `μ` is a
coadjoint-equivariant moment map of the action of `G`. -/
theorem of_comp_monoidHom (φ : K →* G) (hφ : MDifferentiableAt J I φ 1)
    (hsmul : ∀ (k : K) (x : M), k • x = φ k • x) (hφs : Function.Surjective φ)
    (hdφ : Function.Surjective (φ.groupLieAlgebraMap J I))
    (h : σ.IsEquivariantMomentMap fun x ↦ (μ x).comp (φ.groupLieAlgebraMap J I).toLinearMap) :
    σ.IsEquivariantMomentMap μ := by
  have hμ := (isEquivariantMomentMap_iff_momentDefect_eq_zero.1 h).2
  refine isEquivariantMomentMap_iff_momentDefect_eq_zero.2
    ⟨h.toIsMomentMap.of_comp_monoidHom φ hφ hsmul hdφ, fun g x ↦ ?_⟩
  obtain ⟨k, rfl⟩ := hφs g
  have hk := hμ k x
  rw [momentDefect_comp_groupLieAlgebraMap hsmul, ← LinearMap.zero_comp
    (φ.groupLieAlgebraMap J I).toLinearMap] at hk
  exact (LinearMap.cancel_right hdφ).1 hk

/-- **Restriction of a group-level moment map to a Lie subgroup.** If a subgroup `L` of `G` carries
a Lie group structure for which the inclusion is differentiable at the identity, a
coadjoint-equivariant moment map `μ` of the action of `G` restricts to the coadjoint-equivariant
moment map `x ↦ μ x ∘ dι` of the action of `L`, where `dι` is the differential of the inclusion
`ι : L → G` at the identity. -/
theorem comp_subtype {L : Subgroup G} [ChartedSpace HK L] [LieGroup J (minSmoothness ℝ 3) L]
    [ContMDiffSMul J I' ∞ L M] (h : σ.IsEquivariantMomentMap μ)
    (hL : MDifferentiableAt J I (Subtype.val : L → G) 1) :
    σ.IsEquivariantMomentMap fun x ↦
      (μ x).comp (L.subtype.groupLieAlgebraMap J I).toLinearMap :=
  h.comp_monoidHom L.subtype hL fun _ _ ↦ (Subgroup.smul_def _ _)

end IsEquivariantMomentMap

/-- **Group-level moment maps along a surjective homomorphism.** For an action through a surjective
homomorphism `φ : K →* G` that is differentiable at the identity with surjective differential `dφ`,
the map `μ` is a coadjoint-equivariant moment map of the action of `G` exactly when
`x ↦ μ x ∘ dφ` is one of the action of `K`. -/
theorem isEquivariantMomentMap_comp_monoidHom_iff (φ : K →* G)
    (hφ : MDifferentiableAt J I φ 1) (hsmul : ∀ (k : K) (x : M), k • x = φ k • x)
    (hφs : Function.Surjective φ) (hdφ : Function.Surjective (φ.groupLieAlgebraMap J I)) :
    σ.IsEquivariantMomentMap (fun x ↦ (μ x).comp (φ.groupLieAlgebraMap J I).toLinearMap) ↔
      σ.IsEquivariantMomentMap μ :=
  ⟨IsEquivariantMomentMap.of_comp_monoidHom φ hφ hsmul hφs hdφ,
    fun h ↦ h.comp_monoidHom φ hφ hsmul⟩

end SmoothTwoForm

/-! ### Invariance under the identity component -/

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M}
  {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **The identity component preserves a closed two-form admitting a moment map.** Each
exponential acts by the time-one flow of the Hamiltonian vector field of a moment component,
and the exponentials generate the identity component. Equivariance of the moment map is
unnecessary. -/
theorem SmoothTwoForm.IsMomentMap.mpullback_smul_of_mem_connectedComponent
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsClosed)
    {g : G} (hg : g ∈ connectedComponent (1 : G)) :
    SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let P (a : G) := SmoothForm.mpullback (fun x : M ↦ a • x)
    (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ = σ
  have hexp (X : LeftInvariantDerivation I G) : P (lieExp X) := by
    rw [lieExp_eq_mulInvariantExp]
    generalize leftInvariantDerivationEquivGroupLieAlgebra _ X = Z
    have hc := isCompleteVectorField_fundamentalVectorField (I' := I') (M := M) Z
    have hv := contMDiff_fundamentalVectorField (I' := I') (M := M) (m := 1) (n := ∞) (by simp) Z
    have hflow : globalFlow _ hv hc 1 = fun x : M ↦ mulInvariantExp Z • x := by
      simpa only [one_smul] using funext (globalFlow_fundamentalVectorField Z hv hc 1)
    have hX := h.isHamiltonianVectorField Z
    rw [InfinitesimalAction.fundamental_apply] at hX
    have hpres := hX.mpullback_globalFlow hσ ((h.contMDiff Z).of_le (by simp)) hc hv 1
    rw [hflow] at hpres
    apply Subtype.ext
    rwa [SmoothForm.coe_mpullback]
  have hmul {a b : G} (ha : P a) (hb : P b) : P (a * b) := by
    have he := SmoothForm.mpullback_mpullback (fun x : M ↦ b • x) (fun x : M ↦ a • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) b)
      (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ
    rw [ha, hb] at he
    simpa only [P, Function.comp_def, ← mul_smul] using he.symm
  -- Exponential generation is an equality of subgroups. The carrier of the identity component
  -- subgroup is definitionally the connected component of the identity.
  change g ∈ Subgroup.connectedComponentOfOne G at hg
  rw [← closure_range_lieExp_eq_connectedComponentOfOne (I := I)] at hg
  refine Subgroup.closure_induction_left (p := fun a _ ↦ P a) ?_ ?_ ?_ hg
  · simpa only [lieExp_zero] using hexp 0
  · rintro _ ⟨X, rfl⟩ _ _ hy
    exact hmul (hexp X) hy
  · rintro _ ⟨X, rfl⟩ _ _ hy
    rw [← lieExp_neg]
    exact hmul (hexp (-X)) hy

end TauCeti
