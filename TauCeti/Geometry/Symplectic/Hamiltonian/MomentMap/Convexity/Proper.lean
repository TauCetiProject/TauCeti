/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.NormalForm.Torus
import TauCeti.Geometry.Lie.Subgroup.Stabilizer

/-!
# Convexity of moment maps of proper torus actions

Let a commutative Lie group `G`, such as a torus, act smoothly and properly on a finite-dimensional
Hausdorff symplectic manifold `(M, σ)` without boundary, preserving `σ`, with equivariant moment
map `μ : M → 𝔤*`. Neither `G` nor `M` need be compact. This file proves the convexity theorem for
such actions, for equivariant moment maps that are proper into a convex open set, together with the
connectedness of the fibres of `μ`.

Every point `x` of `M` lies in a convexity chart of `μ`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_isConvexChart_of_properSMul`). The stabilizer
`G_x` is closed, so it is an embedded Lie subgroup of `G` whose Lie algebra is the isotropy algebra
`𝔤_x`, and since the adjoint action of `G` is trivial, any complement of `𝔤_x` in `𝔤` is invariant.
With these, the local model of `μ` in weight coordinates near the orbit of `x`
(`TauCeti.CotangentBundle.exists_openPartialHomeomorph_characterRotationAction_of_isMulCommutative`)
gives the convexity chart. By the local-to-global principle
(`TauCeti.IsProperMap.convex_range_of_codRestrict_of_isConvexChart`), a moment map proper into a
convex open set then has convex image and connected fibres on a preconnected `M`. For equivariant
moment maps, these extend
`TauCeti.SmoothTwoForm.IsMomentMap.convex_range_toContinuousLinearMap_of_codRestrict` from compact
groups to proper actions; that theorem needs only a moment map, not an equivariant one.

## Main results

The following declarations are in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* `exists_isConvexChart_of_properSMul`: every point lies in a convexity chart of an equivariant
  moment map of a proper action of a commutative Lie group.
* `convex_range_toContinuousLinearMap_of_codRestrict_of_properSMul`,
  `isPreconnected_preimage_singleton_toContinuousLinearMap_of_codRestrict_of_properSMul`: such a
  moment map, proper into a convex open set, has convex image and connected fibres.

## References

* J. Hilgert, K.-H. Neeb and W. Plank, *Symplectic convexity theorems and coadjoint orbits*,
  Compositio Math. 94 (1994), 129–180, Theorem 3.10 (the local-to-global principle).
-/

public section

noncomputable section

open Filter Set Function MulAction Module
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothTwoForm.IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M] [ProperSMul G M]
  {μ : M → Dual ℝ (GroupLieAlgebra I G)} {σ : SmoothTwoForm IM M}

/-- **Convexity charts of moment maps of proper torus actions.** Let a commutative Lie group `G`,
such as a torus, act smoothly and properly on a finite-dimensional Hausdorff symplectic manifold
`(M, σ)` without boundary, preserving `σ`, with equivariant moment map `μ`. Then every point of `M`
lies in a convexity chart of `μ`, read in the continuous dual `𝔤*`. Neither `G` nor `M` need be
compact. The chart comes from
`TauCeti.CotangentBundle.exists_openPartialHomeomorph_characterRotationAction_of_isMulCommutative`,
with no hypothesis left on the stabilizer or on the splitting of `𝔤`. -/
theorem exists_isConvexChart_of_properSMul (hμ : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsSymplectic)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) (x : M) :
    ∃ U, x ∈ U ∧
      IsConvexChart (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) U := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  -- The stabilizer `K = G_x` is a closed, hence embedded, Lie subgroup of `G`.
  have hK : IsClosed ((stabilizer G x : Subgroup G) : Set G) :=
    isClosed_stabilizer (continuous_id.smul continuous_const)
  set d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hK
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have : ContMDiffSMul I I ∞ G G := ⟨contMDiff_mul I ∞⟩
  have := d.contMDiffSMul (I'' := I) (M := G)
  -- A complement of the isotropy algebra, invariant since the adjoint action of `G` is trivial.
  obtain ⟨S, hS⟩ :=
    Submodule.exists_isCompl ((InfinitesimalAction.fundamental I G IM M).isotropy x).toSubmodule
  let 𝔪 : Subrepresentation ((Lie.adjointRepresentation ℝ I G).comp (stabilizer G x).subtype) :=
    ⟨S, fun k v hv ↦ by
      rwa [MonoidHom.comp_apply, Lie.adjointRepresentation_apply,
        Lie.adjointContinuousLinearMap_eq_id,
        ContinuousLinearMap.id_apply]⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, hU, _⟩ :=
    CotangentBundle.exists_openPartialHomeomorph_characterRotationAction_of_isMulCommutative
      (𝔪 := 𝔪) hS d.injective_groupLieAlgebraMap_subtype
      (Lie.range_groupLieAlgebraMap_subtype_stabilizer d) hσ.isNondegenerate hσG hμ hσ.isClosed
  exact hU

variable [PreconnectedSpace M] {W : Set (StrongDual ℝ E)}

/-- **Convexity of moment maps of proper torus actions, proper into a convex open set.** Let a
commutative Lie group `G`, such as a torus, act smoothly and properly on a preconnected Hausdorff
symplectic manifold `(M, σ)` without boundary, preserving `σ`, with equivariant moment map `μ`. If
`μ`, read in the continuous dual `𝔤*`, takes values in a convex open set `W` and is proper as a map
to `W`, then its image is convex. Neither `G` nor `M` need be compact. -/
theorem convex_range_toContinuousLinearMap_of_codRestrict_of_properSMul
    (hμ : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hW : IsOpen W) (hWc : Convex ℝ W)
    {hμW : ∀ y, (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) ∈ W}
    (hμp : IsProperMap (W.codRestrict
      (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) hμW)) :
    Convex ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) :=
  hμp.convex_range_of_codRestrict_of_isConvexChart hW hWc
    (hμ.exists_isConvexChart_of_properSMul hσ hσG)

/-- **Connectedness of the fibres of moment maps of proper torus actions, proper into a convex open
set.** Let a commutative Lie group `G`, such as a torus, act smoothly and properly on a preconnected
Hausdorff symplectic manifold `(M, σ)` without boundary, preserving `σ`, with equivariant moment map
`μ`. If `μ`, read in the continuous dual `𝔤*`, takes values in a convex open set `W` and is proper
as a map to `W`, then every fibre of `μ` is preconnected, so connected when nonempty. -/
theorem isPreconnected_preimage_singleton_toContinuousLinearMap_of_codRestrict_of_properSMul
    (hμ : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hW : IsOpen W) (hWc : Convex ℝ W)
    {hμW : ∀ y, (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) ∈ W}
    (hμp : IsProperMap (W.codRestrict
      (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) hμW))
    (ν : StrongDual ℝ E) :
    IsPreconnected ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' {ν}) :=
  hμp.isPreconnected_preimage_singleton_of_codRestrict_of_isConvexChart hW hWc
    (hμ.exists_isConvexChart_of_properSMul hσ hσG) ν

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
