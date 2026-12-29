/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.LevelTransport
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree
import TauCeti.LinearAlgebra.Dual.Basis
import TauCeti.Topology.Maps.Proper.Basic

/-!
# Equivariant transport of the levels of a moment map

Let a compact Lie group `G` act smoothly on a σ-compact boundaryless manifold `M` with a
`G`-invariant moment map `μ : M → 𝔤*` for the fundamental vector fields of a two-form `σ`, which is
proper when read in the continuous dual `𝔤*`. Let the segment `[c₀, c₁]` of `𝔤*` lie in an open set
of values over which every point is a regular point of `μ`, such as a chamber of regular values.
This file reads the equivariant transport of levels along a segment of regular values
(`TauCeti.Manifold.exists_equivariant_diffeomorph_levels`) for the moment map: the levels
`L₀ = μ⁻¹(c₀)` and `L₁ = μ⁻¹(c₁)` are equivariantly diffeomorphic, by a diffeomorphism `e` joined to
the inclusion of `L₀` by a smooth equivariant homotopy `Φ : L₀ × [0, 1] → M` along which `μ` moves
linearly in `𝔤*`, `μ (Φ (z, t)) = c₀ + t (c₁ - c₀)`. This is the level homotopy of the
Duistermaat–Heckman variation, both for free reduction
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_deRhamCohomology_map_eq_add_of_isConnectionForm`) and
for locally free reduction
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_mpullback_eq_add_mapCoeff_mextDerivₗ_add_mextDerivₗ`).
The action on the levels need not be free.

The moment map is read in the continuous dual `StrongDual ℝ E` of the Lie algebra, where
properness and regularity make sense, through `LinearMap.toContinuousLinearMap`. Neither
nondegeneracy of `σ` nor compactness of `M` is used, and the levels may carry any manifold
structures for which their inclusions are smooth embeddings, such as the regular-level atlases
`TauCeti.SmoothTwoForm.IsMomentMap.levelChartedSpace`.

## Main results

* `Module.Basis.compactSpace_of_isInducing_of_range_eq`: a level of a map to a dual that is proper
  when read in a basis is compact.
* `TauCeti.compactSpace_level_of_isProperMap`: the levels of a moment map that is proper in `𝔤*`
  are compact.
* `TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_diffeomorph_levels`: the levels over the
  ends of a segment of regular values are equivariantly diffeomorphic, by a diffeomorphism joined to
  the inclusion by a homotopy along which `μ` moves linearly in `𝔤*`.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

/-- **A level of a proper map to a dual is compact.** Let `μ : X → V*` be proper when read in a
basis of `V`, and let an inducing map `i : Z → X` present the level `μ⁻¹(c)`. Then `Z` is
compact. -/
theorem Module.Basis.compactSpace_of_isInducing_of_range_eq {κ R V X Z : Type*} [CommSemiring R]
    [TopologicalSpace R] [AddCommMonoid V] [Module R V] [TopologicalSpace X] [TopologicalSpace Z]
    (b : Module.Basis κ R V) {μ : X → Module.Dual R V} (hμ : IsProperMap fun x j ↦ μ x (b j))
    {i : Z → X} (hi : Topology.IsInducing i) {c : Module.Dual R V} (hiμ : range i = μ ⁻¹' {c}) :
    CompactSpace Z :=
  hμ.compactSpace_of_isInducing_of_range_eq hi
    (hiμ.trans (b.preimage_singleton_eq_preimage_apply μ c))

namespace TauCeti

section Level

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {M : Type*} [TopologicalSpace M] {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **A level of a proper moment map is compact.** If the moment map `μ`, read in the continuous
dual `𝔤*`, is proper, then every level `μ⁻¹(c)` is a compact space. -/
theorem compactSpace_level_of_isProperMap
    (hμp : IsProperMap fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E))
    (c : Module.Dual ℝ (GroupLieAlgebra I G)) : CompactSpace {x : M // μ x = c} :=
  hμp.compactSpace_of_isInducing_of_range_eq Topology.IsEmbedding.subtypeVal.isInducing
    (y := (LinearMap.toContinuousLinearMap c : StrongDual ℝ E)) <| by
      rw [Subtype.range_coe_subtype]
      ext x
      exact Iff.symm LinearMap.toContinuousLinearMap.injective.eq_iff

end Level

namespace SmoothTwoForm

namespace IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] [T2Space G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M]
  [BoundarylessManifold J M] [SigmaCompactSpace M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {U : Set (StrongDual ℝ E)} {c₀ c₁ : Module.Dual ℝ (GroupLieAlgebra I G)}
  [ChartedSpace H' {x : M // μ x = c₀}] [MulAction G {x : M // μ x = c₀}]
  [ChartedSpace H' {x : M // μ x = c₁}] [MulAction G {x : M // μ x = c₁}]

/-- **Equivariant transport of the levels of a moment map.** Let a compact Lie group `G` act
smoothly on a σ-compact boundaryless manifold `M`, with a `G`-invariant moment map `μ` for the
fundamental vector fields of a two-form `σ` which is proper when read in the continuous dual `𝔤*`.
Let the segment `[c₀, c₁]` lie in an open set `U` of values over which every point is a regular
point of `μ`, and let the levels `L_i = μ⁻¹(c_i)` carry manifold structures for which their
inclusions are equivariant smooth embeddings. Then there are a `G`-equivariant diffeomorphism
`e : L₀ ≃ L₁` and a smooth `G`-equivariant homotopy `Φ : L₀ × [0, 1] → M` from the inclusion of
`L₀` to the inclusion of `L₁` composed with `e`, along which `μ` moves linearly in `𝔤*`:
`μ (Φ (z, t)) = c₀ + t (c₁ - c₀)`. The action on the levels need not be free. -/
theorem exists_equivariant_diffeomorph_levels
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
    (hμG : ∀ (g : G) x, μ (g • x) = μ x)
    (hμp : IsProperMap fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E))
    (hU : IsOpen U)
    (hreg : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U →
      IsRegularPoint J 𝓘(ℝ, StrongDual ℝ E)
        (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) x)
    (hseg : segment ℝ (LinearMap.toContinuousLinearMap c₀ : StrongDual ℝ E)
      (LinearMap.toContinuousLinearMap c₁) ⊆ U)
    (h₀ : Manifold.IsSmoothEmbedding I' J ∞ (Subtype.val : {x : M // μ x = c₀} → M))
    (h₁ : Manifold.IsSmoothEmbedding I' J ∞ (Subtype.val : {x : M // μ x = c₁} → M))
    (hG₀ : ∀ (g : G) (z : {x : M // μ x = c₀}),
      ((g • z : {x : M // μ x = c₀}) : M) = g • (z : M))
    (hG₁ : ∀ (g : G) (z : {x : M // μ x = c₁}),
      ((g • z : {x : M // μ x = c₁}) : M) = g • (z : M)) :
    ∃ (e : {x : M // μ x = c₀} ≃ₘ⟮I', I'⟯ {x : M // μ x = c₁})
      (Φ : {x : M // μ x = c₀} × Icc (0 : ℝ) 1 → M), ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ ∧
      (∀ z, Φ (z, 0) = z) ∧ (∀ z, Φ (z, 1) = e z) ∧
      (∀ z t, μ (Φ (z, t)) = c₀ + (t : ℝ) • (c₁ - c₀)) ∧
      (∀ (g : G) z t, Φ (g • z, t) = g • Φ (z, t)) ∧ ∀ (g : G) z, e (g • z) = g • e z := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  -- Read `μ` in the normed space `StrongDual ℝ E`, which `LinearMap.toContinuousLinearMap`
  -- identifies with `𝔤*`.
  have hlevel (c : Module.Dual ℝ (GroupLieAlgebra I G)) (x : M) :
      μ x = c ↔ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) =
        LinearMap.toContinuousLinearMap c :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).injective.eq_iff.symm
  obtain ⟨e, Φ, hΦ, hΦ0, hΦ1, hΦμ, hΦG, he⟩ :=
    Manifold.exists_equivariant_diffeomorph_levels
      (μ := fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) I G
      (p₀ := fun x ↦ μ x = c₀) (p₁ := fun x ↦ μ x = c₁) h.contMDiff_toContinuousLinearMap hμp
      (fun g x ↦ by simp only [hμG]) hU hreg hseg (hlevel c₀) (hlevel c₁) h₀ h₁ hG₀ hG₁
  -- Along `Φ` the moment map moves linearly in `𝔤*`, since it does so in `StrongDual ℝ E`. The
  -- domain `E →ₗ[ℝ] ℝ` of `LinearMap.toContinuousLinearMap` agrees with `𝔤*` only after unfolding
  -- the type synonym `TangentSpace` behind `GroupLieAlgebra`, so `simp`/`rw` with `map_add` cannot
  -- match the operations of `𝔤*`; the linearity steps are applied by unification instead.
  refine ⟨e, Φ, hΦ, hΦ0, hΦ1, fun z t ↦ ?_, hΦG, he⟩
  exact (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).injective <|
    (hΦμ z t).trans <| ((LinearEquiv.map_add _ _ _).trans <| congrArg _ <|
      (LinearEquiv.map_smul _ _ _).trans <| congrArg _ <| map_sub _ _ _).symm

end IsMomentMap

end SmoothTwoForm

end TauCeti
