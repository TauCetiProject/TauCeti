/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.LocallyFree.Connection
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Transport

import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree

/-!
# The Duistermaat–Heckman variation for locally free reduction

Let a compact Lie group `G` act smoothly on a σ-compact boundaryless manifold `M`, preserving a
closed two-form `σ`, with a `G`-invariant proper moment map `μ : M → 𝔤*` for the fundamental
vector fields, `ι_{ξ_M} σ = d μ_ξ`. Let the segment `[c₀, c₁]` of `𝔤*` lie in an open set of values
over which every point is a regular point of `μ`, such as a chamber of regular values. Where `σ` is
nondegenerate, a regular point of `μ` is exactly a point with trivial isotropy algebra
(`TauCeti.SmoothTwoForm.IsMomentMap.surjective_mfderiv_toContinuousLinearMap_iff`), so `G` acts
locally freely, but possibly not freely, on the levels `L_i = μ⁻¹(c_i)`. The reduced spaces
`L_i ⧸ G` are then orbifolds, and their forms are the basic forms on the levels: the forms that are
`G`-invariant and vanish on every fundamental vector field.

This file proves the Duistermaat–Heckman variation in this setting, on the levels.

* **Connection forms.** A level `L` of regular values on which `σ` is nondegenerate carries a
  `𝔤`-valued one-form `A` with `A(ξ_L) = -ξ` and `(g • ·)^* A = Ad(g) ∘ A`
  (`exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg`, in the namespace
  `TauCeti.SmoothTwoForm.IsMomentMap`), a connection form for the principal right action
  `z · g = g⁻¹ • z` in the convention `A(ξ^right) = ξ`. It is the connection form of a
  `G`-invariant metric (`Bundle.ContMDiffRiemannianMetric.locallyFreeConnectionForm`).
* **The variation.** The equivariant transport of levels along the segment
  (`TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_diffeomorph_levels`) gives a
  `G`-equivariant diffeomorphism `e : L₀ ≃ L₁`, joined to the inclusion of `L₀` by an equivariant
  homotopy through the levels. If `c₁ - c₀` is fixed by the coadjoint action, as for every value
  of a torus, then for every such `A` on `L₀`

  `e^* (ι₁^* σ) = ι₀^* σ + ⟨c₁ - c₀, d A⟩ + d β`

  for a basic one-form `β` on `L₀`
  (`TauCeti.SmoothTwoForm.IsMomentMap.exists_mpullback_eq_add_mapCoeff_mextDerivₗ_add_mextDerivₗ`).

The forms `e^* (ι₁^* σ)`, `ι₀^* σ` and `⟨c₁ - c₀, d A⟩` are basic too, since `μ` is constant on the
levels and `c₁ - c₀` is coadjoint-fixed, so this is the variation
`[ω_{c₁}] = [ω_{c₀}] + ⟨c₁ - c₀, [F_A]⟩` of the reduced classes in the cohomology of basic forms on
`L₀`, transported by `e`. For a torus `F_A = d A` is the curvature of `A`. When `G` acts freely the
basic forms are the pullbacks of the forms on the reduced space, and this is the variation of
`TauCeti.SmoothTwoForm.IsMomentMap.exists_deRhamCohomology_map_eq_add_of_isConnectionForm`. The
sign is that of the conventions `ι_{ξ_M} σ = d μ_ξ` and `A(ξ_L) = -ξ`. Neither compactness of `M`
nor nondegeneracy of `σ` is used for the variation; nondegeneracy only enters the existence of
`A`.

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`.

* `exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg`: a level of regular
  values on which `σ` is nondegenerate carries a connection form for the locally free action.
* `exists_mpullback_eq_add_mapCoeff_mextDerivₗ_add_mextDerivₗ`: the Duistermaat–Heckman variation
  `e^* (ι₁^* σ) = ι₀^* σ + ⟨c₁ - c₀, d A⟩ + d β` on the levels, with `β` basic.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Inventiones Mathematicae 69 (1982), 259–268.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.3 (Proposition 30.7 and Theorem 30.8).
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

namespace IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **Regular levels carry connection forms.** Let a compact Lie group `G` act smoothly on a
σ-compact Hausdorff manifold `M` with moment map `μ` for a two-form `σ`, and let the level
`L = μ⁻¹(c)` carry a manifold structure for which its inclusion is an equivariant smooth embedding.
If every point of `L` is a regular point of `μ` at which `σ` is nondegenerate, then `G` acts on `L`
with trivial isotropy algebras, and `L` carries a `𝔤`-valued one-form `A` with
`(g • ·)^* A = Ad(g) ∘ A` for every `g ∈ G` and `A(ξ_L) = -ξ` for every `ξ ∈ 𝔤`. -/
theorem exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
    {c : Module.Dual ℝ (GroupLieAlgebra I G)} [ChartedSpace H' {x : M // μ x = c}]
    [IsManifold I' ∞ {x : M // μ x = c}] [MulAction G {x : M // μ x = c}]
    [ContMDiffSMul I I' ∞ G {x : M // μ x = c}]
    (hL : Manifold.IsSmoothEmbedding I' J ∞ (Subtype.val : {x : M // μ x = c} → M))
    (hG : ∀ (g : G) (z : {x : M // μ x = c}), ((g • z : {x : M // μ x = c}) : M) = g • (z : M))
    (hreg : ∀ z : {x : M // μ x = c}, IsRegularPoint J 𝓘(ℝ, StrongDual ℝ E)
      (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) z)
    (hσ : ∀ z : {x : M // μ x = c}, (σ.bilinFormAt z).Nondegenerate) :
    ∃ A : SmoothForm I' {x : M // μ x = c} E 1,
      (∀ g : G, SmoothForm.mpullback (fun z : {x : M // μ x = c} ↦ g • z)
          (ContMDiffSMul.contMDiff_const_smul (I := I) g) A =
        SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) g) A) ∧
      ∀ (z : {x : M // μ x = c}) (ξ : GroupLieAlgebra I G),
        A.val z ![fundamentalVectorField I' ξ z] = -ξ := by
  -- The level is closed, hence σ-compact.
  have hclosed : IsClosed {x : M | μ x = c} := by
    have hset : {x : M | μ x = c} = {x | (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) =
        LinearMap.toContinuousLinearMap c} := Set.ext fun x ↦
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).injective.eq_iff.symm
    rw [hset]
    exact isClosed_eq h.contMDiff_toContinuousLinearMap.continuous continuous_const
  have : SigmaCompactSpace {x : M // μ x = c} := hclosed.sigmaCompactSpace
  -- The isotropy algebras of the level lie in those of `M`, which vanish at regular points.
  refine TauCeti.exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg
    fun z ↦ eq_bot_iff.2 ?_
  rw [← (h.surjective_mfderiv_toContinuousLinearMap_iff (hσ z)).1 (isRegularPoint_iff.1 (hreg z))]
  exact isotropy_fundamental_le_of_map_smul
    (hL.contMDiff.mdifferentiableAt (by simp)) fun g ↦ hG g z

variable [T2Space G] [BoundarylessManifold J M] {U : Set (StrongDual ℝ E)}
  {c₀ c₁ : Module.Dual ℝ (GroupLieAlgebra I G)}
  [ChartedSpace H' {x : M // μ x = c₀}] [IsManifold I' ∞ {x : M // μ x = c₀}]
  [MulAction G {x : M // μ x = c₀}] [ContMDiffSMul I I' ∞ G {x : M // μ x = c₀}]
  [ChartedSpace H' {x : M // μ x = c₁}] [IsManifold I' ∞ {x : M // μ x = c₁}]
  [MulAction G {x : M // μ x = c₁}]

omit [FiniteDimensional ℝ E'] in
/-- **The Duistermaat–Heckman variation for locally free reduction.** Let a compact Lie group `G`
act smoothly on a σ-compact boundaryless manifold `M`, preserving a closed two-form `σ`, with a
`G`-invariant moment map `μ` for the fundamental vector fields which is proper when read in the
continuous dual `𝔤*`. Let the segment `[c₀, c₁]` lie in an open set `U` of values over which every
point is a regular point of `μ`, and let the levels `L_i = μ⁻¹(c_i)` carry manifold structures
for which their inclusions `ι_i` are equivariant smooth embeddings. The action on the levels need
not be free.

Then there is a `G`-equivariant diffeomorphism `e : L₀ ≃ L₁`, joined to the inclusion of `L₀` by a
smooth equivariant homotopy `Φ : L₀ × [0, 1] → M` through the levels,
`μ (Φ (z, t)) = c₀ + t (c₁ - c₀)`, with the following property. If `c₁ - c₀` is fixed by the
coadjoint action, as for every value of a torus, then for every `𝔤`-valued one-form `A` on `L₀`
with `(g • ·)^* A = Ad(g) ∘ A` and `A(ξ_{L₀}) = -ξ`,

`e^* (ι₁^* σ) = ι₀^* σ + ⟨c₁ - c₀, d A⟩ + d β`

for a basic one-form `β` on `L₀`: one that is `G`-invariant and vanishes on every fundamental
vector field. -/
theorem exists_mpullback_eq_add_mapCoeff_mextDerivₗ_add_mextDerivₗ
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ) (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) g) σ = σ)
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
      ((g • z : {x : M // μ x = c₁}) : M) = g • (z : M))
    (hc : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (c₁ - c₀) = c₁ - c₀) :
    ∃ (e : {x : M // μ x = c₀} ≃ₘ⟮I', I'⟯ {x : M // μ x = c₁})
      (_ : ∀ (g : G) z, e (g • z) = g • e z),
      (∃ Φ : {x : M // μ x = c₀} × Icc (0 : ℝ) 1 → M, ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ ∧
        (∀ z, Φ (z, 0) = z) ∧ (∀ z, Φ (z, 1) = e z) ∧
        (∀ z t, μ (Φ (z, t)) = c₀ + (t : ℝ) • (c₁ - c₀)) ∧
        ∀ (g : G) z t, Φ (g • z, t) = g • Φ (z, t)) ∧
      ∀ A : SmoothForm I' {x : M // μ x = c₀} E 1,
        (∀ g : G, SmoothForm.mpullback (fun z : {x : M // μ x = c₀} ↦ g • z)
            (ContMDiffSMul.contMDiff_const_smul (I := I) g) A =
          SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) g) A) →
        (∀ (z : {x : M // μ x = c₀}) (ξ : GroupLieAlgebra I G),
          A.val z ![fundamentalVectorField I' ξ z] = -ξ) →
        ∃ β : SmoothForm I' {x : M // μ x = c₀} ℝ 1,
          (∀ g : G, SmoothForm.mpullback (fun z : {x : M // μ x = c₀} ↦ g • z)
            (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) β = β) ∧
          (∀ (z : {x : M // μ x = c₀}) (ξ : GroupLieAlgebra I G),
            β.val z ![fundamentalVectorField I' ξ z] = 0) ∧
          SmoothForm.mpullback e e.contMDiff (SmoothForm.mpullback Subtype.val h₁.contMDiff σ) =
            SmoothForm.mpullback Subtype.val h₀.contMDiff σ +
              SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap (c₁ - c₀))
                (mextDerivₗ I' 1 A) + mextDerivₗ I' 1 β := by
  obtain ⟨e, Φ, hΦ, hΦ0, hΦ1, hΦμ', hΦG, he⟩ :=
    h.exists_equivariant_diffeomorph_levels hμG hμp hU hreg hseg h₀ h₁ hG₀ hG₁
  refine ⟨e, he, ⟨Φ, hΦ, hΦ0, hΦ1, hΦμ', hΦG⟩, fun A hAinv hA ↦ ?_⟩
  -- The pairing `α = ⟨c₁ - c₀, A⟩` is invariant, since `c₁ - c₀` is coadjoint-fixed, and pairs
  -- `ξ_{L₀}` with `-(c₁ - c₀)(ξ)`.
  have hcAd (g : G) : (LinearMap.toContinuousLinearMap (c₁ - c₀) : E →L[ℝ] ℝ).comp
      (Lie.adjointContinuousLinearMap (I := I) g) = LinearMap.toContinuousLinearMap (c₁ - c₀) :=
    ContinuousLinearMap.ext fun ξ ↦
      (congrArg (fun k : G ↦ (c₁ - c₀) (Lie.adjointContinuousLinearMap (I := I) k ξ))
        (inv_inv g)).symm.trans <| (Lie.coadjointRepresentation_apply g⁻¹ (c₁ - c₀) ξ).symm.trans <|
          congrArg (fun ν : Module.Dual ℝ (GroupLieAlgebra I G) ↦ ν ξ) (hc g⁻¹)
  have hαinv (g : G) : SmoothForm.mpullback (fun z : {x : M // μ x = c₀} ↦ g • z)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g)
        (SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap (c₁ - c₀)) A) =
      SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap (c₁ - c₀)) A := by
    rw [SmoothForm.mpullback_mapCoeff, hAinv, ← LinearMap.comp_apply,
      ← SmoothForm.mapCoeff_comp (F := E) (G := E) (LinearMap.toContinuousLinearMap (c₁ - c₀))
        (Lie.adjointContinuousLinearMap (I := I) g)]
    exact congrArg (fun L : E →L[ℝ] ℝ ↦ SmoothForm.mapCoeff L A) (hcAd g)
  have hα (z : {x : M // μ x = c₀}) (ξ : GroupLieAlgebra I G) :
      (SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap (c₁ - c₀)) A).val z
        ![fundamentalVectorField I' ξ z] = -(c₁ - c₀) ξ := by
    rw [SmoothForm.coe_mapCoeff (F := E) (LinearMap.toContinuousLinearMap (c₁ - c₀)),
      RoughForm.mapCoeff_apply, hA]
    exact map_neg (c₁ - c₀) ξ
  obtain ⟨β, hβinv, hβ, hΦβ⟩ :=
    h.exists_mpullback_eq_add_mextDerivₗ_add_mextDerivₗ hσ hσinv hΦ hΦμ' hΦG hαinv hα
  refine ⟨β, hβinv, hβ, ?_⟩
  -- The end slices of `Φ` are `ι₀` and `ι₁ ∘ e`, and `d ⟨c₁ - c₀, A⟩ = ⟨c₁ - c₀, d A⟩`.
  have hslice₁ : SmoothForm.mpullback e e.contMDiff
      (SmoothForm.mpullback Subtype.val h₁.contMDiff σ) =
        SmoothForm.mpullback (fun z ↦ Φ (z, 1)) (hΦ.comp (contMDiff_id.prodMk contMDiff_const))
          σ := by
    rw [SmoothForm.mpullback_mpullback]
    exact SmoothForm.mpullback_congr _ _ (funext fun z ↦ (hΦ1 z).symm) σ
  have hslice₀ : SmoothForm.mpullback Subtype.val h₀.contMDiff σ =
      SmoothForm.mpullback (fun z ↦ Φ (z, 0)) (hΦ.comp (contMDiff_id.prodMk contMDiff_const)) σ :=
    SmoothForm.mpullback_congr _ _ (funext fun z ↦ (hΦ0 z).symm) σ
  rw [hslice₁, hslice₀, hΦβ, SmoothForm.mextDerivₗ_mapCoeff]

end IsMomentMap

end SmoothTwoForm

end TauCeti
