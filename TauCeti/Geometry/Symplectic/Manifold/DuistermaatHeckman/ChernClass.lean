/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Quotient.ChernClass
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Transport
import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.PrescribedPeriods

/-!
# The Duistermaat–Heckman variation through the first Chern class

Let a compact Lie group `G` act smoothly on a σ-compact boundaryless manifold `M`, preserving a
closed two-form `σ`, with a `G`-invariant proper moment map `μ : M → 𝔤*`,
`ι_{ξ_M} σ = d μ_ξ`. Let the segment `[c₀, c₁]` of `𝔤*` lie in an open set of regular values, and
let `G` act freely on the levels `L_i = μ⁻¹(c_i)`, so that the reduced spaces `B_i = L_i ⧸ G` are
compact manifolds with reduced forms `ω_i`, `π_i^* ω_i = ι_i^* σ`. The equivariant transport of
levels identifies `B₀` with `B₁` by a diffeomorphism `Ψ`, and for a connection form `A` of the
principal bundle `L₀ → B₀` the reduced classes vary by the curvature class:
`Ψ^* [ω₁] = [ω₀] + [⟨c₁ - c₀, F_A⟩]`
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_deRhamCohomology_map_eq_add_of_isConnectionForm`).

This file identifies the curvature class with a first Chern class, so that the variation becomes a
statement about the topology of the level bundle alone. For a continuous character
`χ : G → U(1)`, let `L₀ ×_χ ℂ` be the complex line over `B₀` obtained as the quotient of `L₀ × ℂ`
by `(x, w) ∼ (g • x, χ(g) w)`, and let `L_χ = Im (dχ)` be the real weight of `χ`
(`ContinuousMonoidHom.groupLieAlgebraWeight`). If `c₁ - c₀ = ∑ᵢ tᵢ L_{χᵢ}` for finitely many
characters `χᵢ` and real numbers `tᵢ`, then for every class `z ∈ H₂(B₀; ℤ)`

`∫_z Ψ^* ω₁ = ∫_z ω₀ - 2π ∑ᵢ tᵢ ⟨c₁(L₀ ×_{χᵢ} ℂ), z⟩`

(`TauCeti.SmoothTwoForm.IsMomentMap.exists_areaHom_mpullback_eq_sub_sum_characterFirstChernClass`).
A closed two-form on `B₀` is determined up to exact forms by its integrals over `H₂(B₀; ℤ)`
(`TauCeti.mem_exactForms_iff_areaHom_eq_zero`), so this determines `Ψ^* [ω₁]` from `[ω₀]` and the
Chern classes of the level bundle. For a torus every covector is such a combination of weights.

For a circle and the identity character, `L_χ` is the coordinate of the Lie algebra `ℝ`, the line
`L₀ ×_{U(1)} ℂ` is the standard-character line, and with `c₁ - c₀ = t` the formula reads
`Ψ^* [ω₁] = [ω₀] - 2π t c₁(L₀ ×_{U(1)} ℂ)` in real cohomology. Equivalently it is
`Ψ^* [ω₁] = [ω₀] + 2π t c₁(P)` for the first Chern class `c₁(P) = -c₁(L₀ ×_{U(1)} ℂ)` of the line of
the inverse character. The sign is that of the conventions `ι_{ξ_M} σ = d μ_ξ` for the left action
and of the principal right action `x · g = g⁻¹ • x` on the level.

## Main results

* `TauCeti.SmoothTwoForm.IsMomentMap.exists_areaHom_mpullback_eq_sub_sum_characterFirstChernClass`:
  the reduced spaces over the ends of a segment of regular values are diffeomorphic, and the
  integrals of the transported reduced form differ from those of the reduced form at `c₀` by `-2π`
  times a combination of first Chern classes of the level bundle.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Inventiones Mathematicae 69 (1982), 259–268.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.3 (Proposition 30.7 and Theorem 30.8).
-/

public section

noncomputable section

open Set ProperSMul
open scoped ContDiff Manifold Real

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
    (c : Module.Dual ℝ (GroupLieAlgebra I G)) : CompactSpace {x : M // μ x = c} := by
  have hK : (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹'
      {LinearMap.toContinuousLinearMap c} = {x | μ x = c} := by
    ext x
    exact LinearMap.toContinuousLinearMap.injective.eq_iff
  exact isCompact_iff_compactSpace.1 (hK ▸ hμp.isCompact_preimage isCompact_singleton)

end Level

namespace SmoothTwoForm

namespace IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] [T2Space G]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M]
  [BoundarylessManifold J M] [SigmaCompactSpace M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {U : Set (StrongDual ℝ E)} {c₀ c₁ : Module.Dual ℝ (GroupLieAlgebra I G)}
  [ChartedSpace H' {x : M // μ x = c₀}] [IsManifold I' ∞ {x : M // μ x = c₀}]
  [MulAction G {x : M // μ x = c₀}] [ContMDiffSMul I I' ∞ G {x : M // μ x = c₀}]
  [ProperSMul G {x : M // μ x = c₀}] [IsCancelSMul G {x : M // μ x = c₀}]
  [ChartedSpace H' {x : M // μ x = c₁}] [IsManifold I' ∞ {x : M // μ x = c₁}]
  [MulAction G {x : M // μ x = c₁}] [ContMDiffSMul I I' ∞ G {x : M // μ x = c₁}]
  [ProperSMul G {x : M // μ x = c₁}] [IsCancelSMul G {x : M // μ x = c₁}]
  {β : E →L[ℝ] E →L[ℝ] E}

/-- **The Duistermaat–Heckman variation through the first Chern class.** Let a compact Lie group
`G` act smoothly on a σ-compact boundaryless manifold `M`, preserving a closed two-form `σ`, with a
`G`-invariant moment map `μ` for the fundamental vector fields which is proper when read in the
continuous dual `𝔤*`. Let the segment `[c₀, c₁]` lie in an open set `U` of values over which every
point is a regular point of `μ`, and let `G` act freely on the levels `L_i = μ⁻¹(c_i)`, which
carry manifold structures for which their inclusions are equivariant smooth embeddings. Suppose that
`c₁ - c₀ = ∑ᵢ tᵢ L_{χᵢ}` is a real combination of the real weights of finitely many continuous
characters `χᵢ : G → U(1)`.

Then there is a `G`-equivariant diffeomorphism `e : L₀ ≃ L₁`, joined to the inclusion of `L₀` by a
smooth equivariant homotopy `Φ` through the levels, `μ (Φ (z, t)) = c₀ + t (c₁ - c₀)`, such that
the diffeomorphism `Ψ : L₀ ⧸ G ≃ L₁ ⧸ G` of reduced spaces induced by `e` satisfies the following.
If `ω₀` and `ω₁` are the reduced forms, `π_i^* ω_i = ι_i^* σ` for the orbit projections `π_i` and
the inclusions `ι_i`, then for every class `z ∈ H₂(L₀ ⧸ G; ℤ)`

`∫_z Ψ^* ω₁ = ∫_z ω₀ - 2π ∑ᵢ tᵢ ⟨c₁(L₀ ×_{χᵢ} ℂ), z⟩`,

where `L₀ ×_χ ℂ` is the line of `χ` associated with the principal bundle `L₀ → L₀ ⧸ G`, the
quotient of `L₀ × ℂ` by `(x, w) ∼ (g • x, χ(g) w)`. -/
theorem exists_areaHom_mpullback_eq_sub_sum_characterFirstChernClass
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
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆)
    {ι : Type*} (s : Finset ι) (χ : ι → G →ₜ* Circle) (t : ι → ℝ)
    (hc : (LinearMap.toContinuousLinearMap (c₁ - c₀) : E →L[ℝ] ℝ) =
      ∑ i ∈ s, t i • (χ i).groupLieAlgebraWeight I) :
    ∃ (e : {x : M // μ x = c₀} ≃ₘ⟮I', I'⟯ {x : M // μ x = c₁})
      (he : ∀ (g : G) z, e (g • z) = g • e z),
      (∃ Φ : {x : M // μ x = c₀} × Icc (0 : ℝ) 1 → M, ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ ∧
        (∀ z, Φ (z, 0) = z) ∧ (∀ z, Φ (z, 1) = e z) ∧
        (∀ z t, μ (Φ (z, t)) = c₀ + (t : ℝ) • (c₁ - c₀)) ∧
        ∀ (g : G) z t, Φ (g • z, t) = g • Φ (z, t)) ∧
      letI := orbitRelQuotientChartedSpace I G I' {x : M // μ x = c₀}
      letI := orbitRelQuotientChartedSpace I G I' {x : M // μ x = c₁}
      letI := orbitRelFiberBundle I G I' {x : M // μ x = c₀}
      haveI := principalBundle_orbitRelFiber (I := I) (G := G) (I' := I')
        (M := {x : M // μ x = c₀})
      haveI := compactSpace_level_of_isProperMap hμp c₀
      ∀ (ω₀ : closedForms 𝓘(ℝ, QuotientModelSpace E E')
          (MulAction.orbitRel.Quotient G {x : M // μ x = c₀}) 2)
        (ω₁ : closedForms 𝓘(ℝ, QuotientModelSpace E E')
          (MulAction.orbitRel.Quotient G {x : M // μ x = c₁}) 2),
        SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G {x : M // μ x = c₀}))
            (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := {x : M // μ x = c₀}))
            ω₀.val =
          SmoothForm.mpullback Subtype.val h₀.contMDiff σ →
        SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G {x : M // μ x = c₁}))
            (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := {x : M // μ x = c₁}))
            ω₁.val =
          SmoothForm.mpullback Subtype.val h₁.contMDiff σ →
        ∀ z : secondHomology (MulAction.orbitRel.Quotient G {x : M // μ x = c₀}),
          areaHom (closedForms.mpullback
              (orbitRelQuotientDiffeomorph I I le_rfl (MulEquiv.refl G) e he)
              (orbitRelQuotientDiffeomorph I I le_rfl (MulEquiv.refl G) e he).contMDiff 2 ω₁) z =
            areaHom ω₀ z - 2 * π * ∑ i ∈ s, t i *
              (((TopCat.of (MulAction.orbitRel.Quotient G {x : M // μ x = c₀})).singularKronecker
                ℤ 2 (PrincipalBundle.characterFirstChernClass
                  (orbitRelFiber G {x : M // μ x = c₀}) (χ i))).hom z).down := by
  let L₀ := {x : M // μ x = c₀}
  have := compactSpace_level_of_isProperMap hμp c₀
  let _ := orbitRelQuotientChartedSpace I G I' L₀
  let _ := orbitRelQuotientChartedSpace I G I' {x : M // μ x = c₁}
  let _ := orbitRelFiberBundle I G I' L₀
  have := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := L₀)
  have := principalBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := L₀)
  -- The covector `c₁ - c₀` is fixed by the coadjoint action, as the weights are.
  have hcG (g : G) : Lie.coadjointRepresentation ℝ I G g (c₁ - c₀) = c₁ - c₀ := by
    have hw (Y : E) : (∑ i ∈ s, t i • (χ i).groupLieAlgebraWeight I)
        (Lie.adjointContinuousLinearMap (I := I) g⁻¹ Y) =
          (∑ i ∈ s, t i • (χ i).groupLieAlgebraWeight I) Y := by
      -- Evaluate at `Ad(g⁻¹) Y`, read in the model space `E`, through the evaluation map.
      refine (map_sum ((ContinuousLinearMap.apply ℝ ℝ : E →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ)
        (Lie.adjointContinuousLinearMap (I := I) g⁻¹ Y))
          (fun i ↦ t i • (χ i).groupLieAlgebraWeight I) s).trans ?_
      rw [sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg (t i • ·)
        ((χ i).groupLieAlgebraWeight_adjointContinuousLinearMap g⁻¹ Y)
    refine LinearMap.ext fun X ↦ ?_
    rw [Lie.coadjointRepresentation_apply, ← Lie.toContinuousLinearMap_dual_apply,
      ← Lie.toContinuousLinearMap_dual_apply (c₁ - c₀), hc]
    exact hw X
  obtain ⟨A, hA⟩ := exists_isConnectionForm_orbitRelFiber (I := I) (G := G) (I' := I') (M := L₀)
  obtain ⟨e, he, hΦ, hvar⟩ := exists_deRhamCohomology_map_eq_add_of_isConnectionForm (A := A) h hσ
    hσinv hμG hμp hU hreg hseg h₀ h₁ hG₀ hG₁ hA hβ hcG
  refine ⟨e, he, hΦ, fun ω₀ ω₁ hω₀ hω₁ z ↦ ?_⟩
  set Ψ := orbitRelQuotientDiffeomorph I I le_rfl (MulEquiv.refl G) e he
  -- The descended curvature pairing `F`, with `π₀^* F = ⟨c₁ - c₀, F_A⟩`.
  obtain ⟨F, hF, -⟩ := existsUnique_mpullback_quotientMk_eq_mapCoeff_gaugeCurvature hA hβ hcG
  have hFc := isClosed_of_mpullback_quotientMk_eq_mapCoeff_gaugeCurvature hβ hcG hF
  -- The variation of reduced classes, read on the integrals.
  have hcl := hvar ω₀.property ω₁.property hFc.mem_closedForms hω₀ hω₁ hF
  rw [deRhamCohomology.map_mk, ← map_add, deRhamCohomology.mk_eq_mk_iff] at hcl
  have harea := (mem_exactForms_iff_areaHom_eq_zero
    (closedForms.mpullback Ψ Ψ.contMDiff 2 ω₁ - (ω₀ + ⟨F, hFc.mem_closedForms⟩))).1 hcl
  rw [areaHom_sub, areaHom_add, sub_eq_zero] at harea
  rw [harea, add_apply,
    areaHom_eq_neg_two_pi_mul_sum_characterFirstChernClass hA hβ s χ t hc
      ⟨F, hFc.mem_closedForms⟩ hF z, sub_eq_add_neg]

end IsMomentMap

end SmoothTwoForm

end TauCeti
