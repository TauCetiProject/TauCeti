/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Map
public import TauCeti.Geometry.Manifold.GroupAction.Quotient.Descent
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.LevelTransport
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.ReducedClass

import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree

/-!
# The Duistermaat–Heckman variation of reduced classes over a segment of regular values

Let a compact Lie group `G` act smoothly on a σ-compact boundaryless manifold `M`, preserving a
closed two-form `σ`, with moment map `μ : M → 𝔤*` for the fundamental vector fields,
`ι_{ξ_M} σ = d μ_ξ`, which is `G`-invariant, as for a torus, and proper. Let the segment
`[c₀, c₁]` of `𝔤*` lie in an open set of values over which every point is a regular point of `μ`,
such as a chamber of regular values. The levels `L₀ = μ⁻¹(c₀)` and `L₁ = μ⁻¹(c₁)` are then
embedded submanifolds on which `G` acts; when it acts freely, the reduced spaces `B_i = L_i ⧸ G`
are manifolds carrying the reduced forms `ω_i`, with `π_i^* ω_i = ι_i^* σ` for the orbit
projections `π_i` and the inclusions `ι_i`.

This file identifies the two reduced spaces and compares the two reduced classes. The equivariant
transport of levels along the segment
(`TauCeti.Manifold.exists_equivariant_diffeomorph_levels`, read for the moment map in
`TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_diffeomorph_levels`) gives a `G`-equivariant
diffeomorphism
`e : L₀ ≃ L₁` and a smooth equivariant homotopy `Φ : L₀ × [0, 1] → M` from `ι_0` to `ι_1 ∘ e`
along which `μ` moves linearly, `μ (Φ (z, t)) = c₀ + t (c₁ - c₀)`. The diffeomorphism `e` descends
to a diffeomorphism `Ψ : B₀ ≃ B₁` of the reduced spaces
(`ProperSMul.orbitRelQuotientDiffeomorph`), and the homotopy `Φ` is the level homotopy of
the Duistermaat–Heckman variation of reduced forms
(`TauCeti.SmoothTwoForm.IsMomentMap.deRhamCohomology_mk_eq_add_of_isConnectionForm`). Hence, for
a connection form `A` of the principal bundle `L₀ → B₀` with curvature `F_A`, and when `c₁ - c₀` is
fixed by the coadjoint action, as for every value of a torus,

`Ψ^* [ω₁] = [ω₀] + [⟨c₁ - c₀, F_A⟩]`

in the de Rham cohomology of `B₀`
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_deRhamCohomology_map_eq_add_of_isConnectionForm`). This
is the variation `[ω_{c₁}] = [ω_{c₀}] + ⟨c₁ - c₀, [F]⟩` of Duistermaat and Heckman, read through
the identification `Ψ` of the reduced spaces, with the sign of the conventions
`ι_{ξ_M} σ = d μ_ξ` and `A(ξ_P) = -ξ` on the fundamental vector fields of the left action.

The moment map is read in the continuous dual `StrongDual ℝ E` of the Lie algebra, where
properness and regularity make sense, through `LinearMap.toContinuousLinearMap`. Neither
nondegeneracy of `σ` nor compactness of `M` is used, and the levels may carry any manifold
structures for which their inclusions are smooth embeddings, such as the regular-level atlases
`TauCeti.SmoothTwoForm.IsMomentMap.levelChartedSpace`.

## Main results

* `TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_diffeomorph_levels`: the levels over the
  ends of a segment of regular values are equivariantly diffeomorphic, by a diffeomorphism joined
  to the inclusion by a homotopy along which `μ` moves linearly in `𝔤*`; the action on the levels
  need not be free.
* `TauCeti.SmoothTwoForm.IsMomentMap.exists_deRhamCohomology_map_eq_add_of_isConnectionForm`: the
  reduced spaces over the ends of a segment of regular values are diffeomorphic, by a
  diffeomorphism induced by an equivariant diffeomorphism of the levels, and it pulls the reduced
  class at `c₁` back to the reduced class at `c₀` plus the curvature class `⟨c₁ - c₀, [F_A]⟩`.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Inventiones Mathematicae 69 (1982), 259–268.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.3 (Proposition 30.7 and Theorem 30.8).
-/

public section

noncomputable section

open Set ProperSMul
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

namespace IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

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

variable [FiniteDimensional ℝ E'] [I'.Boundaryless]
  [IsManifold I' ∞ {x : M // μ x = c₀}] [ContMDiffSMul I I' ∞ G {x : M // μ x = c₀}]
  [ProperSMul G {x : M // μ x = c₀}] [IsCancelSMul G {x : M // μ x = c₀}]
  [IsManifold I' ∞ {x : M // μ x = c₁}] [ContMDiffSMul I I' ∞ G {x : M // μ x = c₁}]
  [ProperSMul G {x : M // μ x = c₁}] [IsCancelSMul G {x : M // μ x = c₁}]
  {A : letI := orbitRelQuotientChartedSpace I G I' {x : M // μ x = c₀}
    letI := orbitRelFiberBundle I G I' {x : M // μ x = c₀}
    haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I')
      (M := {x : M // μ x = c₀})
    SmoothForm (𝓘(ℝ, QuotientModelSpace E E').prod I)
      (ManifoldTotalSpace G (orbitRelFiber G {x : M // μ x = c₀})) E 1}
  {β : E →L[ℝ] E →L[ℝ] E}

/-- **The Duistermaat–Heckman variation over a segment of regular values.** Let a compact Lie group
`G` act smoothly on a σ-compact boundaryless manifold `M`, preserving a closed two-form `σ`, with a
`G`-invariant moment map `μ` for the fundamental vector fields which is proper when read in the
continuous dual `𝔤*`. Let the segment `[c₀, c₁]` lie in an open set `U` of values over which every
point is a regular point of `μ`, and let `G` act freely on the levels `L_i = μ⁻¹(c_i)`, which
carry manifold structures for which their inclusions are equivariant smooth embeddings.

Then there is a `G`-equivariant diffeomorphism `e : L₀ ≃ L₁` such that a smooth equivariant
homotopy `Φ : L₀ × [0, 1] → M` through the levels, `μ (Φ (z, t)) = c₀ + t (c₁ - c₀)`, joins the
inclusion of `L₀` to the inclusion of `L₁` composed with `e`, and such that the diffeomorphism
`Ψ : L₀ ⧸ G ≃ L₁ ⧸ G` of reduced spaces induced by `e` satisfies the following. Let `ω_i` be the
reduced forms, with `π_i^* ω_i = ι_i^* σ` for the orbit projections `π_i` and the inclusions `ι_i`,
let `A` be a connection form of the principal bundle `L₀ → L₀ ⧸ G`, and let `F` be the two-form on
`L₀ ⧸ G` whose pullback is the pairing `⟨c₁ - c₀, F_A⟩` with the curvature of `A`. If `c₁ - c₀` is
fixed by the coadjoint action, as for every value of a torus, then `Ψ^* [ω₁] = [ω₀] + [F]`. -/
theorem exists_deRhamCohomology_map_eq_add_of_isConnectionForm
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
    (hA : letI := orbitRelQuotientChartedSpace I G I' {x : M // μ x = c₀}
      letI := orbitRelFiberBundle I G I' {x : M // μ x = c₀}
      haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I')
        (M := {x : M // μ x = c₀})
      PrincipalBundle.IsConnectionForm A)
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆)
    (hc : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (c₁ - c₀) = c₁ - c₀) :
    ∃ (e : {x : M // μ x = c₀} ≃ₘ⟮I', I'⟯ {x : M // μ x = c₁})
      (he : ∀ (g : G) z, e (g • z) = g • e z),
      (∃ Φ : {x : M // μ x = c₀} × Icc (0 : ℝ) 1 → M, ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ ∧
        (∀ z, Φ (z, 0) = z) ∧ (∀ z, Φ (z, 1) = e z) ∧
        (∀ z t, μ (Φ (z, t)) = c₀ + (t : ℝ) • (c₁ - c₀)) ∧
        ∀ (g : G) z t, Φ (g • z, t) = g • Φ (z, t)) ∧
      letI := orbitRelQuotientChartedSpace I G I' {x : M // μ x = c₀}
      letI := orbitRelQuotientChartedSpace I G I' {x : M // μ x = c₁}
      ∀ {ω₀ F : SmoothForm 𝓘(ℝ, QuotientModelSpace E E')
          (MulAction.orbitRel.Quotient G {x : M // μ x = c₀}) ℝ 2}
        {ω₁ : SmoothForm 𝓘(ℝ, QuotientModelSpace E E')
          (MulAction.orbitRel.Quotient G {x : M // μ x = c₁}) ℝ 2}
        (hω₀ : ω₀ ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2)
        (hω₁ : ω₁ ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2)
        (hFc : F ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2),
        SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G {x : M // μ x = c₀}))
            (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := {x : M // μ x = c₀})) ω₀ =
          SmoothForm.mpullback Subtype.val h₀.contMDiff σ →
        SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G {x : M // μ x = c₁}))
            (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := {x : M // μ x = c₁})) ω₁ =
          SmoothForm.mpullback Subtype.val h₁.contMDiff σ →
        SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G {x : M // μ x = c₀}))
            (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := {x : M // μ x = c₀})) F =
          SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap (c₁ - c₀))
            (gaugeCurvature β (orbitConnectionForm A)) →
        deRhamCohomology.map (orbitRelQuotientDiffeomorph I I le_rfl (MulEquiv.refl G) e he)
            (orbitRelQuotientDiffeomorph I I le_rfl (MulEquiv.refl G) e he).contMDiff 2
            (deRhamCohomology.mk _ 2 ⟨ω₁, hω₁⟩) =
          deRhamCohomology.mk _ 2 ⟨ω₀, hω₀⟩ + deRhamCohomology.mk _ 2 ⟨F, hFc⟩ := by
  obtain ⟨e, Φ, hΦ, hΦ0, hΦ1, hΦμ', hΦG, he⟩ :=
    h.exists_equivariant_diffeomorph_levels hμG hμp hU hreg hseg h₀ h₁ hG₀ hG₁
  refine ⟨e, he, ⟨Φ, hΦ, hΦ0, hΦ1, hΦμ', hΦG⟩, ?_⟩
  let _ := orbitRelQuotientChartedSpace I G I' {x : M // μ x = c₀}
  let _ := orbitRelQuotientChartedSpace I G I' {x : M // μ x = c₁}
  intro ω₀ F ω₁ hω₀ hω₁ hFc h₀σ h₁σ hF
  set Ψ := orbitRelQuotientDiffeomorph I I le_rfl (MulEquiv.refl G) e he
  have hπ₀ := contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := {x : M // μ x = c₀})
  have hπ₁ := contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := {x : M // μ x = c₁})
  -- The end slices of `Φ` are the inclusion of `L₀` and the inclusion of `L₁` after `e`, so the
  -- reduced forms at `c₀` and, transported by `Ψ`, at `c₁` are the descents of their pullbacks.
  have hslice₀ : SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G {x : M // μ x = c₀})) hπ₀
      ω₀ = SmoothForm.mpullback (fun z ↦ Φ (z, 0)) (hΦ.comp (contMDiff_id.prodMk contMDiff_const))
      σ := by
    rw [h₀σ]
    exact SmoothForm.mpullback_congr _ _ (funext fun z ↦ (hΦ0 z).symm) σ
  have hslice₁ : SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G {x : M // μ x = c₀})) hπ₀
      (closedForms.mpullback Ψ Ψ.contMDiff 2 ⟨ω₁, hω₁⟩).val =
        SmoothForm.mpullback (fun z ↦ Φ (z, 1)) (hΦ.comp (contMDiff_id.prodMk contMDiff_const))
          σ := by
    have hcomp : Ψ ∘ Quotient.mk (MulAction.orbitRel G {x : M // μ x = c₀}) =
        Quotient.mk (MulAction.orbitRel G {x : M // μ x = c₁}) ∘ e :=
      funext fun z ↦ orbitRelQuotientDiffeomorph_mk I I le_rfl (MulEquiv.refl G) e he z
    rw [closedForms.coe_mpullback, SmoothForm.mpullback_mpullback,
      SmoothForm.mpullback_congr _ (hπ₁.comp e.contMDiff) hcomp,
      ← SmoothForm.mpullback_mpullback _ _ e.contMDiff hπ₁, h₁σ, SmoothForm.mpullback_mpullback]
    exact SmoothForm.mpullback_congr _ _ (funext fun z ↦ (hΦ1 z).symm) σ
  rw [deRhamCohomology.map_mk]
  exact deRhamCohomology_mk_eq_add_of_isConnectionForm h hσ hσinv hΦ hΦμ' hΦG hA hβ hc hω₀
    (closedForms.mpullback Ψ Ψ.contMDiff 2 ⟨ω₁, hω₁⟩).property hFc hslice₀ hslice₁ hF

end IsMomentMap

end SmoothTwoForm

end TauCeti
