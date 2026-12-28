/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Gauge
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Representation
public import TauCeti.Geometry.Manifold.Instances.UniversalCover
import TauCeti.Geometry.Lie.Tangent.Bracket
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Range
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.UniversalCover
import TauCeti.Geometry.Manifold.FiberBundle.Principal.CoveringLift

/-!
# Flat connections from equivariant lifts of the universal cover

Let `P → B` be a smooth principal `G`-bundle over a connected base and let `X` be the universal
cover of `B` based at `b₀`. A flat connection on `P` with holonomy `ρ` lifts the covering projection
to a smooth horizontal map `s : X → P` with `s (γ • e) = s e · ρ(γ)⁻¹`
(`TauCeti.PrincipalBundle.WithHorizontalLeafTopology.universalCoverLift`). This file proves the
converse: every smooth lift with this equivariance is horizontal for a flat connection on `P` with
holonomy `ρ` (`TauCeti.PrincipalBundle.exists_flatHolonomy_eq`). The connection is the pullback of
the flat connection on the flat bundle of `ρ`, along the bundle map determined by `s`
(`TauCeti.PrincipalBundle.exists_equivariant_map_of_smul_eq`).

## Main results

* `TauCeti.PrincipalBundle.exists_flatHolonomy_eq`: a flat connection with prescribed horizontal
  lift and holonomy.
* `MonoidHom.contMDiff_flatBundleLift`: the canonical lift of the universal cover to a flat bundle
  is smooth.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §9 (flat connections and their holonomy representations).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set Topology TopologicalSpace Filter
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

open TauCeti.UniversalCover

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

variable [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B] {b₀ : B}
  [PathConnectedSpace B]

variable [T2Space B] [SigmaCompactSpace B] [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG]
  [IB.Boundaryless] [IG.Boundaryless] {β : EG →L[ℝ] EG →L[ℝ] EG}

open WithHorizontalLeafTopology in
/-- The lift `e ↦ [e, 1]` of the universal cover to the flat bundle of `ρ` is the horizontal lift
for the flat connection. -/
private theorem flatBundleLift_eq_universalCoverLift
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) [ContinuousMul G]
    (ρ : FundamentalGroup B b₀ →* G) :
    ρ.flatBundleLift UniversalCover.isQuotientCoveringMap =
      universalCoverLift (ρ.isQuotientCoveringMap_flatConnection
        UniversalCover.isQuotientCoveringMap (IB := IB) (IG := IG) hβ) _
        ((ρ.proj_flatBundleLift _ _).trans (proj_basepointLift b₀)) :=
  eq_universalCoverLift _ _ _ (ρ.continuous_flatBundleLift _ IB IG) (ρ.proj_flatBundleLift _) rfl

variable (IB IG) in
/-- **The canonical lift to a flat bundle is smooth**: the map `e ↦ [e, 1]` from the universal cover
of `B` to the total space of the flat bundle of a homomorphism `ρ : π₁(B, b₀) →* G` is smooth. -/
theorem _root_.MonoidHom.contMDiff_flatBundleLift [ContinuousMul G]
    (ρ : FundamentalGroup B b₀ →* G) :
    ContMDiff IB (IB.prod IG) ∞ (ρ.flatBundleLift UniversalCover.isQuotientCoveringMap) := by
  have : LieGroup IG (minSmoothness ℝ 3) G := .of_le (n := ∞) (by simp)
  have hβ := GroupLieAlgebra.bracketCLM_apply IG G
  rw [flatBundleLift_eq_universalCoverLift (IB := IB) (IG := IG) hβ]
  exact WithHorizontalLeafTopology.contMDiff_universalCoverLift
    (ρ.isConnectionForm_flatConnection _) (ρ.gaugeCurvature_flatConnection _ hβ) _ _ _

open WithHorizontalLeafTopology in
/-- **Equivariant lifts of the universal cover are horizontal for flat connections.** Let `s` be a
smooth lift of the covering projection of the universal cover to the total space of `P` with
`s (γ • e) = s e · ρ(γ)⁻¹`, for a homomorphism `ρ : π₁(B, b₀) →* G`, and let `y₀` be its value at
the constant path. Then `P` has a flat connection for which `s` is horizontal, and whose holonomy at
`y₀` is `ρ`. -/
theorem exists_flatHolonomy_eq (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    {ρ : FundamentalGroup B b₀ →* G}
    {s : UniversalCover b₀ → ManifoldTotalSpace G P} (hs : ContMDiff IB (IB.prod IG) ∞ s)
    (hsp : ∀ e, ManifoldTotalSpace.proj G P (s e) = e.proj)
    (hsρ : ∀ γ e, s (γ • e) = op (ρ γ)⁻¹ • s e) {y₀ : ManifoldTotalSpace G P}
    (hs₀ : s (basepointLift b₀) = y₀) (hy₀ : ManifoldTotalSpace.proj G P y₀ = b₀) :
    ∃ A : flatConnectionForms G P IB IG hβ, flatHolonomy hβ y₀ hy₀ A = ρ ∧
      ∀ e v, mfderiv IB (IB.prod IG) s e v ∈
        horizontalDistribution (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
          (s e) := by
  have : ContinuousMul G := continuousMul_of_contMDiffMul IG ∞
  have hcov := UniversalCover.isQuotientCoveringMap (x₀ := b₀)
  set A' := ρ.flatConnection hcov IB IG
  have hA' : IsConnectionForm A' := ρ.isConnectionForm_flatConnection hcov
  have hF' : gaugeCurvature β A' = 0 := ρ.gaugeCurvature_flatConnection hcov hβ
  have hq := ρ.isQuotientCoveringMap_flatConnection hcov (IB := IB) (IG := IG) hβ
  have hlift := flatBundleLift_eq_universalCoverLift (IB := IB) (IG := IG) hβ ρ
  have hth (e v) : mfderiv IB (IB.prod IG) (ρ.flatBundleLift hcov) e v ∈
      horizontalDistribution A' (ρ.flatBundleLift hcov e) := by
    rw [hlift]
    exact mfderiv_universalCoverLift_mem hA' hF' hq _ _ e v
  obtain ⟨Ψ, hΨ, hΨg, hΨp, hΨs⟩ := exists_equivariant_map_of_smul_eq hcov
    (UniversalCover.isLocalDiffeomorph_proj b₀) hs (ρ.contMDiff_flatBundleLift IB IG) hsp
    (ρ.proj_flatBundleLift hcov) hsρ (ρ.flatBundleLift_smul hcov)
  refine ⟨_, ρ.flatHolonomy_mpullback_flatConnection hβ hΨ hΨg hΨp hy₀ (hs₀ ▸ hΨs _),
    fun e v ↦ ?_⟩
  have h := hth e v
  rw [show ρ.flatBundleLift hcov = Ψ ∘ s from (funext hΨs).symm, mem_horizontalDistribution,
    mfderiv_comp_apply e (hΨ.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))] at h
  rwa [mem_horizontalDistribution, SmoothForm.mpullback_apply_one]

end TauCeti.PrincipalBundle
