/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Spectrum
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H2
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Invariants

/-!
# Group actions by isometries and the `H²` realization of the Laplacian

Let `M` be a closed manifold modelled on `ℝⁿ`, `n ≠ 0`, with a smooth Riemannian metric, and write
`Δ_M` for the `H²` realization of the complexified operator `-Δ` on complex `L²`
(`TauCeti.chartSobolevRealization`), with domain the Sobolev space `H²(M)` of an arbitrary chart
partition. This file shows that the invariant functions of a finite group of isometries reduce it.

* For a group `G` acting on `M` by smooth maps preserving the metric, each unitary
  `f ↦ f (g⁻¹ • ·)` of `L²(M)` (`TauCeti.lpKoopman`) preserves `H²(M)` and commutes with `Δ_M`
  (`TauCeti.Manifold.SobolevH1.intertwines_chartSobolevRealization_lpKoopman`).
* When `G` is finite, the orthogonal projection onto the invariant functions `L²(M)^G` is the
  average of these unitaries, so `L²(M)^G` **reduces** `Δ_M`
  (`TauCeti.Manifold.SobolevH1.isReducing_chartSobolevRealization_invariants`), and the reduced
  part, the restriction of `Δ_M` to `L²(M)^G`, has compact resolvent
  (`TauCeti.Manifold.SobolevH1.hasCompactResolvent_chartSobolevRealization_restrict_invariants`).

The first statement follows from the naturality of `Δ_M` under Riemannian isometries
(`TauCeti.Manifold.SobolevH1.mem_graph_chartSobolevRealization_compMeasurePreserving_iff`).

## References

* P. Bérard, *Transplantation et isospectralité. I*, Math. Ann. 292 (1992), §II.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer GTM 265 (2012),
  Section 1.4 (reducing subspaces).
-/

public section

open Bundle MeasureTheory
open scoped ContDiff Manifold InnerProductSpace Distributions

noncomputable section

namespace TauCeti.Manifold.SobolevH1

variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M] [T2Space M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {ι : Type*} [Fintype ι] {c : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ))
  (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

section Group

variable {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul 𝓘(ℝ, CoordinateSpace n) ∞ G M]
  (hG : ∀ (g : G) (x : M) (u w : TangentSpace 𝓘(ℝ, CoordinateSpace n) x),
    ⟪mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (g • ·) x u,
      mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (g • ·) x w⟫_ℝ = ⟪u, w⟫_ℝ)

/-- **Isometries commute with the `H²` realization of the Laplacian.** For a group acting on a
closed manifold by smooth maps preserving the metric, the unitary `f ↦ f (g⁻¹ • ·)` of complex
`L²(M)` preserves the domain `H²(M)` of the `H²` realization of the complexified operator `-Δ`
and commutes with it. -/
theorem intertwines_chartSobolevRealization_lpKoopman (g : G) :
    (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
        zero_le_two).Intertwines
      (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
        zero_le_two)
      (lpKoopman ℂ ℂ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)
        (fun k ↦ measurePreserving_smul_riemannianVolume k (hG k)) g) := by
  rw [LinearPMap.intertwines_iff_forall_mem_graph]
  intro p hp
  simpa only [lpKoopman_apply, RiemannianIsometry.coe_constSMul] using
    (mem_graph_chartSobolevRealization_compMeasurePreserving_iff hc ψ hψ hc ψ hψ
      (RiemannianIsometry.constSMul g⁻¹ (hG g⁻¹))).2 hp

/-- **Invariant functions reduce the `H²` realization of the Laplacian.** For a finite group acting
on a closed manifold by smooth maps preserving the metric, the subspace `L²(M)^G` of invariant
complex functions reduces the `H²` realization of the complexified operator `-Δ`: the orthogonal
projection onto it, the average of the action over `G`, preserves `H²(M)` and commutes with the
operator. -/
theorem isReducing_chartSobolevRealization_invariants [Finite G] :
    (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
        zero_le_two).IsReducing
      (lpKoopman ℂ ℂ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)
        (fun g ↦ measurePreserving_smul_riemannianVolume g (hG g))).invariants :=
  isUnitary_lpKoopman.isReducing_invariants fun g x y h ↦
    LinearPMap.intertwines_iff_forall_mem_graph.1
      (intertwines_chartSobolevRealization_lpKoopman hc ψ hψ hG g) (x, y) h

/-- **The `H²` Laplacian on invariant functions has compact resolvent.** For a finite group acting
on a closed manifold by smooth maps preserving the metric, the restriction of the `H²` realization
of the complexified operator `-Δ` to the subspace `L²(M)^G` of invariant complex functions has
compact resolvent. -/
theorem hasCompactResolvent_chartSobolevRealization_restrict_invariants [Finite G] :
    ((chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
        zero_le_two).restrict
      (isReducing_chartSobolevRealization_invariants hc ψ hψ
        hG).isInvariant.apply_mem).HasCompactResolvent :=
  (isReducing_chartSobolevRealization_invariants hc ψ hψ hG).hasCompactResolvent_restrict <|
    IsClassicalElliptic.hasCompactResolvent_chartSobolevRealization
      hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
      isClassicalElliptic_complexifyLinearMap_neg_smoothLaplaceBeltrami two_pos
      integral_inner_complexifyLinearMap_neg_smoothLaplaceBeltrami

end Group

end TauCeti.Manifold.SobolevH1
