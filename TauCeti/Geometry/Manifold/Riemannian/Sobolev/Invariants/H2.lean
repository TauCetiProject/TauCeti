/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Spectrum
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H2
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Invariants
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.CompLp

/-!
# Isometries and the `H²` realization of the Laplacian

Let `M` and `N` be closed manifolds modelled on `ℝⁿ`, `n ≠ 0`, with smooth Riemannian metrics, and
write `Δ_M` and `Δ_N` for the `H²` realizations of the complexified operators `-Δ` on complex
`L²` (`TauCeti.chartSobolevRealization`), with domains the Sobolev spaces `H²(M)` and `H²(N)` of
arbitrary chart partitions. This file shows that they are natural under Riemannian isometries, and
that the invariant functions of a finite group of isometries reduce them.

* A Riemannian isometry `Φ : M → N` transports `Δ_N` to `Δ_M`: `(f ∘ Φ, g ∘ Φ)` lies on the graph
  of `Δ_M` exactly when `(f, g)` lies on the graph of `Δ_N`
  (`TauCeti.Manifold.SobolevH1.mem_graph_chartSobolevRealization_compMeasurePreserving_iff`). So
  `f ∘ Φ ∈ H²(M)` exactly when `f ∈ H²(N)`
  (`TauCeti.Manifold.SobolevH1.compMeasurePreserving_mem_domain_chartSobolevRealization_iff`).
* For a group `G` acting on `M` by smooth maps preserving the metric, each unitary
  `f ↦ f (g⁻¹ • ·)` of `L²(M)` (`TauCeti.lpKoopman`) preserves `H²(M)` and commutes with `Δ_M`
  (`TauCeti.Manifold.SobolevH1.intertwines_chartSobolevRealization_lpKoopman`).
* When `G` is finite, the orthogonal projection onto the invariant functions `L²(M)^G` is the
  average of these unitaries, so `L²(M)^G` **reduces** `Δ_M`
  (`TauCeti.Manifold.SobolevH1.isReducing_chartSobolevRealization_invariants`), and the reduced
  part, the restriction of `Δ_M` to `L²(M)^G`, has compact resolvent
  (`TauCeti.Manifold.SobolevH1.hasCompactResolvent_chartSobolevRealization_restrict_invariants`).

All of this is deduced from the corresponding statements for the form realization `Δ⁺` on real
`L²` (`TauCeti.Manifold.SobolevH1.mem_graph_negLaplacian_compMeasurePreserving_iff`), since `Δ_M` is
its complexification
(`TauCeti.Manifold.SobolevH1.mem_graph_chartSobolevRealization_iff_reCLM_compLp_imCLM_compLp`) and
composition with an isometry commutes with taking real and imaginary parts
(`ContinuousLinearMap.compLp_compMeasurePreserving`).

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

attribute [local instance] instIsContinuousRiemannianBundleOfContMDiffInfty

section Isometry

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (CoordinateSpace n) N] [T2Space N]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]
  [RiemannianBundle (fun y : N ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) y)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun y : N ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) y)]
  {ι' : Type*} [Fintype ι'] {c' : ι' → OpenPartialHomeomorph N (CoordinateSpace n)}
  (hc' : ∀ i, c' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ N)
  (ψ' : ∀ i, 𝓓(⟨(c' i).target, (c' i).open_target⟩, ℝ))
  (hψ' : ∀ y, ∑ i, (c' i).cutoffPullback (hc' i) (ψ' i) 1 y = 1)

/-- **Isometries transport the `H²` realization of the Laplacian.** For a Riemannian isometry
`Φ : M → N` and complex `f, g ∈ L²(N)`, the pair `(f ∘ Φ, g ∘ Φ)` lies on the graph of the `H²`
realization `Δ_M` of the complexified operator `-Δ` exactly when `(f, g)` lies on the graph of
`Δ_N`. -/
theorem mem_graph_chartSobolevRealization_compMeasurePreserving_iff
    (Φ : RiemannianIsometry 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) M N)
    {f g : Lp ℂ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) N)} :
    (Lp.compMeasurePreserving Φ Φ.measurePreserving_riemannianVolume f,
        Lp.compMeasurePreserving Φ Φ.measurePreserving_riemannianVolume g) ∈
          (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
            (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
            zero_le_two).graph ↔
      (f, g) ∈ (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc' ψ' hψ'
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) N))
        zero_le_two).graph := by
  simp only [mem_graph_chartSobolevRealization_iff_reCLM_compLp_imCLM_compLp,
    ContinuousLinearMap.compLp_compMeasurePreserving,
    mem_graph_negLaplacian_compMeasurePreserving_iff]

/-- **Isometries preserve `H²`.** For a Riemannian isometry `Φ : M → N` and complex `f ∈ L²(N)`,
`f ∘ Φ` lies in the domain `H²(M)` of the `H²` realization of the complexified operator `-Δ` on `M`
exactly when `f` lies in `H²(N)`. -/
theorem compMeasurePreserving_mem_domain_chartSobolevRealization_iff
    (Φ : RiemannianIsometry 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) M N)
    {f : Lp ℂ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) N)} :
    Lp.compMeasurePreserving Φ Φ.measurePreserving_riemannianVolume f ∈
        (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
          (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
          zero_le_two).domain ↔
      f ∈ (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc' ψ' hψ'
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) N))
        zero_le_two).domain := by
  simp only [mem_domain_chartSobolevRealization_iff_reCLM_compLp_imCLM_compLp,
    ContinuousLinearMap.compLp_compMeasurePreserving,
    compMeasurePreserving_mem_domain_negLaplacian_iff]

end Isometry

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
