/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ParameterFamily
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology.Compact

/-!
# Powers of continuous families of elliptic pseudodifferential operators

Let `M` be a compact manifold modelled on `ℝⁿ`, `n ≠ 0`, `μ` a finite measure on `M` with a smooth
positive density, and `E` a smooth complex vector bundle over `M` with finite-dimensional model
fibre whose fibres carry Hermitian inner products with continuous norms. Let `y ↦ P y` be a family
of elliptic classical pseudodifferential operators `Γ(E) → Γ(E)` of order `m > 0` that is continuous
for the topology of the coefficient and remainder seminorms of the local symbols
(`TauCeti.sectionClassicalPseudodifferentialOperators.instTopologicalSpace`), and suppose that the
realization `A y` of `P y` in `L²(E, μ)`, with domain `H^m(M; E)`
(`TauCeti.sectionChartSobolevRealization`), is self-adjoint with compact resolvent and strictly
positive.

This file shows that the spectral powers `A_y^{-s}` and `A_y^s`, `s ≥ 0`, extend from smooth
sections to isomorphisms `H^r(M; E) ≃ H^{r + s m}(M; E)` and their inverses, for every real `r`, and
that both depend continuously on `y` in the operator norm
(`TauCeti.IsSectionClassicalElliptic.exists_continuous_negPow_posPow_of_continuous`). The operators
`P y` are continuous in `y` on the Sobolev scale
(`TauCeti.sectionClassicalPseudodifferentialOperators.continuous_sectionChartSobolevExtension`), and
the powers of a family that is continuous there are continuous
(`TauCeti.IsSectionClassicalElliptic.exists_continuous_negPow_posPow`). For the integer powers,
continuity holds in the topology of the local symbols itself
(`TauCeti.sectionClassicalPseudodifferentialOperators.continuous_zpow_of_continuous`).

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §10 (powers of an elliptic operator).
-/

public section

noncomputable section

open Bundle MeasureTheory OpenPartialHomeomorph
open scoped NNReal ContDiff Manifold Distributions InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [NeZero n]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] {hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1}
  {hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1}

/-- **Powers of continuous families of elliptic pseudodifferential operators.** On a compact
manifold modelled on `ℝⁿ`, `n ≠ 0`, let `P y : Γ(E) → Γ(E)` be elliptic classical pseudodifferential
operators of order `m > 0` that depend continuously on `y`, for the topology of the coefficient and
remainder seminorms of the local symbols, and whose realizations `A y` in `L²(E, μ)` are
self-adjoint with compact resolvent and strictly positive. For all real `s ≥ 0` and `r` there are
isomorphisms `L y : H^r(M; E) ≃ H^{r + s m}(M; E)` that extend the spectral powers `A_y^{-s}` from
smooth sections and whose inverses extend `A_y^s`, and both `L y` and `(L y)⁻¹` depend continuously
on `y` in the operator norm. -/
theorem IsSectionClassicalElliptic.exists_continuous_negPow_posPow_of_continuous {m : ℝ}
    (hm : 0 < m) {Y : Type*} [TopologicalSpace Y]
    {P : Y → sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := V)
      (F := E) m} (hP : Continuous P)
    (hPe : ∀ y, IsSectionClassicalElliptic m (P y).val)
    (hA : ∀ y, IsSelfAdjoint (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ
      he ψ t ρ hρ b hψ hρψ (P y).val hm.le))
    (h : ∀ y, (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (P y).val hm.le).HasCompactResolvent)
    (hpos : ∀ y (u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
        (P y).val hm.le).domain),
      0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
        (P y).val hm.le u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
    (hker : ∀ y, (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (P y).val hm.le).ker = ⊥) (s : ℝ≥0) (r : ℝ) :
    ∃ L : Y → sectionChartSobolevSpace he ψ t ρ hρ b r ≃L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m),
      (∀ y, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
        ContMDiffSection.toLp 2 μ v =
            (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y).val
              hm.le).negPow (hA y) (h y) s (ContMDiffSection.toLp 2 μ u) →
          L y (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
            toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) v) ∧
      (∀ y, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y).val
            hm.le).posPow (hA y) (h y) s
            ⟨_, (hA y).toLp_mem_domain_posPow_sectionChartSobolevRealization (h y) (hpos y)
              (P y).property (hker y) s u⟩ = ContMDiffSection.toLp 2 μ v →
          (L y).symm (toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) u) =
            toSectionChartSobolevSpace he ψ t ρ hρ b r v) ∧
      Continuous (fun y ↦ (L y : sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m))) ∧
      Continuous fun y ↦ ((L y).symm : sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) →L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b r) :=
  exists_continuous_negPow_posPow hm hA h hpos hker (fun y ↦ (P y).property) hPe
    (fun _ ↦ (sectionClassicalPseudodifferentialOperators.continuous_sectionChartSobolevExtension
      hψ hρψ le_rfl).comp hP) s r

end TauCeti
