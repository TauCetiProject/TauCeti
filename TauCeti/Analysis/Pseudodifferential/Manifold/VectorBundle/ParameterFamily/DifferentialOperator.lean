/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Topology
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ParameterFamily
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.DifferentialOperator

/-!
# Powers of continuous families of elliptic differential operators

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, and `E` a smooth complex vector bundle over `M` with finite-dimensional model fibre whose
fibres carry Hermitian inner products with continuous norms. Let `P y : Γ(E) → Γ(E)` be elliptic
differential operators of order `m > 0` indexed by a topological space `Y`, for instance a compact
set of parameters, such that for every smooth section `u` the sections `P y u` depend continuously
on `y` in the `C^∞` topology `ContMDiffSection.frameTopology`: these are the operators whose
coefficients depend continuously on `y` in the `C^∞` topology. Suppose that the realization `A y` of
`P y` in `L²(E, μ)`, with domain `H^m(M; E)` (`TauCeti.sectionChartSobolevRealization`), is
self-adjoint with compact resolvent and strictly positive.

This file shows that the spectral powers `A_y^{-s}` and `A_y^s`, `s ≥ 0`, extend from smooth
sections to isomorphisms `H^r(M; E) ≃ H^{r + s m}(M; E)` and their inverses, for every real `r`, and
that both depend continuously on `y` in the operator norm
(`exists_continuous_negPow_posPow_of_mem_differentialOperators` in the namespace
`TauCeti.IsSectionClassicalElliptic`). The operators `P y` are continuous in `y` on the Sobolev
scale by
`TauCeti.continuous_sectionChartSobolevExtension_of_mem_differentialOperators_of_continuous_apply`,
and the powers of a continuous family are continuous
(`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ParameterFamily`).

The hypothesis holds for `P y = Q (c y)` when the operators `Q p` are smooth in a parameter `p` of a
manifold, in the sense that the sections `Q p u` are jointly smooth in `p` and the point of `M`, and
`c` is continuous (`ContMDiffSection.continuous_frameTopology_of_contMDiff`).

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §10 (powers of an elliptic operator).
-/

public section

noncomputable section

open Bundle ContMDiffSection MeasureTheory OpenPartialHomeomorph TopologicalSpace
open scoped NNReal ContDiff Manifold Distributions InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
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

/-- **Powers of continuous families of elliptic differential operators.** On a compact manifold, let
`P y : Γ(E) → Γ(E)` be differential operators of order at most `m`, `m > 0`, indexed by a
topological space, such that for every smooth section `u` the sections `P y u` depend continuously
on `y` in the `C^∞` topology `ContMDiffSection.frameTopology` of a covering family of smooth frames.
Suppose that every `P y` is elliptic of order `m` and its realization `A y` in `L²(E, μ)` is
self-adjoint with compact resolvent and strictly positive. For all real `s ≥ 0` and `r` there are
isomorphisms `L y : H^r(M; E) ≃ H^{r + s m}(M; E)` that extend the spectral powers `A_y^{-s}` from
smooth sections and whose inverses extend `A_y^s`, and both `L y` and `(L y)⁻¹` depend continuously
on `y` in the operator norm. -/
theorem IsSectionClassicalElliptic.exists_continuous_negPow_posPow_of_mem_differentialOperators
    {Y : Type*} [TopologicalSpace Y] {m : ℕ} (hm : 0 < (m : ℝ))
    {P : Y → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : ∀ y, P y ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ m)
    {o : Type*} (f : o → Trivialization V (π V E)) [∀ j, MemTrivializationAtlas (f j)]
    (U : o → Opens M) (hU : ∀ j, (U j : Set M) ⊆ (f j).baseSet) (hcover : ∀ x, ∃ j, x ∈ U j)
    (hPc : letI := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU
      ∀ u, Continuous fun y ↦ P y u)
    (hPe : ∀ y, IsSectionClassicalElliptic m (P y))
    (hA : ∀ y, IsSelfAdjoint (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ
      he ψ t ρ hρ b hψ hρψ (P y) hm.le))
    (h : ∀ y, (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (P y) hm.le).HasCompactResolvent)
    (hpos : ∀ y (u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
        (P y) hm.le).domain),
      0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
        (P y) hm.le u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
    (hker : ∀ y, (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (P y) hm.le).ker = ⊥) (s : ℝ≥0) (r : ℝ) :
    ∃ L : Y → sectionChartSobolevSpace he ψ t ρ hρ b r ≃L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m),
      (∀ y, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
        ContMDiffSection.toLp 2 μ v =
            (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
              hm.le).negPow (hA y) (h y) s (ContMDiffSection.toLp 2 μ u) →
          L y (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
            toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) v) ∧
      (∀ y, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
            hm.le).posPow (hA y) (h y) s
            ⟨_, (hA y).toLp_mem_domain_posPow_sectionChartSobolevRealization (h y) (hpos y)
              (mem_sectionClassicalPseudodifferentialOperators_of_mem_differentialOperators
                (hP y)) (hker y) s u⟩ = ContMDiffSection.toLp 2 μ v →
          (L y).symm (toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) u) =
            toSectionChartSobolevSpace he ψ t ρ hρ b r v) ∧
      Continuous (fun y ↦ (L y : sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m))) ∧
      Continuous fun y ↦ ((L y).symm : sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) →L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b r) :=
  exists_continuous_negPow_posPow hm hA h hpos hker
    (fun y ↦ mem_sectionClassicalPseudodifferentialOperators_of_mem_differentialOperators (hP y))
    hPe (fun _ ↦
      continuous_sectionChartSobolevExtension_of_mem_differentialOperators_of_continuous_apply hP
        f U hU hcover hPc hψ hρψ le_rfl) s r

end TauCeti
