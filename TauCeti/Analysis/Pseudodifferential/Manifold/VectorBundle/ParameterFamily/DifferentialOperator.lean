/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ParameterFamily
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.DifferentialOperator

/-!
# Powers of smooth families of elliptic differential operators

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, and `E` a smooth complex vector bundle over `M` with finite-dimensional model fibre whose
fibres carry Hermitian inner products with continuous norms. Let `P p : Γ(E) → Γ(E)` be differential
operators of order `m > 0` depending smoothly on a parameter `p` of a real normed space `Q`, in the
sense that the sections `P p u` are jointly smooth in `p` and the point of `M` for every smooth
section `u`: these are the operators whose coefficients are jointly smooth. Let `c : Y → Q` be a
continuous family of parameters, for instance the inclusion of a compact set of parameters, such
that each `P (c y)` is elliptic and its realization `A y` in `L²(E, μ)`, with domain `H^m(M; E)`
(`TauCeti.sectionChartSobolevRealization`), is self-adjoint with compact resolvent and strictly
positive.

This file shows that the spectral powers `A_y^{-s}` and `A_y^s`, `s ≥ 0`, extend from smooth
sections to isomorphisms `H^r(M; E) ≃ H^{r + s m}(M; E)` and their inverses, for every real `r`, and
that both depend continuously on `y` in the operator norm
(`exists_continuous_negPow_posPow_of_mem_differentialOperators` in the namespace
`TauCeti.IsSectionClassicalElliptic`). The operators `P p` are continuous in `p` on the Sobolev
scale (`TauCeti.continuous_sectionChartSobolevExtension_of_mem_differentialOperators`), and the
powers of a continuous family are continuous
(`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ParameterFamily`).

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

/-- **Powers of smooth families of elliptic differential operators.** On a compact manifold, let
`P p : Γ(E) → Γ(E)` be differential operators of order at most `m`, `m > 0`, depending smoothly on a
parameter `p` of a real normed space: for every smooth section `u` the sections `P p u` are jointly
smooth in `p` and the point of `M`. Let `c` be a continuous map from a topological space `Y` to the
parameters such that every `P (c y)` is elliptic of order `m` and its realization `A y` in
`L²(E, μ)` is self-adjoint with compact resolvent and strictly positive. For all real `s ≥ 0` and
`r` there are isomorphisms `L y : H^r(M; E) ≃ H^{r + s m}(M; E)` that extend the spectral powers
`A_y^{-s}` from smooth sections and whose inverses extend `A_y^s`, and both `L y` and `(L y)⁻¹`
depend continuously on `y` in the operator norm. -/
theorem IsSectionClassicalElliptic.exists_continuous_negPow_posPow_of_mem_differentialOperators
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {m : ℕ} (hm : 0 < (m : ℝ))
    {P : Q → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : ∀ p, P p ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ m)
    (hPs : ∀ u, ContMDiff (𝓘(ℝ, Q).prod 𝓘(ℝ, CoordinateSpace n))
      (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V)) ∞ fun q : Q × M ↦ TotalSpace.mk' V q.2 (P q.1 u q.2))
    {Y : Type*} [TopologicalSpace Y] {c : Y → Q} (hc : Continuous c)
    (hPe : ∀ y, IsSectionClassicalElliptic m (P (c y)))
    (hA : ∀ y, IsSelfAdjoint (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ
      he ψ t ρ hρ b hψ hρψ (P (c y)) hm.le))
    (h : ∀ y, (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (P (c y)) hm.le).HasCompactResolvent)
    (hpos : ∀ y (u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
        (P (c y)) hm.le).domain),
      0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
        (P (c y)) hm.le u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
    (hker : ∀ y, (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (P (c y)) hm.le).ker = ⊥) (s : ℝ≥0) (r : ℝ) :
    ∃ L : Y → sectionChartSobolevSpace he ψ t ρ hρ b r ≃L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m),
      (∀ y, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
        ContMDiffSection.toLp 2 μ v =
            (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P (c y))
              hm.le).negPow (hA y) (h y) s (ContMDiffSection.toLp 2 μ u) →
          L y (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
            toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) v) ∧
      (∀ y, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P (c y))
            hm.le).posPow (hA y) (h y) s
            ⟨_, (hA y).toLp_mem_domain_posPow_sectionChartSobolevRealization (h y) (hpos y)
              (mem_sectionClassicalPseudodifferentialOperators_of_mem_differentialOperators
                (hP (c y))) (hker y) s u⟩ = ContMDiffSection.toLp 2 μ v →
          (L y).symm (toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) u) =
            toSectionChartSobolevSpace he ψ t ρ hρ b r v) ∧
      Continuous (fun y ↦ (L y : sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m))) ∧
      Continuous fun y ↦ ((L y).symm : sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) →L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b r) := by
  have hP' (y : Y) := mem_sectionClassicalPseudodifferentialOperators_of_mem_differentialOperators
    (hP (c y))
  have hcont (r : ℝ) : Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b
      he ψ t ρ hρ b (P (c y)) r (r - m) :=
    (continuous_sectionChartSobolevExtension_of_mem_differentialOperators hP hPs hψ hρψ le_rfl).comp
      hc
  choose L hL _ using fun y ↦
    (hPe y).existsUnique_continuousLinearEquiv_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow hm
      (hA y) (h y) (hpos y) (hker y) (hP' y) s r
  exact ⟨L, fun y ↦ (hL y).1, fun y ↦ (hL y).2,
    continuous_of_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow hm hA h hpos hker hP' hPe hcont s
      r _ fun y ↦ (hL y).1,
    continuous_of_toSectionChartSobolevSpace_eq_of_toLp_eq_posPow hm hA h hpos hker hP' hPe hcont s
      r _ fun y ↦ (hL y).2⟩

end TauCeti
