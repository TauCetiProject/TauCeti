/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.CompactOperator
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Smoothing
import TauCeti.Analysis.Pseudodifferential.Manifold.SmoothKernel
import TauCeti.Analysis.Sobolev.BesselPotential.Duality
import TauCeti.Analysis.Sobolev.BesselPotential.RankOneApproximation

/-!
# Compact operators between Sobolev spaces of sections as limits of pseudodifferential operators

Let `E` and `F` be smooth complex vector bundles with finite-dimensional model fibres over a
compact manifold `M` modelled on `ℝⁿ`, with Sobolev spaces `H^s(M; E)` and `H^q(M; F)` defined
through chart and frame data (`TauCeti.sectionChartSobolevSpace`). An operator `Γ(E) → Γ(F)` of
order `-∞` extends to a compact operator `H^s(M; E) → H^q(M; F)` for all real `s` and `q`. This
file proves that these extensions are dense in the compact operators in operator norm:

* a bounded operator `H^s(M; E) → H^q(M; F)` is compact if and only if it is an operator-norm limit
  of extensions of operators of order `-∞`
  (`TauCeti.isCompactOperator_iff_mem_closure_sectionSmoothingPseudodifferentialOperators`);
* a bounded operator `H^s(M; E) → H^{s - m}(M; F)` is compact if and only if it is an operator-norm
  limit of extensions of classical pseudodifferential operators `P` of order `m` with principal
  symbol `σ_m(P) = 0`
  (`TauCeti.isCompactOperator_iff_mem_closure_sectionClassicalPrincipalSymbol_eq_zero`).

With `TauCeti.isCompactOperator_sectionChartSobolevExtension_iff`, which says that a single
pseudodifferential operator of order `m` is compact `H^s(M; E) → H^{s - m}(M; F)` exactly when its
principal symbol vanishes, this describes the compact operators in the norm closure of the
operators of order `m`: they are all the compact operators, and they form the closure of the
kernel of the principal symbol. Neither statement refers to a metric on the bundles or to a measure
on `M`.

The argument is that for functions
(`TauCeti.isCompactOperator_iff_mem_closure_smoothingPseudodifferentialOperators`): the functionals
`x ↦ ⟪c, x_{(i, k)}⟫_{L²}`, for a Schwartz function `c` and the component `x_{(i, k)} ∈ H^s(ℝⁿ)` of
`x ∈ H^s(M; E)`, separate the points of `H^s(M; E)`, and for a smooth section `w` of `F` the
rank-one operator `u ↦ ⟪c, u_{(i, k)}⟫_{L²} w` has order `-∞`. By
`IsCompactOperator.mem_closure_rangeClosureExtension_of_inner_toLp_smul` every compact operator is
then a limit of extensions of operators of order `-∞`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators I*, Ann. of Math. 87 (1968),
  (5.2) (on a compact manifold, the norm closure of the operators of order `m` between bundles, the
  operators with vanishing principal symbol and the compact operators `H^s → H^{s - m}`).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 (operators of
  order `-∞` and their smooth kernels).
-/

public section

open Bundle OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ι κ ν μ : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ]
  {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : κ → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis ι ℂ V}
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ν → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis μ ℂ W}

/-- **Compact operators between Sobolev spaces are the limits of the operators of order `-∞`.**
Let the chart and frame data defining `H^s(M; E)` form a partition: the chart cutoffs read on `M`
add up to `1`, which forces `M` to be compact, and the frame cutoffs equal `1` over them. Then for
all real `s` and `q` the compact operators `H^s(M; E) → H^q(M; F)` are exactly the operator-norm
limits of extensions of operators `Γ(E) → Γ(F)` of order `-∞`. -/
theorem isCompactOperator_iff_mem_closure_sectionSmoothingPseudodifferentialOperators
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) {s q : ℝ}
    {T : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
      sectionChartSobolevSpace he' φ t' χ hχ b' q} :
    IsCompactOperator T ↔
      T ∈ closure ((fun Q ↦ sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' Q s q) ''
        ((sectionSmoothingPseudodifferentialOperators : Submodule ℂ
          (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)) :
            Set _)) := by
  have := compactSpace_of_forall_sum_cutoffPullback_eq_one he ψ hψ
  refine ⟨fun hT ↦ ?_, fun hT ↦ closure_minimal ?_ isClosed_setOfPred_isCompactOperator hT⟩
  · refine hT.mem_closure_rangeClosureExtension_of_inner_toLp_smul fun ⟨i, k⟩ c w ↦ ?_
    -- The operator `u ↦ ⟪c, u_{(i, k)}⟫ w` is `u ↦ A (ρᵢ b_k*(tᵢ u)) w` for the scalar operator
    -- `A f = ⟪c, ψᵢ · (f ∘ eᵢ⁻¹)⟫` of order `-∞`.
    obtain ⟨A, hA, hAu⟩ :=
      exists_mem_smoothingPseudodifferentialOperators_apply_eq_integral_inner_smul (he i)
        (ψ i) c 1
    refine ⟨_,
      toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionSmoothingPseudodifferentialOperators
        hA (t i) (ρ i) (hρ i) (b.coord k).toContinuousLinearMap w, fun u ↦ ?_⟩
    rw [sectionChartReading_apply, SchwartzMap.inner_toLp_toBesselPotentialSpaceCLM_neg,
      LinearMap.comp_apply, LinearMap.comp_apply, hAu, map_smul, LinearMap.restrictScalars_apply,
      LinearMap.toSpanSingleton_apply, one_smul]
  · rintro _ ⟨Q, hQ, rfl⟩
    exact isCompactOperator_sectionChartSobolevExtension_of_mem
      (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
        (s - q - 1) hQ) hψ hρψ (by linarith)

/-- **Compact operators are the limits of the operators with vanishing principal symbol.** Let the
chart and frame data defining `H^s(M; E)` form a partition. For all real `m` and `s` the compact
operators `H^s(M; E) → H^{s - m}(M; F)` are exactly the operator-norm limits of extensions of
classical pseudodifferential operators `P : Γ(E) → Γ(F)` of order `m` with `σ_m(P) = 0`. -/
theorem isCompactOperator_iff_mem_closure_sectionClassicalPrincipalSymbol_eq_zero
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) {m s : ℝ}
    {T : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
      sectionChartSobolevSpace he' φ t' χ hχ b' (s - m)} :
    IsCompactOperator T ↔
      T ∈ closure ((fun P ↦
        sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)) ''
        {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ |
          P ∈ sectionClassicalPseudodifferentialOperators m ∧
            ∀ x ξ, sectionClassicalPrincipalSymbol m P x ξ = 0}) := by
  refine ⟨fun hT ↦ ?_, fun hT ↦ closure_minimal ?_ isClosed_setOfPred_isCompactOperator hT⟩
  · refine closure_mono (Set.image_mono fun Q hQ ↦ ?_)
      ((isCompactOperator_iff_mem_closure_sectionSmoothingPseudodifferentialOperators hψ hρψ).1 hT)
    have hQm (m : ℝ) :=
      sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
        m hQ
    exact ⟨hQm m, (sectionClassicalPrincipalSymbol_eq_zero_iff (hQm m)).2 (hQm (m - 1))⟩
  · rintro _ ⟨P, ⟨hP, hσ⟩, rfl⟩
    exact isCompactOperator_sectionChartSobolevExtension_of_sectionClassicalPrincipalSymbol_eq_zero
      hP hψ hρψ hσ s

end TauCeti
