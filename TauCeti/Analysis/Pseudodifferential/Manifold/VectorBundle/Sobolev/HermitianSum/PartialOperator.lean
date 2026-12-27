/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearPMap
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.HermitianSum

/-!
# Partial operators with Sobolev domains between orthogonal direct sums of bundles

Let `E₁`, `E₂`, `F₁` and `F₂` be Hermitian bundles over a compact manifold `M`, carrying a finite
measure `μ` with a smooth positive density, and let `K` be a partial operator from
`L²(E₁, μ) ⊕ L²(E₂, μ)` to `L²(F₁, μ) ⊕ L²(F₂, μ)` with a Sobolev space as its domain: for some
`s ≥ 0` and some bounded operator `T` on `H^s(M; E₁) × H^s(M; E₂)`, its graph consists of the pairs
`(([x], [y]), T (x, y))`. The Sobolev spaces of the two summands are together
that of `E₁ ⊕ E₂` (`TauCeti.sectionChartSobolevSpaceHermitianSumEquiv`), compatibly with the unitary
`L²(E₁ ⊕ E₂, μ) ≃ L²(E₁, μ) ⊕ L²(E₂, μ)` (`TauCeti.LpSection.hermitianSumEquiv`). So, between the
sections of the orthogonal sums, `K` is given by a bounded operator
`T' : H^s(M; E₁ ⊕ E₂) → L²(F₁ ⊕ F₂, μ)`, for any chart and frame data of `E₁ ⊕ E₂` whose chart
cutoffs add up to `1` and whose frame cutoffs are `1` over them
(`TauCeti.exists_forall_mem_graph_iff_hermitianSumEquiv`).

## Main results

* `TauCeti.exists_forall_mem_graph_iff_hermitianSumEquiv`: the operator `T'`, its relation to the
  graph of `K`, and its values on smooth sections.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces of sections of vector bundles over compact manifolds).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold Distributions

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] {hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ}
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
  {E₁ : M → Type*} [TopologicalSpace (TotalSpace V₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, InnerProductSpace ℂ (E₁ x)] [FiberBundle V₁ E₁] [VectorBundle ℝ V₁ E₁]
  [VectorBundle ℂ V₁ E₁] [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n)]
  [ContinuousFiberNorm V₁ E₁]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
  {E₂ : M → Type*} [TopologicalSpace (TotalSpace V₂ E₂)] [∀ x, NormedAddCommGroup (E₂ x)]
  [∀ x, InnerProductSpace ℂ (E₂ x)] [FiberBundle V₂ E₂] [VectorBundle ℝ V₂ E₂]
  [VectorBundle ℂ V₂ E₂] [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n)]
  [ContinuousFiberNorm V₂ E₂]
  {W₁ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℂ W₁]
  {F₁ : M → Type*} [TopologicalSpace (TotalSpace W₁ F₁)] [∀ x, NormedAddCommGroup (F₁ x)]
  [∀ x, InnerProductSpace ℂ (F₁ x)] [FiberBundle W₁ F₁] [VectorBundle ℂ W₁ F₁]
  [ContinuousFiberNorm W₁ F₁]
  {W₂ : Type*} [NormedAddCommGroup W₂] [NormedSpace ℂ W₂]
  {F₂ : M → Type*} [TopologicalSpace (TotalSpace W₂ F₂)] [∀ x, NormedAddCommGroup (F₂ x)]
  [∀ x, InnerProductSpace ℂ (F₂ x)] [FiberBundle W₂ F₂] [VectorBundle ℂ W₂ F₂]
  [ContinuousFiberNorm W₂ F₂]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization (V₁ × V₂) (π (V₁ × V₂) (HermitianSum ℂ E₁ E₂))}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis κ ℂ (V₁ × V₂)}
  {ι₁ κ₁ : Type*} [Fintype ι₁] [Fintype κ₁] {e₁ : ι₁ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he₁ : ∀ i, e₁ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ₁ : ∀ i, 𝓓(⟨(e₁ i).target, (e₁ i).open_target⟩, ℝ)} {t₁ : ι₁ → Trivialization V₁ (π V₁ E₁)}
  [∀ i, MemTrivializationAtlas (t₁ i)] {ρ₁ : ι₁ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ₁ : ∀ i, tsupport (ρ₁ i) ⊆ (t₁ i).baseSet} {b₁ : Module.Basis κ₁ ℂ V₁}
  {ι₂ κ₂ : Type*} [Fintype ι₂] [Fintype κ₂] {e₂ : ι₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he₂ : ∀ i, e₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ₂ : ∀ i, 𝓓(⟨(e₂ i).target, (e₂ i).open_target⟩, ℝ)} {t₂ : ι₂ → Trivialization V₂ (π V₂ E₂)}
  [∀ i, MemTrivializationAtlas (t₂ i)] {ρ₂ : ι₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ₂ : ∀ i, tsupport (ρ₂ i) ⊆ (t₂ i).baseSet} {b₂ : Module.Basis κ₂ ℂ V₂}
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  {hψ₁ : ∀ x, ∑ i, (e₁ i).cutoffPullback (he₁ i) (ψ₁ i) 1 x = 1}
  {hρψ₁ : ∀ i, ∀ y ∈ tsupport (ψ₁ i), ρ₁ i ((e₁ i).symm y) = 1}
  {hψ₂ : ∀ x, ∑ i, (e₂ i).cutoffPullback (he₂ i) (ψ₂ i) 1 x = 1}
  {hρψ₂ : ∀ i, ∀ y ∈ tsupport (ψ₂ i), ρ₂ i ((e₂ i).symm y) = 1}

/-- **Partial operators with Sobolev domains between orthogonal sums of bundles.** Let `μ` be a
finite measure on `M` with a smooth positive density, and let `K` be a partial operator from
`L²(E₁, μ) ⊕ L²(E₂, μ)` to `L²(F₁, μ) ⊕ L²(F₂, μ)` whose graph consists of the pairs
`(([x], [y]), T (x, y))`, for a bounded operator `T` on `H^s(M; E₁) × H^s(M; E₂)`, `s ≥ 0`. Then
there is a bounded operator `T' : H^s(M; E₁ ⊕ E₂) → L²(F₁ ⊕ F₂, μ)`, with the Sobolev space read in
any chart and frame data of `E₁ ⊕ E₂` whose chart cutoffs add up to `1` and whose frame cutoffs are
`1` over them, such that `[w] ↦ T' w` is `K` carried to the `L²`
sections of the orthogonal sums by `TauCeti.LpSection.hermitianSumEquiv`. It sends the class of a
smooth section `σ` to the section whose components are those of `T` on the classes of the components
of `σ`. -/
theorem exists_forall_mem_graph_iff_hermitianSumEquiv {s : ℝ} (hs : 0 ≤ s)
    {K : WithLp 2 (LpSection ℂ V₁ E₁ 2 μ × LpSection ℂ V₂ E₂ 2 μ) →ₗ.[ℂ]
      WithLp 2 (LpSection ℂ W₁ F₁ 2 μ × LpSection ℂ W₂ F₂ 2 μ)}
    (T : sectionChartSobolevSpace he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ s ×
        sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ s →L[ℂ]
      WithLp 2 (LpSection ℂ W₁ F₁ 2 μ × LpSection ℂ W₂ F₂ 2 μ))
    (hK : ∀ z w, (z, w) ∈ K.graph ↔
      ∃ x y, WithLp.toLp 2 (sectionChartSobolevToLpSection μ he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ hμ hψ₁ hρψ₁ hs x,
        sectionChartSobolevToLpSection μ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hμ hψ₂ hρψ₂ hs y) = z ∧
          T (x, y) = w) :
    ∃ T' : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
        LpSection ℂ (W₁ × W₂) (HermitianSum ℂ F₁ F₂) 2 μ,
      (∀ z w, (z, w) ∈ K.graph ↔ ∃ x,
        LpSection.hermitianSumEquiv
            (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hs x) = z ∧
          LpSection.hermitianSumEquiv (T' x) = w) ∧
      ∀ σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁ × V₂, HermitianSum ℂ E₁ E₂⟯,
        LpSection.hermitianSumEquiv (T' (toSectionChartSobolevSpace he ψ t ρ hρ b s σ)) =
          T (toSectionChartSobolevSpace he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ s
              (HermitianSum.fstLinearMap E₁ E₂ V₁ V₂ 𝓘(ℝ, CoordinateSpace n) ∞ σ), 0) +
            T (0, toSectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ s
              (HermitianSum.sndLinearMap E₁ E₂ V₁ V₂ 𝓘(ℝ, CoordinateSpace n) ∞ σ)) := by
  let U := sectionChartSobolevSpaceHermitianSumEquiv he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂
    hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ s
  have hJ := hermitianSumEquiv_sectionChartSobolevToLpSection he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂
    ψ₂ t₂ ρ₂ hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ μ hμ hs
  let T' := LpSection.hermitianSumEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
    U.toContinuousLinearMap
  have hT' : ∀ x, LpSection.hermitianSumEquiv (T' x) = T (U x) := fun x ↦ by
    simp only [T', ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.apply_symm_apply]
  refine ⟨T', fun z w ↦ (hK z w).trans ⟨?_, ?_⟩, fun σ ↦ ?_⟩
  · rintro ⟨x, y, hx, hy⟩
    refine ⟨U.symm (x, y), ?_, ?_⟩
    · rw [hJ, U.apply_symm_apply, hx]
    · rw [hT', U.apply_symm_apply, hy]
  · rintro ⟨x, hx, hy⟩
    exact ⟨(U x).1, (U x).2, (hJ x).symm.trans hx, (hT' x).symm.trans hy⟩
  · rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, hT',
      sectionChartSobolevSpaceHermitianSumEquiv_toSectionChartSobolevSpace he ψ t ρ hρ b he₁ ψ₁ t₁
        ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ s σ]

end TauCeti
