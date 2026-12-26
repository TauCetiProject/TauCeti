/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Lp
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.CompactOperator
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Fredholm
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.L2

/-!
# Fredholm and compact pseudodifferential operators of order `0` on `L²`

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure with a smooth positive density
(`TauCeti.HasSmoothPositiveDensity`), and `E`, `F` smooth complex vector bundles of finite rank
whose fibres carry Hermitian inner products with continuous norms (`TauCeti.ContinuousFiberNorm`).
A classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `0` extends to a bounded operator
`L²(E, μ) → L²(F, μ)` (`TauCeti.sectionLpExtension`). This file shows that the extension is Fredholm
if `P` is elliptic, and compact exactly when the principal symbol of `P` vanishes.

Under the identifications `H⁰ = L²` (`TauCeti.sectionChartSobolevSpaceZeroEquivLpSection`) the
extension is the operator `H⁰(M; E) → H⁰(M; F)` induced by `P`
(`TauCeti.sectionChartSobolevExtension`), so both statements follow from those on the Sobolev scale.

## Main results

* `TauCeti.IsSectionClassicalElliptic.isFredholm_sectionLpExtension`: the extension to `L²` of an
  elliptic operator of order `0` is Fredholm.
* `TauCeti.isCompactOperator_sectionLpExtension_iff`: the extension to `L²` of an operator of order
  `0` is compact exactly when its principal symbol vanishes.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 and §19.2.
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold Distributions

namespace TauCeti

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

/-- Under the identifications `H⁰ = L²`, the extension of an operator of order `0` to `L²` is its
extension `H⁰(M; E) → H⁰(M; F)`, so the criteria for the latter to be Fredholm or compact apply. -/
private theorem isFredholm_and_isCompactOperator_sectionLpExtension
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators 0) :
    (IsSectionClassicalElliptic 0 P → (sectionLpExtension 2 μ P).IsFredholm) ∧
      (IsCompactOperator (sectionLpExtension 2 μ P) ↔
        ∀ x ξ, sectionClassicalPrincipalSymbol 0 P x ξ = 0) := by
  obtain ⟨_, c, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (F := V) (V := E)
  obtain ⟨_, c', φ, χ, hφ, hχ, hχφ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (F := W) (V := F)
  let Φ := sectionChartSobolevSpaceZeroEquivLpSection μ
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (c i)) ψ (fun i ↦ trivializationAt V E (c i)) ρ hρ
    (Module.finBasis ℂ V) hμ hψ hρψ
  let Φ' := sectionChartSobolevSpaceZeroEquivLpSection μ
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (c' i)) φ (fun i ↦ trivializationAt W F (c' i)) χ hχ
    (Module.finBasis ℂ W) hμ hφ hχφ
  let L := sectionChartSobolevExtension (fun i ↦ IsManifold.chart_mem_maximalAtlas (c i)) ψ
    (fun i ↦ trivializationAt V E (c i)) ρ hρ (Module.finBasis ℂ V)
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (c' i)) φ (fun i ↦ trivializationAt W F (c' i)) χ hχ
    (Module.finBasis ℂ W) P 0 0
  have h : sectionLpExtension 2 μ P =
      (Φ' : _ →L[ℂ] LpSection ℂ W F 2 μ) ∘L L ∘L (Φ.symm : LpSection ℂ V E 2 μ →L[ℂ] _) := by
    refine (eq_sectionLpExtension hμ hP le_rfl ENNReal.one_lt_two ENNReal.ofNat_ne_top _
      fun u ↦ ?_).symm
    simp [L, Φ, Φ', sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ
      (sub_zero (0 : ℝ)).ge]
  refine ⟨fun hPe ↦ ?_, ?_⟩
  · have hL := hPe.isFredholm_sectionChartSobolevExtension hP (b := Module.finBasis ℂ V)
      (b' := Module.finBasis ℂ W) (hρ := hρ) (hχ := hχ) hψ hρψ hφ hχφ 0
    rw [sub_zero] at hL
    rw [h]
    exact (hL.comp_equiv Φ.symm).equiv_comp Φ'
  · have hL := isCompactOperator_sectionChartSobolevExtension_iff (b := Module.finBasis ℂ V)
      (b' := Module.finBasis ℂ W) (hρ := hρ) (hχ := hχ) hP hψ hρψ hφ hχφ 0
    rw [sub_zero] at hL
    rw [← hL, h]
    refine ⟨fun hK ↦ ?_, fun hK ↦ (hK.comp_clm _).clm_comp _⟩
    convert (hK.comp_clm Φ.toContinuousLinearMap).clm_comp Φ'.symm.toContinuousLinearMap using 1
    ext1 f
    simp [L]

/-- **Elliptic operators of order `0` are Fredholm on `L²`.** On a compact manifold, the extension
`L²(E, μ) → L²(F, μ)` of an elliptic classical pseudodifferential operator `P : Γ(E) → Γ(F)` of
order `0` is a Fredholm operator. -/
theorem IsSectionClassicalElliptic.isFredholm_sectionLpExtension
    (hPe : IsSectionClassicalElliptic 0 P) (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators 0) :
    (sectionLpExtension 2 μ P).IsFredholm :=
  (isFredholm_and_isCompactOperator_sectionLpExtension hμ hP).1 hPe

/-- **Compactness on `L²` and the principal symbol.** On a compact manifold, the extension
`L²(E, μ) → L²(F, μ)` of a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `0` is
compact if and only if the principal symbol `σ₀(P)` vanishes. -/
theorem isCompactOperator_sectionLpExtension_iff
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators 0) :
    IsCompactOperator (sectionLpExtension 2 μ P) ↔
      ∀ x ξ, sectionClassicalPrincipalSymbol 0 P x ξ = 0 :=
  (isFredholm_and_isCompactOperator_sectionLpExtension hμ hP).2

end TauCeti
