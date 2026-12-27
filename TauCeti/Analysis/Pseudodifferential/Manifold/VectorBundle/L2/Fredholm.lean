/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Lp
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.L2
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.CompactOperator
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Fredholm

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
(`TauCeti.sectionChartSobolevExtension`), by
`TauCeti.sectionLpExtension_eq_comp_sectionChartSobolevExtension`. So both statements follow from
those on the Sobolev scale.

## Main results

* `TauCeti.sectionLpExtension_eq_comp_sectionChartSobolevExtension`: the extension to `L²` of an
  operator of order at most `0` is its extension to `H⁰`, under the isomorphisms `H⁰ ≃ L²`.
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

section Sobolev

variable {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)
  {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
  (t' : ι' → Trivialization W (π W F)) [∀ j, MemTrivializationAtlas (t' j)]
  (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet)
  (b' : Module.Basis κ' ℂ W)

/-- **The extension to `L²` is the extension to `H⁰`.** Let `P : Γ(E) → Γ(F)` be a classical
pseudodifferential operator of order `m ≤ 0` on a compact manifold. For any chart and frame data
that form partitions, the isomorphisms `H⁰(M; E) ≃ L²(E, μ)` and `H⁰(M; F) ≃ L²(F, μ)`
(`TauCeti.sectionChartSobolevSpaceZeroEquivLpSection`) carry the extension
`H⁰(M; E) → H⁰(M; F)` of `P` to its extension `L²(E, μ) → L²(F, μ)`. -/
theorem sectionLpExtension_eq_comp_sectionChartSobolevExtension
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) {m : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hm : m ≤ 0)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) :
    sectionLpExtension 2 μ P =
      (sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ :
          sectionChartSobolevSpace he' φ t' χ hχ b' 0 →L[ℂ] LpSection ℂ W F 2 μ) ∘L
        sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P 0 0 ∘L
          ((sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).symm :
            LpSection ℂ V E 2 μ →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b 0) := by
  refine (eq_sectionLpExtension hμ hP hm ENNReal.one_lt_two ENNReal.ofNat_ne_top _
    fun u ↦ ?_).symm
  simp [sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ
    (show (0 : ℝ) ≤ 0 - m by linarith)]

end Sobolev

/-- Chart and frame data of `E` and `F` that form partitions, together with isomorphisms
`Φ : H⁰(M; E) ≃ L²(E, μ)` and `Φ' : H⁰(M; F) ≃ L²(F, μ)` that carry the extension to `H⁰` of an
operator `P` of order `0` to its extension to `L²`. -/
private theorem exists_sectionLpExtension_eq_comp_sectionChartSobolevExtension
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators 0) :
    ∃ (N : ℕ) (c : Fin N → M)
      (ψ : ∀ i, 𝓓(⟨(chartAt (CoordinateSpace n) (c i)).target,
        (chartAt (CoordinateSpace n) (c i)).open_target⟩, ℝ))
      (ρ : Fin N → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
      (hρ : ∀ i, tsupport (ρ i) ⊆ (trivializationAt V E (c i)).baseSet)
      (N' : ℕ) (c' : Fin N' → M)
      (φ : ∀ j, 𝓓(⟨(chartAt (CoordinateSpace n) (c' j)).target,
        (chartAt (CoordinateSpace n) (c' j)).open_target⟩, ℝ))
      (χ : Fin N' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
      (hχ : ∀ j, tsupport (χ j) ⊆ (trivializationAt W F (c' j)).baseSet)
      (Φ : sectionChartSobolevSpace (fun i ↦ IsManifold.chart_mem_maximalAtlas (c i)) ψ
        (fun i ↦ trivializationAt V E (c i)) ρ hρ (Module.finBasis ℂ V) 0 ≃L[ℂ]
          LpSection ℂ V E 2 μ)
      (Φ' : sectionChartSobolevSpace (fun j ↦ IsManifold.chart_mem_maximalAtlas (c' j)) φ
        (fun j ↦ trivializationAt W F (c' j)) χ hχ (Module.finBasis ℂ W) 0 ≃L[ℂ]
          LpSection ℂ W F 2 μ),
      (∀ x, ∑ i, (chartAt (CoordinateSpace n) (c i)).cutoffPullback
        (IsManifold.chart_mem_maximalAtlas (c i)) (ψ i) 1 x = 1) ∧
      (∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((chartAt (CoordinateSpace n) (c i)).symm y) = 1) ∧
      (∀ x, ∑ j, (chartAt (CoordinateSpace n) (c' j)).cutoffPullback
        (IsManifold.chart_mem_maximalAtlas (c' j)) (φ j) 1 x = 1) ∧
      (∀ j, ∀ y ∈ tsupport (φ j), χ j ((chartAt (CoordinateSpace n) (c' j)).symm y) = 1) ∧
      sectionLpExtension 2 μ P = Φ'.toContinuousLinearMap ∘L
        sectionChartSobolevExtension _ ψ _ ρ hρ _ _ φ _ χ hχ _ P 0 0 ∘L
          Φ.symm.toContinuousLinearMap := by
  obtain ⟨N, c, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (F := V) (V := E)
  obtain ⟨N', c', φ, χ, hφ, hχ, hχφ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (F := W) (V := F)
  exact ⟨N, c, ψ, ρ, hρ, N', c', φ, χ, hχ, _, _, hψ, hρψ, hφ, hχφ,
    sectionLpExtension_eq_comp_sectionChartSobolevExtension _ ψ (fun i ↦ trivializationAt V E (c i))
      ρ hρ _ _ φ (fun j ↦ trivializationAt W F (c' j)) χ hχ _ hμ hP le_rfl hψ hρψ hφ hχφ⟩

/-- **Elliptic operators of order `0` are Fredholm on `L²`.** On a compact manifold, the extension
`L²(E, μ) → L²(F, μ)` of an elliptic classical pseudodifferential operator `P : Γ(E) → Γ(F)` of
order `0` is a Fredholm operator. -/
theorem IsSectionClassicalElliptic.isFredholm_sectionLpExtension
    (hPe : IsSectionClassicalElliptic 0 P) (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators 0) :
    (sectionLpExtension 2 μ P).IsFredholm := by
  obtain ⟨_, c, _, _, hρ, _, c', _, _, hχ, Φ, Φ', hψ, hρψ, hφ, hχφ, h⟩ :=
    exists_sectionLpExtension_eq_comp_sectionChartSobolevExtension hμ hP
  have hL := hPe.isFredholm_sectionChartSobolevExtension (t := fun i ↦ trivializationAt V E (c i))
    (t' := fun j ↦ trivializationAt W F (c' j)) (hρ := hρ) (hχ := hχ)
    (b := Module.finBasis ℂ V) (b' := Module.finBasis ℂ W) hP hψ hρψ hφ hχφ 0
  rw [sub_zero] at hL
  rw [h]
  exact (hL.comp_equiv _).equiv_comp _

/-- **Compactness on `L²` and the principal symbol.** On a compact manifold, the extension
`L²(E, μ) → L²(F, μ)` of a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `0` is
compact if and only if the principal symbol `σ₀(P)` vanishes. -/
theorem isCompactOperator_sectionLpExtension_iff
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators 0) :
    IsCompactOperator (sectionLpExtension 2 μ P) ↔
      ∀ x ξ, sectionClassicalPrincipalSymbol 0 P x ξ = 0 := by
  obtain ⟨_, c, _, _, hρ, _, c', _, _, hχ, Φ, Φ', hψ, hρψ, hφ, hχφ, h⟩ :=
    exists_sectionLpExtension_eq_comp_sectionChartSobolevExtension hμ hP
  have hL := isCompactOperator_sectionChartSobolevExtension_iff
    (t := fun i ↦ trivializationAt V E (c i)) (t' := fun j ↦ trivializationAt W F (c' j))
    (hρ := hρ) (hχ := hχ) (b := Module.finBasis ℂ V) (b' := Module.finBasis ℂ W) hP hψ hρψ hφ hχφ 0
  rw [sub_zero] at hL
  rw [← hL, h]
  refine ⟨fun hK ↦ ?_, fun hK ↦ (hK.comp_clm _).clm_comp _⟩
  -- Undo the two isomorphisms.
  convert (hK.comp_clm Φ.toContinuousLinearMap).clm_comp Φ'.symm.toContinuousLinearMap using 1
  ext1 f
  simp

end TauCeti
