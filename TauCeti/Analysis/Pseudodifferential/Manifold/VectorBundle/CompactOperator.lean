/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Pseudodifferential.CompactOperator
import TauCeti.Geometry.Manifold.BumpFunction

/-!
# Compact pseudodifferential operators between vector bundles on a compact manifold

Let `M` be a manifold modelled on `ℝⁿ` and `E`, `F` smooth complex vector bundles over `M` with
finite-dimensional model fibres, with Sobolev spaces `H^s(M; E)` and `H^q(M; F)` defined through
chart and frame data whose cutoffs add up to `1` (`TauCeti.sectionChartSobolevSpace`), which
forces `M` to be compact. A classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m`
(`TauCeti.sectionClassicalPseudodifferentialOperators`) extends to a bounded operator
`H^s(M; E) → H^{s - m}(M; F)` (`TauCeti.sectionChartSobolevExtension`). This file proves that this
extension is **compact exactly when the principal symbol `σ_m(P)` vanishes**
(`TauCeti.isCompactOperator_sectionChartSobolevExtension_iff`), for every real `s`. Equivalently,
by `TauCeti.sectionClassicalPrincipalSymbol_eq_zero_iff`, the operators of order `m` that are
compact `H^s(M; E) → H^{s - m}(M; F)` are those of order `m - 1`. This is the bundle form of
`TauCeti.isCompactOperator_chartSobolevExtension_iff` for functions.

* If `σ_m(P) = 0`, then `P` has order `m - 1`, and Rellich's theorem makes its extension compact
  (`TauCeti.isCompactOperator_sectionChartSobolevExtension_of_mem`).
* Conversely, suppose the extension `T` is compact, and let `x ∈ M`. The principal symbol at `x`
  is read off from the matrix entries `A = χ ℓ(t' (P (· ψ t⁻¹ v)))` of `P` in the preferred frames
  at `x`, for cutoffs `ψ`, `χ` equal to `1` at `x`
  (`TauCeti.sectionClassicalPrincipalSymbol_eq_iff`).
  In the preferred chart `c` at `x`, with a cutoff `θ` equal to `1` at `c x`, the chart compression
  `u ↦ θ · (A ((θ u) ∘ c)) ∘ c⁻¹` of the scalar operator `A` is the quantization `Op(a)` of a
  classical symbol `a` with compact spatial support. Its extension
  `Op(a) : H^s(ℝⁿ) → H^{s - m}(ℝⁿ)` factors as the pullback `H^s(ℝⁿ) → H^s(M; E)`,
  `u ↦ ((θ u) ∘ c) ψ t⁻¹ v` (`TauCeti.sectionChartSobolevPullback`), then `T`, then the reading
  `H^{s - m}(M; F) → H^{s - m}(ℝⁿ)` of the frame coefficient `χ ℓ(t' ·)` through `θ`
  (`TauCeti.sectionChartSobolevReading`). So `Op(a)` is compact, and its principal symbol vanishes
  by the Euclidean theorem (`TauCeti.ClassicalSymbol.principal_eq_zero_of_isCompactOperator`). At
  `c x` that principal symbol is `θ(c x)² σ_m(A)(x, ξ) = σ_m(A)(x, ξ)`
  (`TauCeti.coefficient_principal_apply_eq_classicalPrincipalSymbol`), so every matrix entry of
  `σ_m(P)(x, ξ)` vanishes.

## Main results

* `TauCeti.sectionClassicalPrincipalSymbol_eq_zero_of_isCompactOperator`: if the extension
  `H^s(M; E) → H^{s - m}(M; F)` of `P` is compact, then `σ_m(P) = 0`.
* `isCompactOperator_sectionChartSobolevExtension_of_sectionClassicalPrincipalSymbol_eq_zero`:
  if `σ_m(P) = 0`, then the extension `H^s(M; E) → H^{s - m}(M; F)` is compact.
* `TauCeti.isCompactOperator_sectionChartSobolevExtension_iff`: the extension is compact if and
  only if `σ_m(P) = 0`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators I*, Ann. of Math. 87 (1968),
  (5.2) (on a compact manifold, the operators of order `m` between bundles with vanishing
  principal symbol are the compact ones `H^s → H^{s - m}`).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1
  (pseudodifferential operators between bundles through their matrix entries in local frames).
-/

public section

open Bundle OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions SchwartzMap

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
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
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

/-- **Compact operators have vanishing principal symbol.** Let `P : Γ(E) → Γ(F)` be a classical
pseudodifferential operator of order `m` between bundles, and let the chart and frame data
defining `H^s(M; E)` and `H^{s - m}(M; F)` form partitions: their chart cutoffs read on `M` add up
to `1`, and their frame cutoffs equal `1` over the chart cutoffs. If for some real `s` the
extension of `P` to `H^s(M; E) → H^{s - m}(M; F)` is a compact operator, then the principal symbol
`σ_m(P)` vanishes at every covector. -/
theorem sectionClassicalPrincipalSymbol_eq_zero_of_isCompactOperator
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) {s : ℝ}
    (hT : IsCompactOperator
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)))
    (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m P x ξ = 0 := by
  set c := chartAt (CoordinateSpace n) x
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M :=
    IsManifold.chart_mem_maximalAtlas x
  have hx : x ∈ c.source := mem_chart_source _ x
  -- A cutoff `θ` in `c` with `θ (c x) = 1`, and frame cutoffs `ψ₀`, `χ₀` equal to `1` near `x`.
  obtain ⟨θ, -, hθ⟩ := TestFunction.exists_tsupport_subset_apply_eq
    (Ω := ⟨c.target, c.open_target⟩) (n := ⊤) (c.open_target.mem_nhds (c.map_source hx))
    subset_rfl (1 : ℝ)
  set tE := trivializationAt V E x
  set tF := trivializationAt W F x
  obtain ⟨ψ₀, hψ₀, hψ₀x⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one (n := ∞)
    (I := 𝓘(ℝ, CoordinateSpace n)) (tE.open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt V E x))
  obtain ⟨χ₀, hχ₀, hχ₀x⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one (n := ∞)
    (I := 𝓘(ℝ, CoordinateSpace n)) (tF.open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt W F x))
  refine (sectionClassicalPrincipalSymbol_eq_iff hP tE ψ₀ hψ₀ tF χ₀ hχ₀
    (by simp [hψ₀x.self_of_nhds]) (by simp [hχ₀x.self_of_nhds]) ξ 0).2 fun v ℓ ↦ ?_
  rw [LinearMap.zero_apply, map_zero, map_zero, mul_zero]
  -- The matrix entry `A` of `P`, and the symbol `a` of its compression by `θ` in `c`.
  set A := sectionEntry tE ψ₀ hψ₀ v tF χ₀ hχ₀ ℓ P
  have hA : A ∈ classicalPseudodifferentialOperators m :=
    (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).2 tE ψ₀ hψ₀ v tF χ₀ hχ₀ ℓ
  obtain ⟨a, ha⟩ := (mem_classicalPseudodifferentialOperators_iff.1 hA).2 c hc θ θ
  have has := hasCompactSpatialSupport_of_eq_complexChartCompression hc ha
  -- `Op(a) : H^s(ℝⁿ) → H^{s - m}(ℝⁿ)` is the compact extension of `P` between the pullback along
  -- the frame section `ψ₀ tE⁻¹ v` and the reading of the frame coefficient `χ₀ ℓ(tF ·)`.
  have hfac : a.toSymbol.quantizeSobolev has s =
      sectionChartSobolevReading he' φ t' χ hχ b' hc θ tF χ₀ hχ₀ ℓ (s - m) ∘L
        sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m) ∘L
          sectionChartSobolevPullback he ψ t ρ hρ b hc θ (tE.cutoffFrameSection ψ₀ hψ₀ v) s := by
    refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      sectionChartSobolevPullback_toBesselPotentialSpaceCLM,
      sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ le_rfl,
      sectionChartSobolevReading_toSectionChartSobolevSpace he' φ t' χ hχ b' hc θ tF χ₀ hχ₀ ℓ hφ
        hχφ, has.quantizeSobolev_toBesselPotentialSpaceCLM]
    congr 1
    ext y
    rw [HasCompactSupport.toSchwartzMap_toFun, ha, complexChartCompression_apply,
      cutoffPushforwardSchwartz_apply, sectionEntry_apply_eq_cutoffFrameCoeff]
  have hcomp : IsCompactOperator (a.toSymbol.quantizeSobolev has s) := by
    rw [hfac]
    exact (hT.comp_clm _).clm_comp _
  have h := coefficient_principal_apply_eq_classicalPrincipalSymbol hA hc θ θ ha hx ξ
  rw [a.principal_eq_zero_of_isCompactOperator has hcomp, hθ] at h
  simpa using h.symm

/-- **Operators with vanishing principal symbol are compact.** Let `P : Γ(E) → Γ(F)` be a
classical pseudodifferential operator of order `m` between bundles whose principal symbol
`σ_m(P)` vanishes, and let the chart and frame data defining `H^s(M; E)` form a partition. Then
`P` has order `m - 1`, so for every real `s` its extension to `H^s(M; E) → H^{s - m}(M; F)` is a
compact operator, for any finite chart and frame data on `F`. -/
theorem isCompactOperator_sectionChartSobolevExtension_of_sectionClassicalPrincipalSymbol_eq_zero
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (h : ∀ x ξ, sectionClassicalPrincipalSymbol m P x ξ = 0) (s : ℝ) :
    IsCompactOperator
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)) :=
  isCompactOperator_sectionChartSobolevExtension_of_mem
    ((sectionClassicalPrincipalSymbol_eq_zero_iff hP).1 h) hψ hρψ (by linarith)

/-- **Compactness and the principal symbol.** On a compact manifold, with the Sobolev spaces of
chart and frame data on `E` and `F` forming partitions, the extension
`H^s(M; E) → H^{s - m}(M; F)` of a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of
order `m` is a compact operator if and only if the principal symbol `σ_m(P)` vanishes. In
particular this does not depend on `s`. -/
theorem isCompactOperator_sectionChartSobolevExtension_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    IsCompactOperator
        (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)) ↔
      ∀ x ξ, sectionClassicalPrincipalSymbol m P x ξ = 0 :=
  ⟨sectionClassicalPrincipalSymbol_eq_zero_of_isCompactOperator hP hψ hρψ hφ hχφ,
    fun h ↦
      isCompactOperator_sectionChartSobolevExtension_of_sectionClassicalPrincipalSymbol_eq_zero
        hP hψ hρψ h s⟩

end TauCeti
