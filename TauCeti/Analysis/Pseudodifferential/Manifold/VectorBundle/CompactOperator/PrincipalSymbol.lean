/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RangeClosure
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.CompactOperator.Closure
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Continuous
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.CompactOperator.EssentialNorm
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Approximation
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Extension

/-!
# The principal symbol on the norm closure of the operators of order `m`

Let `E` and `F` be smooth complex vector bundles of finite rank over a compact manifold `M`
modelled on `ℝⁿ`, and `m`, `s` real numbers. The classical pseudodifferential operators
`P : Γ(E) → Γ(F)` of order `m` extend to bounded operators `T_P : H^s(M; E) → H^{s - m}(M; F)`. Let
`𝒫^m_s` be the closure of the space of these extensions in the operator norm. This file extends the
principal symbol to `𝒫^m_s` and proves that

`0 → 𝒦(H^s(M; E), H^{s - m}(M; F)) → 𝒫^m_s → Σ^m(E, F) → 0`

is exact, where `𝒦` is the space of compact operators and `Σ^m(E, F)` that of the continuous
positively homogeneous `Hom(E, F)`-valued symbols of degree `m`
(`TauCeti.continuousSectionHomogeneousCotangentSymbols`). This is Atiyah and Singer's sequence
(5.2). It involves no metric on `M`, `E` or `F`.

The symbol extends since the readings of `σ_m(P)` over a compact set of positions and nonzero
frequencies are bounded by a multiple of `‖T_P‖`
(`TauCeti.exists_forall_norm_chartFrameReading_le_mul_norm_sectionChartSobolevExtension_sub`), and
the extended symbols are continuous as locally uniform limits of smooth ones. The kernel consists of
compact operators since the distance from `T_P` to the compact operators is bounded by a multiple of
the size of `σ_m(P)`
(`TauCeti.exists_forall_exists_isCompactOperator_norm_sectionChartSobolevExtension_sub_le`). By the
same estimate every symbol `σ_m(P)` is the symbol of an operator `T_P - K` whose norm is bounded by
its size. Every continuous homogeneous symbol is a limit of principal symbols `σ_m(P)`
(`TauCeti.exists_mem_forall_dist_chartFrameReading_lt`), so by successive approximation it is the
symbol of an operator in `𝒫^m_s`.

## Main definitions

* `TauCeti.sectionPseudodifferentialOperatorClosure`: the space `𝒫^m_s`, the
  `LinearMap.rangeClosure` of the linear map `P ↦ T_P`
  (`TauCeti.sectionChartSobolevExtensionLinearMap`).
* `TauCeti.closurePrincipalSymbol`: the principal symbol `𝒫^m_s → Σ^m(E, F)`.

## Main results

* `TauCeti.coe_closurePrincipalSymbol_toRangeClosure`: the extended symbol of `T_P` is `σ_m(P)`.
* `TauCeti.eq_closurePrincipalSymbol`: the extended symbol is the only linear map with continuous
  readings which sends `T_P` to `σ_m(P)`.
* `TauCeti.exists_forall_norm_chartFrameReading_closurePrincipalSymbol_le`: the readings of the
  symbol of `T` are bounded by the distance from `T` to any compact operator.
* `TauCeti.ker_closurePrincipalSymbol`: the kernel of the extended symbol is the space of compact
  operators.
* `TauCeti.closurePrincipalSymbol_surjective`: every continuous homogeneous symbol is the symbol of
  an operator in `𝒫^m_s`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.2).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

noncomputable section

open Bundle Set Metric
open scoped ContDiff Manifold Distributions Topology

namespace TauCeti

open Bundle.Trivialization (chartFrameDomain chartFrameReading
  tsupport_prod_sphere_subset_chartFrameDomain)

/-! ### The norm closure of the extensions -/

section LinearMap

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
  {ι κ ν τ : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype τ]
  {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) (t : κ → Trivialization V (π V E))
  [∀ i, MemTrivializationAtlas (t i)] (ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet) (b : Module.Basis ι ℂ V)
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)) (t' : ν → Trivialization W (π W F))
  [∀ j, MemTrivializationAtlas (t' j)] (χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet) (b' : Module.Basis τ ℂ W)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (m s : ℝ)

/-- **The norm closure of the operators of order `m`.** The closed subspace of the bounded operators
`H^s(M; E) → H^{s - m}(M; F)` formed by the operator-norm limits of extensions of classical
pseudodifferential operators `Γ(E) → Γ(F)` of order `m`. -/
abbrev sectionPseudodifferentialOperatorClosure :
    Submodule ℂ (sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
      sectionChartSobolevSpace he' φ t' χ hχ b' (s - m)) :=
  LinearMap.rangeClosure (𝕜 := ℂ) (H := sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
      sectionChartSobolevSpace he' φ t' χ hχ b' (s - m))
    (sectionChartSobolevExtensionLinearMap he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s)

/-- **Compact operators are limits of operators of order `m`.** For every real `m`, the compact
operators `H^s(M; E) → H^{s - m}(M; F)` lie in the operator-norm closure of the extensions of the
classical pseudodifferential operators of order `m`. -/
theorem compactOperator_le_sectionPseudodifferentialOperatorClosure :
    compactOperator (RingHom.id ℂ) (sectionChartSobolevSpace he ψ t ρ hρ b s)
        (sectionChartSobolevSpace he' φ t' χ hχ b' (s - m)) ≤
      sectionPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s := by
  intro K hK
  refine (LinearMap.mem_rangeClosure_iff _).2 (closure_mono ?_
    ((isCompactOperator_iff_mem_closure_sectionClassicalPrincipalSymbol_eq_zero hψ hρψ).1 hK))
  rintro _ ⟨P, hP, rfl⟩
  exact ⟨⟨P, hP.1⟩, rfl⟩

/-- The principal symbol map with values in the continuous homogeneous symbols. -/
private abbrev continuousPrincipalSymbolLinearMap :
    sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F) m
      →ₗ[ℂ] continuousSectionHomogeneousCotangentSymbols n V E W F m :=
  Submodule.inclusion
      sectionHomogeneousCotangentSymbols_le_continuousSectionHomogeneousCotangentSymbols ∘ₗ
    sectionClassicalPrincipalSymbolLinearMap n V E W F m

private theorem coe_continuousPrincipalSymbolLinearMap
    (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
      m) : (continuousPrincipalSymbolLinearMap m P).val = sectionClassicalPrincipalSymbol m P.val :=
  coe_sectionClassicalPrincipalSymbolLinearMap_apply P

end LinearMap

/-! ### The symbol of a limit -/

section Symbol

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ι κ ν τ : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype τ]
  {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) (t : κ → Trivialization V (π V E))
  [∀ i, MemTrivializationAtlas (t i)] (ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet) (b : Module.Basis ι ℂ V)
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)) (t' : ν → Trivialization W (π W F))
  [∀ j, MemTrivializationAtlas (t' j)] (χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet) (b' : Module.Basis τ ℂ W)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (m s : ℝ)

include hφ hχφ in
/-- The readings of the principal symbol are bounded by the norms of the extensions. -/
private theorem isReadingBounded_sectionChartSobolevExtensionLinearMap :
    IsReadingBounded (H := sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
        sectionChartSobolevSpace he' φ t' χ hχ b' (s - m))
      (sectionChartSobolevExtensionLinearMap he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s)
      (continuousPrincipalSymbolLinearMap (V := V) (E := E) (W := W) (F := F) m) := by
  refine isReadingBounded_iff.2 fun c hc t₀ _ t₀' _ Q hQt hQ ↦ ?_
  obtain ⟨C, -, hC⟩ :=
    exists_forall_norm_chartFrameReading_le_mul_norm_sectionChartSobolevExtension_sub (t := t)
    (hρ := hρ) (b := b) (t' := t') (hχ := hχ) (b' := b') hψ hρψ hφ hχφ m s hc t₀ t₀' hQ hQt
  refine ⟨C, fun P z hz ↦ ?_⟩
  have h := hC P P.property 0 isCompactOperator_zero z hz
  rwa [sub_zero, ← coe_continuousPrincipalSymbolLinearMap] at h

/-- **The principal symbol of a norm limit of operators of order `m`.** For chart and frame data on
`E` and `F` forming partitions, the linear map from the operator-norm closure of the extensions
`T_P : H^s(M; E) → H^{s - m}(M; F)` of the classical operators of order `m` to the continuous
positively homogeneous `Hom(E, F)`-valued symbols of degree `m` which extends `T_P ↦ σ_m(P)` by
continuity. -/
def closurePrincipalSymbol :
    sectionPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s
      →ₗ[ℂ] continuousSectionHomogeneousCotangentSymbols n V E W F m :=
  continuousSymbolExtension (isReadingBounded_sectionChartSobolevExtensionLinearMap he ψ t ρ hρ b
    he' φ t' χ hχ b' hψ hρψ hφ hχφ m s)

/-- The symbol of the extension `T_P` is the principal symbol `σ_m(P)`. -/
@[simp]
theorem coe_closurePrincipalSymbol_toRangeClosure
    (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
      m) :
    (closurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s
      (LinearMap.toRangeClosure (𝕜 := ℂ) (H := sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
          sectionChartSobolevSpace he' φ t' χ hχ b' (s - m))
        (sectionChartSobolevExtensionLinearMap he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s) P)).val =
      sectionClassicalPrincipalSymbol m P.val :=
  (congrArg Subtype.val (continuousSymbolExtension_toRangeClosure
    (isReadingBounded_sectionChartSobolevExtensionLinearMap he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ
      hφ hχφ m s) P)).trans (coe_continuousPrincipalSymbolLinearMap m P)

/-- The readings of the extended symbol depend continuously on the operator in the closure. -/
theorem continuous_chartFrameReading_closurePrincipalSymbol
    (c : OpenPartialHomeomorph M (CoordinateSpace n))
    (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
    (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
    (z : CoordinateSpace n × CoordinateSpace n) :
    Continuous fun T ↦ chartFrameReading t₀ t₀' c
      (closurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s T).val z :=
  continuous_chartFrameReading_continuousSymbolExtension _ c t₀ t₀' z

/-- **Uniqueness of the extended principal symbol.** A linear map from the closure of the operators
of order `m` to the continuous homogeneous symbols whose readings depend continuously on the
operator, and which sends every extension `T_P` to `σ_m(P)`, is the extended principal symbol. -/
theorem eq_closurePrincipalSymbol
    {τ : sectionPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s
      →ₗ[ℂ] continuousSectionHomogeneousCotangentSymbols n V E W F m}
    (hτ : ∀ c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M,
      ∀ (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
        (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀'] (z),
        Continuous fun T ↦ chartFrameReading t₀ t₀' c (τ T).val z)
    (hτσ : ∀ P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
        (F := F) m,
      (τ (LinearMap.toRangeClosure (𝕜 := ℂ) (H := sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
          sectionChartSobolevSpace he' φ t' χ hχ b' (s - m))
        (sectionChartSobolevExtensionLinearMap he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s) P)).val =
        sectionClassicalPrincipalSymbol m P.val) :
    τ = closurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s :=
  eq_continuousSymbolExtension _ hτ fun P ↦
    Subtype.ext ((hτσ P).trans (coe_continuousPrincipalSymbolLinearMap m P).symm)

variable {he ψ t ρ hρ b he' φ t' χ hχ b'}

/-- **The symbol is bounded by the distance to the compact operators.** Over a compact set of
positions and nonzero frequencies, the readings of the symbol of `T` are bounded by a constant times
`‖T - K‖`, for every `T` in the closure of the operators of order `m` and every compact `K`. -/
theorem exists_forall_norm_chartFrameReading_closurePrincipalSymbol_le
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
    (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
    {Q : Set (CoordinateSpace n × CoordinateSpace n)} (hQ : IsCompact Q)
    (hQt : Q ⊆ chartFrameDomain t₀ t₀' c) :
    ∃ C, 0 ≤ C ∧
      ∀ T : sectionPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s,
      ∀ K : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
        sectionChartSobolevSpace he' φ t' χ hχ b' (s - m), IsCompactOperator K → ∀ z ∈ Q,
      ‖chartFrameReading t₀ t₀' c
        (closurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s T).val z‖ ≤
          C * ‖T.val - K‖ := by
  obtain ⟨C, hC₀, hC⟩ :=
    exists_forall_norm_chartFrameReading_le_mul_norm_sectionChartSobolevExtension_sub (t := t)
    (hρ := hρ) (b := b) (t' := t') (hχ := hχ) (b' := b') hψ hρψ hφ hχφ m s hc t₀ t₀' hQ hQt
  refine ⟨C, hC₀, fun T K hK z hz ↦ norm_chartFrameReading_continuousSymbolExtension_le
    (isReadingBounded_sectionChartSobolevExtensionLinearMap he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ
      hφ hχφ m s) t₀ t₀' (fun P ↦ ?_) T⟩
  rw [coe_continuousPrincipalSymbolLinearMap]
  exact hC P P.property K hK z hz

/-- The symbol of a compact operator in the closure vanishes. -/
private theorem closurePrincipalSymbol_eq_zero_of_isCompactOperator
    {T : sectionPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s}
    (hT : IsCompactOperator T.val) :
    closurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s T = 0 := by
  obtain ⟨N, x, θ, hθ, hθT⟩ :=
    exists_sum_cutoffPullback_eq_one_and_image_subset_baseSet_inter (EM := CoordinateSpace n) V E
      W F
  have h₁ := mem_continuousSectionHomogeneousCotangentSymbols_iff.1
    (closurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s T).property
  have h₀ := mem_continuousSectionHomogeneousCotangentSymbols_iff.1
    (0 : continuousSectionHomogeneousCotangentSymbols n V E W F m).property
  refine Subtype.ext (eq_of_forall_chartFrameReading_eq
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (x i)) (fun i ↦ trivializationAt V E (x i))
    (fun i ↦ trivializationAt W F (x i)) hθ hθT h₁.1 h₀.1 h₁.2.1 h₀.2.1 fun i y hy η hη ↦ ?_)
  -- The reading at `(y, η)` is bounded by a multiple of `‖T - T‖`.
  obtain ⟨C, -, hC⟩ := exists_forall_norm_chartFrameReading_closurePrincipalSymbol_le hψ hρψ hφ hχφ
    m s (t := t) (hρ := hρ) (b := b) (t' := t') (hχ := hχ) (b' := b')
    (IsManifold.chart_mem_maximalAtlas (x i)) (trivializationAt V E (x i))
    (trivializationAt W F (x i)) ((θ i).hasCompactSupport.isCompact.prod (isCompact_sphere 0 1))
    (tsupport_prod_sphere_subset_chartFrameDomain (hθT i))
  have h := hC T T.val hT (y, η) ⟨hy, by simpa using hη⟩
  have h0 : ‖T.val - T.val‖ = 0 := by rw [sub_self]; exact ContinuousLinearMap.opNorm_zero
  rw [h0, mul_zero] at h
  exact (norm_le_zero_iff.1 h).trans (Bundle.Trivialization.chartFrameReading_zero _ _ _ _).symm

/-- **The kernel of the extended principal symbol** is the space of compact operators
`H^s(M; E) → H^{s - m}(M; F)`, all of which lie in the closure of the operators of order `m`
(`TauCeti.compactOperator_le_sectionPseudodifferentialOperatorClosure`). This is exactness of
Atiyah and Singer's sequence (5.2) in the middle. -/
theorem ker_closurePrincipalSymbol :
    LinearMap.ker (closurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s) =
      (compactOperator (RingHom.id ℂ) (sectionChartSobolevSpace he ψ t ρ hρ b s)
        (sectionChartSobolevSpace he' φ t' χ hχ b' (s - m))).comap
          (sectionPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m
            s).subtype := by
  refine le_antisymm (fun T hT ↦ ?_) fun T hT ↦
    closurePrincipalSymbol_eq_zero_of_isCompactOperator hψ hρψ hφ hχφ m s hT
  obtain ⟨N, x, θ, hθ, hθT⟩ :=
    exists_sum_cutoffPullback_eq_one_and_image_subset_baseSet_inter (EM := CoordinateSpace n) V E
      W F
  obtain ⟨C, -, hC⟩ :=
    exists_forall_exists_isCompactOperator_norm_sectionChartSobolevExtension_sub_le (t := t)
    (hρ := hρ) (b := b) (t' := t') (hχ := hχ) (b' := b') hψ hρψ hφ hχφ m s
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (x i)) (fun i ↦ trivializationAt V E (x i))
    (fun i ↦ trivializationAt W F (x i)) hθ hθT
  exact mem_of_continuousSymbolExtension_eq_zero (𝒦 := compactOperator (RingHom.id ℂ) _ _)
    (isReadingBounded_sectionChartSobolevExtensionLinearMap he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ
      hφ hχφ m s)
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (x i)) (fun i ↦ trivializationAt V E (x i))
    (fun i ↦ trivializationAt W F (x i)) hθT (fun P r hr h ↦ hC P P.property r hr <| by
      rwa [coe_continuousPrincipalSymbolLinearMap] at h)
    isClosed_setOfPred_isCompactOperator hT

/-- **Surjectivity of the extended principal symbol.** Every continuous positively homogeneous
`Hom(E, F)`-valued symbol of degree `m` is the symbol of an operator `H^s(M; E) → H^{s - m}(M; F)`
in the norm closure of the classical pseudodifferential operators of order `m`. This is exactness of
Atiyah and Singer's sequence (5.2) on the right. -/
theorem closurePrincipalSymbol_surjective : Function.Surjective
    (closurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s) := by
  obtain ⟨N, x, θ, hθ, hθT⟩ :=
    exists_sum_cutoffPullback_eq_one_and_image_subset_baseSet_inter (EM := CoordinateSpace n) V E
      W F
  have hc (i : Fin N) := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (x i)
  obtain ⟨C, -, hC⟩ :=
    exists_forall_exists_isCompactOperator_norm_sectionChartSobolevExtension_sub_le (t := t)
    (hρ := hρ) (b := b) (t' := t') (hχ := hχ) (b' := b') hψ hρψ hφ hχφ m s hc
    (fun i ↦ trivializationAt V E (x i)) (fun i ↦ trivializationAt W F (x i)) hθ hθT
  refine continuousSymbolExtension_surjective
    (isReadingBounded_sectionChartSobolevExtensionLinearMap he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ
      hφ hχφ m s) hc (fun i ↦ trivializationAt V E (x i))
    (fun i ↦ trivializationAt W F (x i)) hθ hθT (fun P r hr h ↦ hC P P.property r hr <| by
      rwa [coe_continuousPrincipalSymbolLinearMap] at h)
    (compactOperator_le_sectionPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ
      hρψ m s)
    (fun T hT ↦ closurePrincipalSymbol_eq_zero_of_isCompactOperator hψ hρψ hφ hχφ m s hT)
    fun G hG δ hδ ↦ ?_
  have hG' := mem_continuousSectionHomogeneousCotangentSymbols_iff.1 hG
  obtain ⟨P, hP, hPG⟩ := exists_mem_forall_dist_chartFrameReading_lt hc
    (fun i ↦ trivializationAt V E (x i)) (fun i ↦ trivializationAt W F (x i)) hθ hθT hG'.2.1
    (fun i ↦ (hG'.2.2 _ (hc i) _ _).mono (tsupport_prod_sphere_subset_chartFrameDomain (hθT i)))
    (δ := fun _ ↦ δ) fun _ ↦ hδ
  refine ⟨⟨P, hP⟩, ?_⟩
  rwa [coe_continuousPrincipalSymbolLinearMap]

end Symbol

end TauCeti
