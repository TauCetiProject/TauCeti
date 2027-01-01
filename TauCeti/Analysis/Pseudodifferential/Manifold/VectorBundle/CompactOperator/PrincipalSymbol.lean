/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RangeClosure
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.CompactOperator.Closure
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Continuous
import TauCeti.Analysis.Normed.Operator.Compact.Basic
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

* `TauCeti.sectionClassicalPseudodifferentialOperatorClosure`: the space `𝒫^m_s`, the
  `LinearMap.rangeClosure` of the linear map `P ↦ T_P`
  (`TauCeti.sectionChartSobolevExtensionLinearMap`).
* `TauCeti.sectionClassicalClosurePrincipalSymbol`: the principal symbol `𝒫^m_s → Σ^m(E, F)`.

## Main results

* `TauCeti.sectionChartSobolevExtension_mem_sectionClassicalPseudodifferentialOperatorClosure`:
  the extension `T_P` of a classical operator lies in `𝒫^m_s`.
* `TauCeti.coe_sectionClassicalClosurePrincipalSymbol_toRangeClosure`,
  `TauCeti.coe_sectionClassicalClosurePrincipalSymbol_of_eq`: the extended symbol of `T_P` is
  `σ_m(P)`.
* `TauCeti.eq_sectionClassicalClosurePrincipalSymbol`: the extended symbol is the only linear map
  with continuous readings which sends `T_P` to `σ_m(P)`.
* `TauCeti.continuous_apply_sectionClassicalClosurePrincipalSymbol`: the values of the symbol of `T`
  at a covector depend continuously on `T`.
* `TauCeti.continuousOn_chartFrameReading_sectionClassicalClosurePrincipalSymbol`: the readings of
  the symbol of `T` are jointly continuous in `T`, the position and the nonzero frequency.
* `TauCeti.exists_forall_norm_chartFrameReading_sectionClassicalClosurePrincipalSymbol_le`: the
  readings of the symbol of `T` are bounded by the distance from `T` to any compact operator.
* `TauCeti.sectionClassicalClosurePrincipalSymbol_eq_zero_iff_isCompactOperator`: the symbol of an
  operator in `𝒫^m_s` is zero exactly when the operator is compact.
* `TauCeti.ker_sectionClassicalClosurePrincipalSymbol`: the kernel of the extended symbol is the
  space of compact operators.
* `TauCeti.sectionClassicalClosurePrincipalSymbol_eq_iff`: two operators in `𝒫^m_s` have the same
  symbol exactly when they differ by a compact operator.
* `exists_forall_exists_isCompactOperator_norm_sub_le_of_sectionClassicalClosurePrincipalSymbol`:
  a bound for the symbol of an operator in `𝒫^m_s` bounds its distance to the compact operators.
* `TauCeti.sectionClassicalClosurePrincipalSymbol_surjective`: every continuous homogeneous symbol
  is the symbol of an operator in `𝒫^m_s`.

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
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (m s : ℝ) {q : ℝ} (hq : q = s - m)

/-- **The norm closure of the operators of order `m`.** The closed subspace of the bounded operators
`H^s(M; E) → H^q(M; F)`, `q = s - m`, formed by the operator-norm limits of extensions of classical
pseudodifferential operators `Γ(E) → Γ(F)` of order `m`. -/
abbrev sectionClassicalPseudodifferentialOperatorClosure :
    Submodule ℂ (sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
      sectionChartSobolevSpace he' φ t' χ hχ b' q) :=
  LinearMap.rangeClosure (𝕜 := ℂ) (H := sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
      sectionChartSobolevSpace he' φ t' χ hχ b' q)
    (sectionChartSobolevExtensionLinearMap he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s hq.le)

/-- **Compact operators are limits of operators of order `m`.** For every real `m`, the compact
operators `H^s(M; E) → H^q(M; F)`, `q = s - m`, lie in the operator-norm closure of the extensions
of the classical pseudodifferential operators of order `m`. -/
theorem compactOperator_le_sectionClassicalPseudodifferentialOperatorClosure :
    compactOperator (RingHom.id ℂ) (sectionChartSobolevSpace he ψ t ρ hρ b s)
        (sectionChartSobolevSpace he' φ t' χ hχ b' q) ≤
      sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s
        hq := by
  subst hq
  intro K hK
  refine (LinearMap.mem_rangeClosure_iff _).2 (closure_mono ?_
    ((isCompactOperator_iff_mem_closure_sectionClassicalPrincipalSymbol_eq_zero hψ hρψ).1 hK))
  rintro _ ⟨P, hP, rfl⟩
  exact ⟨⟨P, hP.1⟩, sectionChartSobolevExtensionLinearMap_apply ..⟩

variable {he ψ t ρ hρ b he' φ t' χ hχ b' m s} in
/-- The extension `T_P` of a classical operator `P` of order `m` lies in the closure of the
operators of order `m`. -/
theorem sectionChartSobolevExtension_mem_sectionClassicalPseudodifferentialOperatorClosure
    (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
      m) :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P.val s q ∈
      sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s
        hq := by
  rw [← sectionChartSobolevExtensionLinearMap_apply he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s hq.le
    P]
  exact LinearMap.apply_mem_rangeClosure _ _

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
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)]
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
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (m s : ℝ) {q : ℝ} (hq : q = s - m)

include hφ hχφ in
/-- The readings of the principal symbol are bounded by the norms of the extensions. -/
private theorem isReadingBounded_sectionChartSobolevExtensionLinearMap :
    IsReadingBounded (H := sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
        sectionChartSobolevSpace he' φ t' χ hχ b' q)
      (sectionChartSobolevExtensionLinearMap he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s hq.le)
      (continuousPrincipalSymbolLinearMap (V := V) (E := E) (W := W) (F := F) m) := by
  refine isReadingBounded_iff.2 fun c hc t₀ _ t₀' _ Q hQt hQ ↦ ?_
  obtain ⟨C, -, hC⟩ :=
    exists_forall_norm_chartFrameReading_le_mul_norm_sectionChartSobolevExtension_sub (t := t)
    (hρ := hρ) (b := b) (t' := t') (hχ := hχ) (b' := b') hψ hρψ hφ hχφ m s hq hc t₀ t₀' hQ hQt
  refine ⟨C, fun P z hz ↦ ?_⟩
  rw [coe_continuousPrincipalSymbolLinearMap, sectionChartSobolevExtensionLinearMap_apply]
  simpa only [sub_zero] using hC P P.property 0 isCompactOperator_zero z hz

/-- **The principal symbol of a norm limit of operators of order `m`.** For chart and frame data on
`E` and `F` forming partitions, the linear map from the operator-norm closure of the extensions
`T_P : H^s(M; E) → H^q(M; F)`, `q = s - m`, of the classical operators of order `m` to the
continuous positively homogeneous `Hom(E, F)`-valued symbols of degree `m` which extends
`T_P ↦ σ_m(P)` by continuity. -/
def sectionClassicalClosurePrincipalSymbol :
    sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s hq
      →ₗ[ℂ] continuousSectionHomogeneousCotangentSymbols n V E W F m :=
  continuousSymbolExtension (isReadingBounded_sectionChartSobolevExtensionLinearMap he ψ t ρ hρ b
    he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq)

/-- The symbol of the extension `T_P` is the principal symbol `σ_m(P)`. -/
@[simp]
theorem coe_sectionClassicalClosurePrincipalSymbol_toRangeClosure
    (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
      m) :
    (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
      (LinearMap.toRangeClosure (𝕜 := ℂ) (H := sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
          sectionChartSobolevSpace he' φ t' χ hχ b' q)
        (sectionChartSobolevExtensionLinearMap he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s hq.le)
          P)).val =
      sectionClassicalPrincipalSymbol m P.val :=
  (congrArg Subtype.val (continuousSymbolExtension_toRangeClosure
    (isReadingBounded_sectionChartSobolevExtensionLinearMap he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ
      hφ hχφ m s hq) P)).trans (coe_continuousPrincipalSymbolLinearMap m P)

variable {he ψ t ρ hρ b he' φ t' χ hχ b' m s} in
/-- The symbol of an element `⟨T, hT⟩` of the closure, where `T = T_P` is the extension of a
classical operator `P`, is the principal symbol `σ_m(P)`. -/
theorem coe_sectionClassicalClosurePrincipalSymbol_of_eq
    {T : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ] sectionChartSobolevSpace he' φ t' χ hχ b' q}
    (hT : T ∈ sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ
      hρψ m s hq)
    {P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
      m}
    (hTP : T = sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P.val s q) :
    (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
      ⟨T, hT⟩).val = sectionClassicalPrincipalSymbol m P.val := by
  have h : (⟨T, hT⟩ : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ
      hχ b' hψ hρψ m s hq) = LinearMap.toRangeClosure (𝕜 := ℂ) (H := sectionChartSobolevSpace he ψ
        t ρ hρ b s →L[ℂ] sectionChartSobolevSpace he' φ t' χ hχ b' q)
        (sectionChartSobolevExtensionLinearMap he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s hq.le) P :=
    Subtype.ext <| hTP.trans <| by
      rw [LinearMap.coe_toRangeClosure, sectionChartSobolevExtensionLinearMap_apply]
  rw [h, coe_sectionClassicalClosurePrincipalSymbol_toRangeClosure]

/-- The readings of the extended symbol depend continuously on the operator in the closure. -/
theorem continuous_chartFrameReading_sectionClassicalClosurePrincipalSymbol
    (c : OpenPartialHomeomorph M (CoordinateSpace n))
    (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
    (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
    (z : CoordinateSpace n × CoordinateSpace n) :
    Continuous fun T ↦ chartFrameReading t₀ t₀' c
      (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
        T).val z :=
  continuous_chartFrameReading_continuousSymbolExtension _ c t₀ t₀' z

/-- The values of the extended symbol at a covector depend continuously on the operator in the
closure: so does their image under every linear map from `Hom(E_x, F_x)` to a topological vector
space, such as the evaluation at a vector followed by a linear functional on `F_x`. -/
theorem continuous_apply_sectionClassicalClosurePrincipalSymbol {X : Type*} [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (ℓ : (E x →ₗ[ℂ] F x) →ₗ[ℂ] X) :
    Continuous fun T ↦ ℓ ((sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ
      hρψ hφ hχφ m s hq T).val x ξ) :=
  continuous_apply_continuousSymbolExtension _ x ξ ℓ

/-- **Uniqueness of the extended principal symbol.** A linear map from the closure of the operators
of order `m` to the continuous homogeneous symbols whose readings at positions over the base sets
and nonzero frequencies depend continuously on the operator, and which sends every extension `T_P`
to `σ_m(P)`, is the extended principal symbol. -/
theorem eq_sectionClassicalClosurePrincipalSymbol
    {τ : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s
        hq
      →ₗ[ℂ] continuousSectionHomogeneousCotangentSymbols n V E W F m}
    (hτ : ∀ c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M,
      ∀ (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
        (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀'],
        ∀ z ∈ chartFrameDomain t₀ t₀' c,
        Continuous fun T ↦ chartFrameReading t₀ t₀' c (τ T).val z)
    (hτσ : ∀ P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
        (F := F) m,
      (τ (LinearMap.toRangeClosure (𝕜 := ℂ) (H := sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
          sectionChartSobolevSpace he' φ t' χ hχ b' q)
        (sectionChartSobolevExtensionLinearMap he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s hq.le)
          P)).val =
        sectionClassicalPrincipalSymbol m P.val) :
    τ = sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s
      hq :=
  eq_continuousSymbolExtension _ hτ fun P ↦
    Subtype.ext ((hτσ P).trans (coe_continuousPrincipalSymbolLinearMap m P).symm)

variable {he ψ t ρ hρ b he' φ t' χ hχ b'}

/-- **The symbol is bounded by the distance to the compact operators.** Over a compact set of
positions and nonzero frequencies, the readings of the symbol of `T` are bounded by a constant times
`‖T - K‖`, for every `T` in the closure of the operators of order `m` and every compact `K`. -/
theorem exists_forall_norm_chartFrameReading_sectionClassicalClosurePrincipalSymbol_le
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
    (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
    {Q : Set (CoordinateSpace n × CoordinateSpace n)} (hQ : IsCompact Q)
    (hQt : Q ⊆ chartFrameDomain t₀ t₀' c) :
    ∃ C, 0 ≤ C ∧
      ∀ T : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ
        m s hq,
      ∀ K : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
        sectionChartSobolevSpace he' φ t' χ hχ b' q, IsCompactOperator K → ∀ z ∈ Q,
      ‖chartFrameReading t₀ t₀' c
        (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
          T).val z‖ ≤
          C * ‖T.val - K‖ := by
  obtain ⟨C, hC₀, hC⟩ :=
    exists_forall_norm_chartFrameReading_le_mul_norm_sectionChartSobolevExtension_sub (t := t)
    (hρ := hρ) (b := b) (t' := t') (hχ := hχ) (b' := b') hψ hρψ hφ hχφ m s hq hc t₀ t₀' hQ hQt
  refine ⟨C, hC₀, fun T K hK z hz ↦ norm_chartFrameReading_continuousSymbolExtension_le
    (isReadingBounded_sectionChartSobolevExtensionLinearMap he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ
      hφ hχφ m s hq) t₀ t₀' (fun P ↦ ?_) T⟩
  rw [coe_continuousPrincipalSymbolLinearMap, sectionChartSobolevExtensionLinearMap_apply]
  exact hC P P.property K hK z hz

/-- **Joint continuity of the readings.** The reading of the symbol of `T` at a position over the
base sets and a nonzero frequency depends continuously on the operator `T` in the closure, the
position and the frequency together. -/
theorem continuousOn_chartFrameReading_sectionClassicalClosurePrincipalSymbol
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
    (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀'] :
    ContinuousOn (fun p : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ
        hχ b' hψ hρψ m s hq × CoordinateSpace n × CoordinateSpace n ↦
      chartFrameReading t₀ t₀' c
        (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
          p.1).val p.2) (univ ×ˢ chartFrameDomain t₀ t₀' c) :=
  continuousOn_chartFrameReading_continuousSymbolExtension _ hc t₀ t₀'

include hφ hχφ in
/-- **A partition detecting the distance to the compact operators.** There are finitely many
preferred charts of `M` with cutoffs `θᵢ` whose pullbacks add up to `1`, supported over the
preferred trivializations of `E` and `F`, and a constant `C` such that a bound `r` for the readings
of `σ_m(P)` at the unit frequencies over the supports of the `θᵢ` gives a compact operator at
distance at most `C r` from `T_P`. -/
private theorem exists_partition_forall_exists_mem_compactOperator_norm_sub_le :
    ∃ (N : ℕ) (x : Fin N → M) (θ : ∀ i, 𝓓(⟨(chartAt (CoordinateSpace n) (x i)).target,
        (chartAt (CoordinateSpace n) (x i)).open_target⟩, ℝ)),
      (∀ y, ∑ i, (chartAt (CoordinateSpace n) (x i)).cutoffPullback
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (x i)) (θ i) 1
          y = 1) ∧
      (∀ i, (chartAt (CoordinateSpace n) (x i)).symm '' tsupport (θ i) ⊆
        (trivializationAt V E (x i)).baseSet ∩ (trivializationAt W F (x i)).baseSet) ∧
      ∃ C : ℝ, ∀ (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
          (W := W) (F := F) m) (r : ℝ), 0 ≤ r →
        (∀ i, ∀ y ∈ tsupport (θ i), ∀ η : CoordinateSpace n, ‖η‖ = 1 →
          ‖chartFrameReading (trivializationAt V E (x i)) (trivializationAt W F (x i))
            (chartAt (CoordinateSpace n) (x i)) (continuousPrincipalSymbolLinearMap m P).val
              (y, η)‖ ≤ r) →
        ∃ K ∈ compactOperator (RingHom.id ℂ) (sectionChartSobolevSpace he ψ t ρ hρ b s)
            (sectionChartSobolevSpace he' φ t' χ hχ b' q),
          ‖sectionChartSobolevExtensionLinearMap he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s hq.le P -
            K‖ ≤ C * r := by
  obtain ⟨N, x, θ, hθ, hθT⟩ :=
    exists_sum_cutoffPullback_eq_one_and_image_subset_baseSet_inter (EM := CoordinateSpace n) V E
      W F
  obtain ⟨C, -, hC⟩ :=
    exists_forall_exists_isCompactOperator_norm_sectionChartSobolevExtension_sub_le (t := t)
    (hρ := hρ) (b := b) (t' := t') (hχ := hχ) (b' := b') hψ hρψ hφ hχφ m s hq
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (x i)) (fun i ↦ trivializationAt V E (x i))
    (fun i ↦ trivializationAt W F (x i)) hθ hθT
  refine ⟨N, x, θ, hθ, hθT, C, fun P r hr h ↦ ?_⟩
  rw [coe_continuousPrincipalSymbolLinearMap] at h
  rw [sectionChartSobolevExtensionLinearMap_apply]
  exact hC P P.property r hr h

/-- **The symbol vanishes exactly on the compact operators.** An operator `H^s(M; E) → H^q(M; F)`,
`q = s - m`, in the closure of the operators of order `m` has symbol `0` if and only if it is
compact. -/
@[simp]
theorem sectionClassicalClosurePrincipalSymbol_eq_zero_iff_isCompactOperator
    {T : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s
      hq} :
    sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq T =
      0 ↔ IsCompactOperator T.val := by
  refine ⟨fun hT ↦ ?_, fun hT ↦ ?_⟩
  · obtain ⟨N, x, θ, -, hθT, C, hC⟩ :=
      exists_partition_forall_exists_mem_compactOperator_norm_sub_le (t := t) (hρ := hρ) (b := b)
        (t' := t') (hχ := hχ) (b' := b') hψ hρψ hφ hχφ m s hq
    simpa only [Set.mem_ofPred_eq] using mem_of_continuousSymbolExtension_eq_zero
      (isReadingBounded_sectionChartSobolevExtensionLinearMap he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ
        hφ hχφ m s hq)
      (fun i ↦ IsManifold.chart_mem_maximalAtlas (x i)) (fun i ↦ trivializationAt V E (x i))
      (fun i ↦ trivializationAt W F (x i)) hθT (𝒦 := {K | IsCompactOperator K})
      (fun u r hr h ↦ by simpa only [mem_compactOperator, Set.mem_ofPred_eq] using hC u r hr.le h)
      isClosed_setOfPred_isCompactOperator hT
  · obtain ⟨N, x, θ, hθ, hθT⟩ :=
      exists_sum_cutoffPullback_eq_one_and_image_subset_baseSet_inter (EM := CoordinateSpace n) V E
        W F
    have h₁ := mem_continuousSectionHomogeneousCotangentSymbols_iff.1
      (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
        T).property
    have h₀ := mem_continuousSectionHomogeneousCotangentSymbols_iff.1
      (0 : continuousSectionHomogeneousCotangentSymbols n V E W F m).property
    refine Subtype.ext (eq_of_forall_chartFrameReading_eq
      (fun i ↦ IsManifold.chart_mem_maximalAtlas (x i)) (fun i ↦ trivializationAt V E (x i))
      (fun i ↦ trivializationAt W F (x i)) hθ hθT h₁.1 h₀.1 h₁.2.1 h₀.2.1 fun i y hy η hη ↦ ?_)
    -- The reading at `(y, η)` is bounded by a multiple of `‖T - T‖`.
    obtain ⟨C, -, hC⟩ :=
      exists_forall_norm_chartFrameReading_sectionClassicalClosurePrincipalSymbol_le hψ hρψ hφ hχφ m
      s hq (t := t) (hρ := hρ) (b := b) (t' := t') (hχ := hχ) (b' := b')
      (IsManifold.chart_mem_maximalAtlas (x i)) (trivializationAt V E (x i))
      (trivializationAt W F (x i)) ((θ i).hasCompactSupport.isCompact.prod (isCompact_sphere 0 1))
      (tsupport_prod_sphere_subset_chartFrameDomain (hθT i))
    have h := hC T T.val hT (y, η) ⟨hy, by simpa using hη⟩
    have h0 : ‖T.val - T.val‖ = 0 := by rw [sub_self]; exact ContinuousLinearMap.opNorm_zero
    rw [h0, mul_zero] at h
    exact (norm_le_zero_iff.1 h).trans (Bundle.Trivialization.chartFrameReading_zero _ _ _ _).symm

/-- **The kernel of the extended principal symbol** is the space of compact operators
`H^s(M; E) → H^q(M; F)`, `q = s - m`, all of which lie in the closure of the operators of order `m`
(`TauCeti.compactOperator_le_sectionClassicalPseudodifferentialOperatorClosure`). This is exactness
of Atiyah and Singer's sequence (5.2) in the middle. -/
theorem ker_sectionClassicalClosurePrincipalSymbol :
    LinearMap.ker (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ
        hχφ m s hq) =
      (compactOperator (RingHom.id ℂ) (sectionChartSobolevSpace he ψ t ρ hρ b s)
        (sectionChartSobolevSpace he' φ t' χ hχ b' q)).comap
          (sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m
            s hq).subtype := by
  ext T
  rw [LinearMap.mem_ker, sectionClassicalClosurePrincipalSymbol_eq_zero_iff_isCompactOperator,
    Submodule.mem_comap, Submodule.subtype_apply, mem_compactOperator]

/-- Two operators in the closure of the operators of order `m` have the same principal symbol
exactly when they differ by a compact operator. -/
theorem sectionClassicalClosurePrincipalSymbol_eq_iff
    {T T' : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ
      m s hq} :
    sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq T =
        sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
          T' ↔
      IsCompactOperator (T.val - T'.val) := by
  rw [← LinearMap.sub_mem_ker_iff, ker_sectionClassicalClosurePrincipalSymbol, Submodule.mem_comap]
  -- Membership in `compactOperator` is by definition `IsCompactOperator`.
  exact Iff.rfl

/-- **A bound for the symbol bounds the distance to a compact operator.** Let `cᵢ` be charts with
cutoffs `θᵢ` whose pullbacks add up to `1`, supported over trivializations `Tᵢ`, `T'ᵢ` of `E`, `F`.
There is a constant `C` such that for every `S` in the closure of the operators of order `m`, a
bound `r` for the readings of the symbol of `S` at the unit frequencies over the supports of
the `θᵢ` gives a compact operator `K` with `‖S - K‖ ≤ C r`. -/
theorem exists_forall_exists_isCompactOperator_norm_sub_le_of_sectionClassicalClosurePrincipalSymbol
    {α : Type*} [Fintype α] {c : α → OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {θ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}
    (T : α → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (T i)]
    (T' : α → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (T' i)]
    (hθ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (θ i) 1 x = 1)
    (hθT : ∀ i, (c i).symm '' tsupport (θ i) ⊆ (T i).baseSet ∩ (T' i).baseSet) :
    ∃ C, 0 ≤ C ∧ ∀ S : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ
        b' hψ hρψ m s hq, ∀ r, 0 ≤ r →
      (∀ i, ∀ y ∈ tsupport (θ i), ∀ u : CoordinateSpace n, ‖u‖ = 1 →
        ‖chartFrameReading (T i) (T' i) (c i) (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b
          he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq S).val (y, u)‖ ≤ r) →
      ∃ K : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
          sectionChartSobolevSpace he' φ t' χ hχ b' q, IsCompactOperator K ∧
        ‖S.val - K‖ ≤ C * r := by
  obtain ⟨C, -, hC⟩ :=
    exists_forall_exists_isCompactOperator_norm_sectionChartSobolevExtension_sub_le (t := t)
    (hρ := hρ) (b := b) (t' := t') (hχ := hχ) (b' := b') hψ hρψ hφ hχφ m s hq hc T T' hθ hθT
  refine ⟨1 + |C|, by positivity, fun S r hr hS ↦ ?_⟩
  rcases hr.eq_or_lt with rfl | hr
  · -- For `r = 0` the readings of the symbol vanish, so the symbol vanishes and `S` is compact.
    have h₁ := mem_continuousSectionHomogeneousCotangentSymbols_iff.1
      (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
        S).property
    have h₀ := mem_continuousSectionHomogeneousCotangentSymbols_iff.1
      (0 : continuousSectionHomogeneousCotangentSymbols n V E W F m).property
    refine ⟨S.val, (sectionClassicalClosurePrincipalSymbol_eq_zero_iff_isCompactOperator hψ hρψ hφ
      hχφ m s hq).1 (Subtype.ext (eq_of_forall_chartFrameReading_eq hc T T' hθ hθT h₁.1 h₀.1 h₁.2.1
        h₀.2.1 fun i y hy η hη ↦ ?_)), by rw [sub_self, ContinuousLinearMap.opNorm_zero, mul_zero]⟩
    exact (norm_le_zero_iff.1 (hS i y hy η hη)).trans
      (Bundle.Trivialization.chartFrameReading_zero _ _ _ _).symm
  obtain ⟨K, hK, hSK⟩ :=
    exists_mem_norm_sub_le_of_forall_norm_chartFrameReading_continuousSymbolExtension_le
      (isReadingBounded_sectionChartSobolevExtensionLinearMap he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ
        hφ hχφ m s hq) hc T T' hθT (𝒦 := {K | IsCompactOperator K}) (C := C) (fun P r hr h ↦ by
          rw [coe_continuousPrincipalSymbolLinearMap] at h
          rw [sectionChartSobolevExtensionLinearMap_apply]
          simpa only [Set.mem_ofPred_eq] using hC P P.property r hr.le h) hr hS
  exact ⟨K, by simpa only [Set.mem_ofPred_eq] using hK, hSK⟩

/-- **Surjectivity of the extended principal symbol.** Every continuous positively homogeneous
`Hom(E, F)`-valued symbol of degree `m` is the symbol of an operator `H^s(M; E) → H^q(M; F)`,
`q = s - m`, in the norm closure of the classical pseudodifferential operators of order `m`. This is
exactness of Atiyah and Singer's sequence (5.2) on the right. -/
theorem sectionClassicalClosurePrincipalSymbol_surjective : Function.Surjective
    (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s
      hq) := by
  obtain ⟨N, x, θ, hθ, hθT, C, hC⟩ :=
    exists_partition_forall_exists_mem_compactOperator_norm_sub_le (t := t) (hρ := hρ) (b := b)
      (t' := t') (hχ := hχ) (b' := b') hψ hρψ hφ hχφ m s hq
  have hc (i : Fin N) := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (x i)
  refine continuousSymbolExtension_surjective
    (isReadingBounded_sectionChartSobolevExtensionLinearMap he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ
      hφ hχφ m s hq) hc (fun i ↦ trivializationAt V E (x i))
    (fun i ↦ trivializationAt W F (x i)) hθ hθT (fun P r hr ↦ hC P r hr.le)
    (compactOperator_le_sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ
      hχ b' hψ hρψ m s hq)
    (fun T hT ↦
      (sectionClassicalClosurePrincipalSymbol_eq_zero_iff_isCompactOperator hψ hρψ hφ hχφ m s hq).2
        hT)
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
