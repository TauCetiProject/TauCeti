/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.CompactOperator.PrincipalSymbol
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Composition
import TauCeti.Topology.VectorBundle.FrameReading

/-!
# Composition in the norm closure of the pseudodifferential operators

Let `E`, `F`, `G` be smooth complex vector bundles of finite rank over a compact manifold `M`
modelled on `ℝⁿ`. The classical pseudodifferential operators `Γ(E) → Γ(F)` of order `m` extend to
bounded operators `H^s(M; E) → H^{s - m}(M; F)`, whose closure in the operator norm is
`𝒫^m_s(E, F)` (`TauCeti.sectionClassicalPseudodifferentialOperatorClosure`). This file proves that
compositions of operators in `𝒫^m_s(E, F)` and `𝒫^{m'}_{s - m}(F, G)` lie in `𝒫^{m' + m}_s(E, G)`,
that the identity lies in `𝒫^0_s(E, E)`, and that the principal symbol on these closures
(`TauCeti.sectionClassicalClosurePrincipalSymbol`) is multiplicative:

`σ(T' ∘ T)(x, ξ) = σ(T')(x, ξ) ∘ σ(T)(x, ξ)`.

Composition is jointly continuous for the operator norm, and the reading of a symbol at a covector
depends continuously on the operator, so both statements follow from the ones for classical
operators (`TauCeti.comp_mem_sectionClassicalPseudodifferentialOperators`,
`TauCeti.sectionClassicalPrincipalSymbol_comp`) by density. Together with Atiyah and Singer's exact
sequence (5.2) this makes `𝒫^0_s(E, E)` modulo the compact operators isomorphic, as an algebra, to
the continuous homogeneous endomorphisms of degree `0` of `E` over the nonzero covectors.

## Main results

* `TauCeti.comp_mem_sectionClassicalPseudodifferentialOperatorClosure`: compositions of norm limits
  of operators of orders `m` and `m'` are norm limits of operators of order `m' + m`.
* `TauCeti.sectionClassicalClosurePrincipalSymbol_comp`: the symbol of a composition is the
  composition of the symbols.
* `TauCeti.one_mem_sectionClassicalPseudodifferentialOperatorClosure`,
  `TauCeti.sectionClassicalClosurePrincipalSymbol_one`: the identity and its symbol.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.2).
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold Distributions Topology

namespace TauCeti

open Bundle.Trivialization (chartFrameReading chartFrameReading_comp chartFrameReading_of_mem)

/-! ### Composition and the principal symbol -/

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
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
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
  {G : M → Type*} [TopologicalSpace (TotalSpace X G)] [∀ x, AddCommGroup (G x)]
  [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)]
  [∀ x, TopologicalSpace (G x)] [FiberBundle X G] [VectorBundle ℝ X G] [VectorBundle ℂ X G]
  [ContMDiffVectorBundle ∞ X G 𝓘(ℝ, CoordinateSpace n)]
  {ι κ ν τ ν'' τ'' : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype τ] [Fintype ν'']
  [Fintype τ'']
  {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : κ → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis ι ℂ V}
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ν → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis τ ℂ W}
  {e'' : ν'' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he'' : ∀ l, e'' l ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ϑ : ∀ l, 𝓓(⟨(e'' l).target, (e'' l).open_target⟩, ℝ)} {t'' : ν'' → Trivialization X (π X G)}
  [∀ l, MemTrivializationAtlas (t'' l)] {ζ : ν'' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hζ : ∀ l, tsupport (ζ l) ⊆ (t'' l).baseSet} {b'' : Module.Basis τ'' ℂ X}
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
  {m m' s q r : ℝ} (hq : q = s - m) (hr : r = q - m')

include hq hr hψ hρψ hφ hχφ in
/-- Compositions of extensions of classical operators lie in the closure of such extensions. -/
private theorem comp_sectionChartSobolevExtensionLinearMap_mem
    (R : sectionClassicalPseudodifferentialOperators (n := n) (V := W) (E := F) (W := X) (F := G)
      m')
    (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
      m) :
    sectionChartSobolevExtensionLinearMap he' φ t' χ hχ b' he'' ϑ t'' ζ hζ b'' hφ hχφ m' q hr.le
          R ∘L
        sectionChartSobolevExtensionLinearMap he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s hq.le P ∈
      sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he'' ϑ t'' ζ hζ b'' hψ hρψ
        (m' + m) s (by linarith) := by
  rw [sectionChartSobolevExtensionLinearMap_apply, sectionChartSobolevExtensionLinearMap_apply,
    sectionChartSobolevExtension_comp_of_mem P.property R.property hψ hρψ hφ hχφ hq.le hr.le]
  exact sectionChartSobolevExtension_mem_sectionClassicalPseudodifferentialOperatorClosure hψ hρψ
    (by linarith) ⟨_, comp_mem_sectionClassicalPseudodifferentialOperators R.property P.property⟩

/-- **Compositions of norm limits of pseudodifferential operators.** If `T : H^s(M; E) → H^q(M; F)`,
`q = s - m`, is a norm limit of operators of order `m` and `T' : H^q(M; F) → H^r(M; G)`,
`r = q - m'`, is one of operators of order `m'`, then `T' ∘ T` is a norm limit of operators of order
`m' + m`. -/
theorem comp_mem_sectionClassicalPseudodifferentialOperatorClosure
    {T' : sectionChartSobolevSpace he' φ t' χ hχ b' q →L[ℂ]
      sectionChartSobolevSpace he'' ϑ t'' ζ hζ b'' r}
    (hT' : T' ∈ sectionClassicalPseudodifferentialOperatorClosure he' φ t' χ hχ b' he'' ϑ t'' ζ hζ
      b'' hφ hχφ m' q hr)
    {T : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
      sectionChartSobolevSpace he' φ t' χ hχ b' q}
    (hT : T ∈ sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b'
      hψ hρψ m s hq) :
    T' ∘L T ∈ sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he'' ϑ t'' ζ hζ b''
      hψ hρψ (m' + m) s (by linarith) :=
  LinearMap.comp_mem_rangeClosure
    (comp_sectionChartSobolevExtensionLinearMap_mem hψ hρψ hφ hχφ hq hr) hT' hT

/-- **The identity is an operator of order `0`.** The identity of `H^s(M; E)` is the extension of
the identity of `Γ(E)`, so it lies in the closure of the operators of order `0`. -/
theorem one_mem_sectionClassicalPseudodifferentialOperatorClosure :
    (1 : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b s) ∈
      sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he ψ t ρ hρ b hψ hρψ 0 s
        (sub_zero s).symm := by
  rw [← sectionChartSobolevExtension_id_self]
  exact sectionChartSobolevExtension_mem_sectionClassicalPseudodifferentialOperatorClosure hψ hρψ
    (sub_zero s).symm ⟨_, id_mem_sectionClassicalPseudodifferentialOperators⟩

variable [CompactSpace M]

/-- The symbol of the identity of `H^s(M; E)` is the identity of `E_x` at every nonzero covector. -/
@[simp]
theorem sectionClassicalClosurePrincipalSymbol_one (x : M)
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he ψ t ρ hρ b hψ hρψ hψ hρψ 0 s
      (sub_zero s).symm ⟨1, one_mem_sectionClassicalPseudodifferentialOperatorClosure hψ
        hρψ⟩).val x ξ = LinearMap.id := by
  -- The identity of `H^s(M; E)` is the extension of the identity of `Γ(E)`.
  rw [coe_sectionClassicalClosurePrincipalSymbol_of_eq hψ hρψ hψ hρψ (sub_zero s).symm _
    (P := ⟨_, id_mem_sectionClassicalPseudodifferentialOperators⟩)
    (sectionChartSobolevExtension_id_self ..).symm, sectionClassicalPrincipalSymbol_id x hξ]

/-- **Multiplicativity of the principal symbol on the norm closure.** If `T : H^s(M; E) → H^q(M; F)`
and `T' : H^q(M; F) → H^r(M; G)` are norm limits of operators of orders `m` and `m'`, then
`σ(T' ∘ T)(x, ξ) = σ(T')(x, ξ) ∘ σ(T)(x, ξ)` at every covector. -/
theorem sectionClassicalClosurePrincipalSymbol_comp
    (hϑ : ∀ x, ∑ l, (e'' l).cutoffPullback (he'' l) (ϑ l) 1 x = 1)
    (hζϑ : ∀ l, ∀ y ∈ tsupport (ϑ l), ζ l ((e'' l).symm y) = 1)
    (T' : sectionClassicalPseudodifferentialOperatorClosure he' φ t' χ hχ b' he'' ϑ t'' ζ hζ b''
      hφ hχφ m' q hr)
    (T : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m
      s hq) (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he'' ϑ t'' ζ hζ b'' hψ hρψ hϑ hζϑ
      (m' + m) s (by linarith) ⟨T'.val ∘L T.val,
        comp_mem_sectionClassicalPseudodifferentialOperatorClosure hψ hρψ hφ hχφ hq hr T'.property
          T.property⟩).val x ξ =
      (sectionClassicalClosurePrincipalSymbol he' φ t' χ hχ b' he'' ϑ t'' ζ hζ b'' hφ hχφ hϑ hζϑ
        m' q hr T').val x ξ ∘ₗ
      (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
        T).val x ξ := by
  have hr' : r = s - (m' + m) := by linarith
  -- Compare the readings at `(x, ξ)` in the preferred chart and frames at `x`.
  set c := chartAt (CoordinateSpace n) x
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.chart_mem_maximalAtlas x
  have hx : x ∈ c.source := mem_chart_source _ x
  set t₀ := trivializationAt V E x
  set t₀' := trivializationAt W F x
  set t₀'' := trivializationAt X G x
  have ht₀ : x ∈ t₀.baseSet := FiberBundle.mem_baseSet_trivializationAt V E x
  have ht₀' : x ∈ t₀'.baseSet := FiberBundle.mem_baseSet_trivializationAt W F x
  have ht₀'' : x ∈ t₀''.baseSet := FiberBundle.mem_baseSet_trivializationAt X G x
  set η := (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
    (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c x).inverse)
  have hη : (innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c x) = ξ :=
    innerSL_toDual_symm_comp_inverse_mvfderiv hc hx ξ
  refine (t₀.frameReadingEquiv ℂ t₀'' ht₀ ht₀'').injective ?_
  simp only [Trivialization.frameReadingEquiv_apply]
  rw [t₀.frameReading_comp ℂ t₀' t₀'' ht₀', ← hη, ← chartFrameReading_of_mem t₀ t₀'' _ hx,
    ← chartFrameReading_of_mem t₀' t₀'' _ hx, ← chartFrameReading_of_mem t₀ t₀' _ hx]
  -- Both sides are continuous in `T'` and `T`, so classical operators suffice.
  refine LinearMap.apply_comp_eq_of_forall_toRangeClosure
    (comp_sectionChartSobolevExtensionLinearMap_mem hψ hρψ hφ hχφ hq hr)
    (continuous_chartFrameReading_sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he'' ϑ t''
      ζ hζ b'' hψ hρψ hϑ hζϑ (m' + m) s hr' c t₀ t₀'' (c x, η))
    (continuous_chartFrameReading_sectionClassicalClosurePrincipalSymbol he' φ t' χ hχ b' he'' ϑ
      t'' ζ hζ b'' hφ hχφ hϑ hζϑ m' q hr c t₀' t₀'' (c x, η))
    (continuous_chartFrameReading_sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ
      hχ b' hψ hρψ hφ hχφ m s hq c t₀ t₀' (c x, η)) (fun R P ↦ ?_) T' T
  have hσ : sectionClassicalPrincipalSymbol (m' + m) (R.val ∘ₗ P.val) = fun y ζ ↦
      sectionClassicalPrincipalSymbol m' R.val y ζ ∘ₗ sectionClassicalPrincipalSymbol m P.val y ζ :=
    funext₂ fun y ζ ↦ sectionClassicalPrincipalSymbol_comp R.property P.property y ζ
  rw [coe_sectionClassicalClosurePrincipalSymbol_of_eq hψ hρψ hϑ hζϑ hr' _
    (P := ⟨_, comp_mem_sectionClassicalPseudodifferentialOperators R.property P.property⟩)
    (by
      rw [sectionChartSobolevExtensionLinearMap_apply, sectionChartSobolevExtensionLinearMap_apply,
        sectionChartSobolevExtension_comp_of_mem P.property R.property hψ hρψ hφ hχφ hq.le hr.le]),
    coe_sectionClassicalClosurePrincipalSymbol_toRangeClosure,
    coe_sectionClassicalClosurePrincipalSymbol_toRangeClosure, hσ]
  exact chartFrameReading_comp t₀ t₀' t₀'' _ _ (by rwa [c.left_inv hx])

end TauCeti
