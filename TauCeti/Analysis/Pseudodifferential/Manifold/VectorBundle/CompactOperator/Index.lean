/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.CompactOperator.PrincipalSymbol
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Fredholm
import TauCeti.Analysis.Fredholm.ContinuousFamily
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.CompactOperator.Fredholm
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Continuous.Family

/-!
# The index on the norm closure of the classical pseudodifferential operators

Let `E` and `F` be complex vector bundles with finite-dimensional model fibres over a compact
manifold `M` modelled on `ℝⁿ`, and `𝒫^m_s` the closure in operator norm of the extensions
`H^s(M; E) → H^{s - m}(M; F)` of the classical pseudodifferential operators of order `m`. The
symbol `σ(T)` of `T ∈ 𝒫^m_s` is a continuous homogeneous symbol of degree `m`, every such symbol
occurs, and `T` is Fredholm if `σ(T)` is invertible at the nonzero covectors
(`TauCeti.isFredholm_of_bijective_sectionClassicalClosurePrincipalSymbol`). This file treats the
index of these operators as a function of the continuous symbol.

**Homotopy invariance.** If `σ(T')` is close to an invertible `σ(T)`, the straight line between them
consists of invertible symbols
(`TauCeti.eventually_forall_bijective_smul_add_smul_of_continuousOn_chartFrameReading`), so the
operators `(1 - τ) T + τ T'` are Fredholm and `T`, `T'` have the same index. Hence the index of a
family of operators in `𝒫^m_s` is locally constant as soon as the *symbols* form a continuous family
of invertible symbols; the operators themselves need not depend continuously on the parameter.
Since every continuous symbol is the symbol of an operator, the index is invariant under homotopies
of continuous invertible symbols. For classical pseudodifferential operators at the ends of the
homotopy this is `TauCeti.index_sectionChartSobolevExtension_eq_of_continuous_homotopy`; here the
ends are arbitrary operators in the closure.

**Approximation by classical operators.** An operator `T ∈ 𝒫^m_s` with invertible symbol is a norm
limit of elliptic classical operators `P` of order `m` with the index of `T`. The index of `P` is
its index on smooth sections, which involves neither `s` nor the charts and frames defining the
Sobolev spaces. So operators with the same invertible symbol have the same index, even if they act
between Sobolev spaces of different orders defined by different charts and frames: the index is
a function of the continuous symbol alone.

## Main results

* `TauCeti.isOpen_setOf_bijective_sectionClassicalClosurePrincipalSymbol`: the operators in `𝒫^m_s`
  with invertible symbol form an open set.
* `TauCeti.index_eq_of_forall_bijective_smul_add_smul_sectionClassicalClosurePrincipalSymbol`:
  operators whose symbols are joined by a straight line of invertible symbols have the same index.
* `TauCeti.isLocallyConstant_index_of_continuousOn_sectionClassicalClosurePrincipalSymbol`: the
  index is locally constant in families with continuous invertible symbols.
* `TauCeti.index_eq_of_homotopy_sectionClassicalClosurePrincipalSymbol`: homotopy invariance of the
  index in the continuous symbol.
* `TauCeti.exists_isSectionClassicalElliptic_norm_sub_lt_and_index_eq`: approximation by elliptic
  classical operators with the same index.
* `TauCeti.index_eq_of_sectionClassicalClosurePrincipalSymbol_eq`: the index depends only on the
  symbol, not on `s` nor on the charts and frames.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.2), and §6, (6.2).
-/

public section

noncomputable section

open Bundle Set Filter
open scoped ContDiff Manifold Distributions Topology

namespace TauCeti

open Bundle.Trivialization (chartFrameDomain chartFrameReading)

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
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : κ → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis ι ℂ V}
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ν → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis τ ℂ W}
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) {m s q : ℝ} (hq : q = s - m)

/-! ### Openness and homotopy invariance -/

/-- **Invertibility of the symbol is an open condition.** The operators in the norm closure of the
classical pseudodifferential operators of order `m` whose symbol is bijective at every nonzero
covector form an open subset of the closure. -/
theorem isOpen_setOf_bijective_sectionClassicalClosurePrincipalSymbol :
    IsOpen {T : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ
        hρψ m s hq | ∀ x ξ, ξ ≠ 0 → Function.Bijective
      ((sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
        T).val x ξ)} := by
  refine isOpen_iff_mem_nhds.2 fun T hT ↦ ?_
  filter_upwards [eventually_forall_bijective_smul_add_smul_of_continuousOn_chartFrameReading
    (fun c hc t₀ _ t₀' _ ↦ continuousOn_chartFrameReading_sectionClassicalClosurePrincipalSymbol
      hψ hρψ hφ hχφ m s hq hc t₀ t₀') hT] with T' hT' x ξ hξ
  simpa using hT' 1 (right_mem_Icc.2 zero_le_one) x ξ hξ

section Segment

variable {T T' : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ
  hρψ m s hq}

/-- **A straight line of invertible symbols preserves the index.** If `T` and `T'` lie in the norm
closure of the classical pseudodifferential operators of order `m` and
`(1 - τ) σ(T)(x, ξ) + τ σ(T')(x, ξ)` is bijective for all `τ ∈ [0, 1]` and all nonzero covectors
`ξ`, then `T` and `T'` have the same index. -/
theorem index_eq_of_forall_bijective_smul_add_smul_sectionClassicalClosurePrincipalSymbol
    (h : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ξ, ξ ≠ 0 → Function.Bijective
      (((1 - τ : ℝ) : ℂ) • (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b'
          hψ hρψ hφ hχφ m s hq T).val x ξ +
        (τ : ℂ) • (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ
          hχφ m s hq T').val x ξ)) :
    T.val.index = T'.val.index := by
  refine ContinuousLinearMap.index_eq_of_segment _ _ fun τ ↦ ?_
  have hτ := isFredholm_of_bijective_sectionClassicalClosurePrincipalSymbol hψ hρψ hφ hχφ hq
    (T := ((1 - τ : ℝ) : ℂ) • T + ((τ : ℝ) : ℂ) • T') fun x ξ hξ ↦ by
      simpa only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply,
        Pi.smul_apply] using h τ τ.property x ξ hξ
  rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul] at hτ
  rwa [← Complex.coe_smul, ← Complex.coe_smul]

end Segment

section Family

variable {X : Type*} [TopologicalSpace X]

/-- **The index is locally constant in the symbol.** Let `y ↦ T y` be a family of operators in the
norm closure of the classical pseudodifferential operators of order `m` whose symbols are bijective
at every nonzero covector and have readings in charts and trivializations that are jointly
continuous in `y`, the position and the nonzero frequency. Then the index of `T y` is a locally
constant function of `y`. The operators `T y` are not assumed to depend continuously on `y`. -/
theorem isLocallyConstant_index_of_continuousOn_sectionClassicalClosurePrincipalSymbol
    {T : X → sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ
      m s hq}
    (hT : ∀ c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M,
      ∀ (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
        (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀'],
        ContinuousOn (fun p : X × CoordinateSpace n × CoordinateSpace n ↦
          chartFrameReading t₀ t₀' c (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t'
            χ hχ b' hψ hρψ hφ hχφ m s hq (T p.1)).val p.2) (univ ×ˢ chartFrameDomain t₀ t₀' c))
    (hTb : ∀ y x ξ, ξ ≠ 0 → Function.Bijective ((sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ
      b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq (T y)).val x ξ)) :
    IsLocallyConstant fun y ↦ (T y).val.index := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun y₀ ↦ ?_
  filter_upwards [eventually_forall_bijective_smul_add_smul_of_continuousOn_chartFrameReading
    (a := fun y ↦ sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ
      hχφ m s hq (T y)) hT (hTb y₀)] with y hy
  exact (index_eq_of_forall_bijective_smul_add_smul_sectionClassicalClosurePrincipalSymbol hψ hρψ
    hφ hχφ hq hy).symm

/-- **Homotopy invariance of the index in the continuous symbol** (Atiyah–Singer, (6.2)). Let
`y ↦ a y` be a family of continuous homogeneous symbols of degree `m` over a preconnected space,
bijective at every nonzero covector, with readings in charts and trivializations that are jointly
continuous in `y`, the position and the nonzero frequency. If `T₀` and `T₁` in the norm closure of
the classical pseudodifferential operators of order `m` have the symbols `a y₀` and `a y₁`, then
they have the same index. -/
theorem index_eq_of_homotopy_sectionClassicalClosurePrincipalSymbol [PreconnectedSpace X]
    {a : X → continuousSectionHomogeneousCotangentSymbols n V E W F m}
    (ha : ∀ c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M,
      ∀ (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
        (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀'],
        ContinuousOn (fun p : X × CoordinateSpace n × CoordinateSpace n ↦
          chartFrameReading t₀ t₀' c (a p.1).val p.2) (univ ×ˢ chartFrameDomain t₀ t₀' c))
    (hab : ∀ y x ξ, ξ ≠ 0 → Function.Bijective ((a y).val x ξ))
    {T₀ T₁ : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ
      m s hq} {y₀ y₁ : X}
    (h₀ : sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
      T₀ = a y₀)
    (h₁ : sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
      T₁ = a y₁) :
    T₀.val.index = T₁.val.index := by
  -- Lift the homotopy to operators `T y` with symbols `a y`; no continuity of the lift is needed.
  choose T hT using fun y ↦ sectionClassicalClosurePrincipalSymbol_surjective (he := he) (ψ := ψ)
    (t := t) (hρ := hρ) (b := b) (he' := he') (φ := φ) (t' := t') (hχ := hχ) (b' := b') hψ hρψ hφ
    hχφ m s hq (a y)
  have hind (y : X) {S : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ
      hχ b' hψ hρψ m s hq} (hS : sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ
        b' hψ hρψ hφ hχφ m s hq S = a y) : S.val.index = (T y).val.index :=
    (isFredholm_and_index_eq_of_sectionClassicalClosurePrincipalSymbol_eq hψ hρψ hφ hχφ hq
      (isFredholm_of_bijective_sectionClassicalClosurePrincipalSymbol hψ hρψ hφ hχφ hq
        (by simpa only [hT] using hab y)) (hS.trans (hT y).symm)).2
  rw [hind y₀ h₀, hind y₁ h₁]
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace (f := fun y ↦ (T y).val.index) ?_ y₀ y₁
  exact isLocallyConstant_index_of_continuousOn_sectionClassicalClosurePrincipalSymbol hψ hρψ hφ
    hχφ hq (by simpa only [hT] using ha) (by simpa only [hT] using hab)

end Family

/-! ### Approximation by classical operators and dependence on the symbol only -/

/-- If the straight line from the symbol of `T` to the principal symbol of a classical operator `P`
consists of invertible symbols, then the index of `T` is the index of `P` on smooth sections. -/
private theorem index_eq_index_of_forall_bijective_smul_add_smul
    {T : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s
      hq}
    (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F) m)
    (h : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ξ, ξ ≠ 0 → Function.Bijective
      (((1 - τ : ℝ) : ℂ) • (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b'
          hψ hρψ hφ hχφ m s hq T).val x ξ +
        (τ : ℂ) • sectionClassicalPrincipalSymbol m P.val x ξ)) :
    IsSectionClassicalElliptic m P.val ∧ T.val.index = P.val.index := by
  have hP : IsSectionClassicalElliptic m P.val :=
    isSectionClassicalElliptic_iff.2 fun x ↦ isSectionClassicalEllipticAt_iff.2 fun ξ hξ ↦ by
      simpa using h 1 (right_mem_Icc.2 zero_le_one) x ξ hξ
  refine ⟨hP, ?_⟩
  have hmem := sectionChartSobolevExtension_mem_sectionClassicalPseudodifferentialOperatorClosure
    (he := he) (t := t) (hρ := hρ) (b := b) (he' := he') (φ := φ) (t' := t') (hχ := hχ) (b' := b')
    hψ hρψ hq P
  rw [index_eq_of_forall_bijective_smul_add_smul_sectionClassicalClosurePrincipalSymbol hψ hρψ hφ
    hχφ hq (T' := ⟨_, hmem⟩)
    (by rwa [coe_sectionClassicalClosurePrincipalSymbol_of_eq hψ hρψ hφ hχφ hq hmem rfl])]
  subst hq
  exact hP.index_sectionChartSobolevExtension_eq_index P.property hψ hρψ hφ hχφ s

/-- Classical operators `P` with extension close to `T`, for which the straight line from the symbol
of `T` to the principal symbol of `P` consists of invertible symbols. -/
private theorem exists_norm_sub_lt_and_forall_bijective_smul_add_smul
    {T : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s
      hq}
    (hT : ∀ x ξ, ξ ≠ 0 → Function.Bijective ((sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b
      he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq T).val x ξ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
        m,
      ‖sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P.val s q - T.val‖ < ε ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ξ, ξ ≠ 0 → Function.Bijective
        (((1 - τ : ℝ) : ℂ) • (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b'
            hψ hρψ hφ hχφ m s hq T).val x ξ +
          (τ : ℂ) • sectionClassicalPrincipalSymbol m P.val x ξ) := by
  have hnear := eventually_forall_bijective_smul_add_smul_of_continuousOn_chartFrameReading
    (fun c hc t₀ _ t₀' _ ↦ continuousOn_chartFrameReading_sectionClassicalClosurePrincipalSymbol
      hψ hρψ hφ hχφ m s hq hc t₀ t₀') hT
  have hdense := LinearMap.denseRange_toRangeClosure (𝕜 := ℂ) (H := sectionChartSobolevSpace he ψ t
    ρ hρ b s →L[ℂ] sectionChartSobolevSpace he' φ t' χ hχ b' q)
    (sectionChartSobolevExtensionLinearMap he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s hq.le)
  obtain ⟨_, ⟨hS, hSε⟩, P, rfl⟩ := mem_closure_iff_nhds.1 (hdense T) _
    (hnear.and (Metric.ball_mem_nhds T hε))
  refine ⟨P, ?_, ?_⟩
  · rw [dist_eq_norm] at hSε
    have h := (Submodule.norm_coe _).trans_lt hSε
    rwa [Submodule.coe_sub, LinearMap.coe_toRangeClosure,
      sectionChartSobolevExtensionLinearMap_apply] at h
  · simpa only [coe_sectionClassicalClosurePrincipalSymbol_toRangeClosure] using hS

/-- **Approximation by elliptic classical operators of the same index.** An operator `T` in the norm
closure of the classical pseudodifferential operators of order `m`, with symbol bijective at every
nonzero covector, is a norm limit of extensions of elliptic classical pseudodifferential operators
`P : Γ(E) → Γ(F)` of order `m` whose index on smooth sections is the index of `T`. -/
theorem exists_isSectionClassicalElliptic_norm_sub_lt_and_index_eq
    {T : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s
      hq}
    (hT : ∀ x ξ, ξ ≠ 0 → Function.Bijective ((sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b
      he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq T).val x ξ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P ∈ sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
        m,
      IsSectionClassicalElliptic m P ∧
      ‖sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q - T.val‖ < ε ∧
      T.val.index = P.index := by
  obtain ⟨P, hPε, hP⟩ :=
    exists_norm_sub_lt_and_forall_bijective_smul_add_smul hψ hρψ hφ hχφ hq hT hε
  obtain ⟨hPe, hi⟩ := index_eq_index_of_forall_bijective_smul_add_smul hψ hρψ hφ hχφ hq P hP
  exact ⟨P.val, P.property, hPe, hPε, hi⟩

/-- **The index depends only on the continuous symbol.** Let `T : H^s(M; E) → H^{s - m}(M; F)` and
`T₂ : H^u(M; E) → H^{u - m}(M; F)` lie in the norm closures of the classical pseudodifferential
operators of order `m`, where the Sobolev spaces of the two operators may be defined by different
charts, cutoffs and frames. If `T` and `T₂` have the same symbol, and it is bijective at every
nonzero covector, then they have the same index. -/
theorem index_eq_of_sectionClassicalClosurePrincipalSymbol_eq {κ₂ ι₂ ν₂ τ₂ : Type*} [Fintype κ₂]
    [Fintype ι₂] [Fintype ν₂] [Fintype τ₂]
    {e₂ : κ₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he₂ : ∀ i, e₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {ψ₂ : ∀ i, 𝓓(⟨(e₂ i).target, (e₂ i).open_target⟩, ℝ)} {t₂ : κ₂ → Trivialization V (π V E)}
    [∀ i, MemTrivializationAtlas (t₂ i)] {ρ₂ : κ₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    {hρ₂ : ∀ i, tsupport (ρ₂ i) ⊆ (t₂ i).baseSet} {b₂ : Module.Basis ι₂ ℂ V}
    {e₂' : ν₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he₂' : ∀ j, e₂' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {φ₂ : ∀ j, 𝓓(⟨(e₂' j).target, (e₂' j).open_target⟩, ℝ)}
    {t₂' : ν₂ → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t₂' j)]
    {χ₂ : ν₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    {hχ₂ : ∀ j, tsupport (χ₂ j) ⊆ (t₂' j).baseSet} {b₂' : Module.Basis τ₂ ℂ W}
    (hψ₂ : ∀ x, ∑ i, (e₂ i).cutoffPullback (he₂ i) (ψ₂ i) 1 x = 1)
    (hρψ₂ : ∀ i, ∀ y ∈ tsupport (ψ₂ i), ρ₂ i ((e₂ i).symm y) = 1)
    (hφ₂ : ∀ x, ∑ j, (e₂' j).cutoffPullback (he₂' j) (φ₂ j) 1 x = 1)
    (hχφ₂ : ∀ j, ∀ y ∈ tsupport (φ₂ j), χ₂ j ((e₂' j).symm y) = 1) {u r : ℝ} (hr : r = u - m)
    {T : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s
      hq}
    {T₂ : sectionClassicalPseudodifferentialOperatorClosure he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he₂' φ₂ t₂' χ₂ hχ₂
      b₂' hψ₂ hρψ₂ m u hr}
    (hT : ∀ x ξ, ξ ≠ 0 → Function.Bijective ((sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b
      he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq T).val x ξ))
    (h : sectionClassicalClosurePrincipalSymbol he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' hψ₂ hρψ₂
        hφ₂ hχφ₂ m u hr T₂ =
      sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
        T) :
    T₂.val.index = T.val.index := by
  -- One classical operator `P` whose symbol is close to the common symbol computes both indices.
  obtain ⟨P, -, hP⟩ :=
    exists_norm_sub_lt_and_forall_bijective_smul_add_smul hψ hρψ hφ hχφ hq hT one_pos
  rw [(index_eq_index_of_forall_bijective_smul_add_smul hψ hρψ hφ hχφ hq P hP).2,
    (index_eq_index_of_forall_bijective_smul_add_smul hψ₂ hρψ₂ hφ₂ hχφ₂ hr P (by rwa [h])).2]

end TauCeti
