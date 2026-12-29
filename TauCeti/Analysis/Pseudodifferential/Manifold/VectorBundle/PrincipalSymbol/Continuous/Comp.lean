/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Continuous
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Composition and inversion of continuous homogeneous symbols

Let `E`, `F`, `G` be complex vector bundles with finite-dimensional model fibres over a manifold `M`
modelled on `ℝⁿ`, and `Σ^m(E, F)` the space of continuous positively homogeneous families
`s(x, ξ) : E_x → F_x` of degree `m` (`TauCeti.continuousSectionHomogeneousCotangentSymbols`). This
file proves that the composition `s'(x, ξ) ∘ s(x, ξ)` of `s ∈ Σ^m(E, F)` and `s' ∈ Σ^{m'}(F, G)`
lies in `Σ^{m' + m}(E, G)`, and that the fibrewise inverse (`TauCeti.sectionSymbolInverse`) of a
symbol `s ∈ Σ^m(E, F)` which is bijective at the nonzero covectors lies in `Σ^{-m}(F, E)`.

Both statements are local. Near a given point a reading of `s' ∘ s` in a chart and frames of `E` and
`G` is the product of the readings of `s'` and `s` for a frame of the middle bundle `F` near that
point, and the reading of the inverse is the inverse of the reading of `s`. The inversion of
continuous linear maps between complete spaces is continuous at the invertible ones.

## Main results

* `TauCeti.comp_mem_continuousSectionHomogeneousCotangentSymbols`: compositions of continuous
  homogeneous symbols are continuous and homogeneous, and the degrees add.
* `TauCeti.sectionSymbolInverse_mem_continuousSectionHomogeneousCotangentSymbols`: the fibrewise
  inverse of a continuous homogeneous symbol bijective at the nonzero covectors is a continuous
  homogeneous symbol.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5.
-/

public section

noncomputable section

open Bundle Set TauCeti
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℂ W F]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, AddCommGroup (G x)]
  [∀ x, Module ℂ (G x)] [∀ x, TopologicalSpace (G x)] [FiberBundle U G] [VectorBundle ℂ U G]
  {m m' : ℝ}

open Bundle.Trivialization (chartFrameDomain chartFrameReading chartFrameReading_apply
  chartFrameReading_comp isOpen_chartFrameDomain mem_chartFrameDomain)

/-- **Composition of continuous homogeneous symbols.** If `s(x, ξ) : E_x → F_x` and
`s'(x, ξ) : F_x → G_x` are continuous positively homogeneous symbols of degrees `m` and `m'`, then
`s'(x, ξ) ∘ s(x, ξ)` is a continuous positively homogeneous symbol of degree `m' + m`. -/
theorem comp_mem_continuousSectionHomogeneousCotangentSymbols
    {s' : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → F x →ₗ[ℂ] G x}
    (hs' : s' ∈ continuousSectionHomogeneousCotangentSymbols n W F U G m')
    {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hs : s ∈ continuousSectionHomogeneousCotangentSymbols n V E W F m) :
    (fun x ξ ↦ s' x ξ ∘ₗ s x ξ) ∈
      continuousSectionHomogeneousCotangentSymbols n V E U G (m' + m) := by
  rw [mem_continuousSectionHomogeneousCotangentSymbols_iff] at hs hs' ⊢
  refine ⟨fun x ↦ by simp [hs.1 x], fun x ξ r hr ↦ ?_, fun c hc t _ t'' _ z hz ↦ ?_⟩
  · rw [hs.2.1 x ξ r hr, hs'.2.1 x ξ r hr, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
      Real.rpow_add hr, Complex.ofReal_mul]
  -- Near `z` use the trivialization of the middle bundle at the point `c⁻¹ y`.
  obtain ⟨⟨hzc, hzt, hzt''⟩, hz0⟩ := mem_chartFrameDomain.1 hz
  set t' := trivializationAt W F (c.symm z.1)
  have hzt' : c.symm z.1 ∈ t'.baseSet := FiberBundle.mem_baseSet_trivializationAt W F _
  have h := ((hs.2.2 c hc t t').continuousAt
    ((isOpen_chartFrameDomain t t' c).mem_nhds
    (mem_chartFrameDomain.2 ⟨⟨hzc, hzt, hzt'⟩, hz0⟩)))
  have h' := ((hs'.2.2 c hc t' t'').continuousAt
    ((isOpen_chartFrameDomain t' t'' c).mem_nhds
    (mem_chartFrameDomain.2 ⟨⟨hzc, hzt', hzt''⟩, hz0⟩)))
  refine ((h'.clm_comp h).congr ?_).continuousWithinAt
  filter_upwards [(isOpen_chartFrameDomain t t' c).mem_nhds
    (mem_chartFrameDomain.2 ⟨⟨hzc, hzt, hzt'⟩, hz0⟩)] with q hq
  exact (t.chartFrameReading_comp t' t'' s' s (mem_chartFrameDomain.1 hq).1.2.2).symm

/-- If the maps `s'(x, ξ)` are inverse to `s(x, ξ)` at the nonzero covectors and the readings of `s`
are continuous, then so are the readings of `s'`. -/
private theorem continuousOn_chartFrameReading_of_comp_eq_id
    {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hs : ∀ c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M,
      ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
        (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'],
        ContinuousOn (chartFrameReading t t' c s) (chartFrameDomain t t' c))
    {s' : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → F x →ₗ[ℂ] E x}
    (hinv : ∀ x ξ, ξ ≠ 0 → s' x ξ ∘ₗ s x ξ = LinearMap.id ∧ s x ξ ∘ₗ s' x ξ = LinearMap.id)
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] :
    ContinuousOn (chartFrameReading t' t c s') (chartFrameDomain t' t c) := by
  -- The reading of the inverse is the inverse of the reading.
  have hc₁ : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) hc
  have hread : ∀ q ∈ chartFrameDomain t t' c,
      chartFrameReading t' t c s' q ∘L chartFrameReading t t' c s q = .id ℂ V ∧
        chartFrameReading t t' c s q ∘L chartFrameReading t' t c s' q = .id ℂ W := by
    intro q hq
    rw [mem_chartFrameDomain] at hq
    have hξ : (innerSL ℝ q.2).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c (c.symm q.1)) ≠ 0 := by
      rw [Ne, innerSL_comp_mvfderiv_eq_zero_iff hc₁ (c.map_target hq.1.1)]
      exact hq.2
    rw [← chartFrameReading_comp t t' t s' s hq.1.2.2, ← chartFrameReading_comp t' t t' s s'
      hq.1.2.1, chartFrameReading_apply, chartFrameReading_apply, (hinv _ _ hξ).1,
      (hinv _ _ hξ).2]
    constructor <;> ext v
    · simp [t.continuousLinearMapAt_symmL hq.1.2.1]
    · simp [t'.continuousLinearMapAt_symmL hq.1.2.2]
  have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  refine (contDiffOn_zero.1 (contDiffOn_of_comp_eq_id (𝕜 := ℝ) (contDiffOn_zero.2 (hs c hc t t'))
    (fun q hq ↦ (hread q hq).1) (fun q hq ↦ (hread q hq).2))).mono fun z hz ↦ ?_
  rw [mem_chartFrameDomain] at hz ⊢
  exact ⟨⟨hz.1.1, hz.1.2.2, hz.1.2.1⟩, hz.2⟩

/-- **Inversion of continuous homogeneous symbols.** If a continuous positively homogeneous symbol
`s(x, ξ) : E_x → F_x` of degree `m` is bijective at every nonzero covector, its fibrewise inverse
`TauCeti.sectionSymbolInverse s` is a continuous positively homogeneous symbol `F_x → E_x` of degree
`-m`. -/
theorem sectionSymbolInverse_mem_continuousSectionHomogeneousCotangentSymbols
    {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hs : s ∈ continuousSectionHomogeneousCotangentSymbols n V E W F m)
    (hbij : ∀ x ξ, ξ ≠ 0 → Function.Bijective (s x ξ)) :
    sectionSymbolInverse s ∈ continuousSectionHomogeneousCotangentSymbols n W F V E (-m) := by
  rw [mem_continuousSectionHomogeneousCotangentSymbols_iff] at hs
  refine mem_continuousSectionHomogeneousCotangentSymbols_iff.2
    ⟨sectionSymbolInverse_zero_covector, fun x ξ r hr ↦ ?_, fun c hc t' _ t _ z hz ↦ ?_⟩
  · rw [sectionSymbolInverse_smul_covector ξ hr (hs.2.1 x ξ r hr), Real.rpow_neg hr.le,
      Complex.ofReal_inv]
  exact (continuousOn_chartFrameReading_of_comp_eq_id hs.2.2 (fun x ξ hξ ↦
    ⟨sectionSymbolInverse_comp_self hξ (hbij x ξ hξ),
      self_comp_sectionSymbolInverse hξ (hbij x ξ hξ)⟩) hc t t') z hz

end TauCeti
