/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.ChartQuantization
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Basic

/-!
# Quantizing a matrix-valued symbol in a chart and frames of vector bundles

Let `M` be a manifold modelled on `ℝⁿ`, let `E` and `F` be smooth complex vector bundles over `M`
with finite-dimensional model fibres `V` and `W`, let `e` be a chart of the maximal smooth atlas of
`M`, and let `t` and `t'` be trivializations of `E` and `F` in their atlases. For cutoffs `φ` and
`ψ` with compact supports in the chart target, such that `e⁻¹(supp ψ)` lies in the base set of `t`
and `e⁻¹(supp φ)` in that of `t'`, and a classical symbol `a` of order `m` with values in
`V →L[ℂ] W`, the **chart quantization** of `a` is the operator

`s ↦ (x ↦ t'⁻¹ₓ (φ(e x) · Op(a) (ψ · t(s ∘ e⁻¹)) (e x)))`

from the smooth sections of `E` to those of `F`, extended by `0` off the chart source
(`OpenPartialHomeomorph.sectionChartQuantization`). Here `ψ · t(s ∘ e⁻¹)` is the section `s` read
in the chart and the frame `t`, a compactly supported smooth function `ℝⁿ → V`
(`OpenPartialHomeomorph.sectionCutoffPushforwardSchwartz`), and `Op(a)` is the left quantization.
This is how a pseudodifferential operator between bundles is assembled from local data (Hörmander
III, §18.1; Taylor, Lecture I, §8): it is the bundle version of the scalar chart quantization
`OpenPartialHomeomorph.chartQuantization`. The two trivializations are only used near
`e⁻¹(supp ψ)` and `e⁻¹(supp φ)`, which need not lie in a common base set; on the charts of the
maximal atlas whose domain has two components these may be far apart.

The main result is that a chart quantization is a classical pseudodifferential operator of order
`m` between bundles (`TauCeti.sectionClassicalPseudodifferentialOperators`), the class defined by
the scalar entries `f ↦ χ ℓ(T' (P (f ψ' T⁻¹ v)))` in all cut-off frames
(`OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators`).
The proof writes it in bases `(bᵢ)` of `V` and `(cⱼ)` of `W` as the finite sum

`∑ᵢ ∑ⱼ Op_e(cⱼ* ∘ a ∘ bᵢ) (ρ bᵢ*(t s)) · ρ' t'⁻¹ cⱼ`

of scalar chart quantizations of the entries of `a`, applied to cut-off frame coefficients of `s`
and multiplied by cut-off frame sections of `F`, for real cutoffs `ρ` and `ρ'` equal to `1` on
`e⁻¹(supp ψ)` and `e⁻¹(supp φ)` (`OpenPartialHomeomorph.sectionChartQuantization_eq_sum`). Each
term is a scalar classical pseudodifferential operator tensored with frame data, and such an
operator `s ↦ A (ρ ℓ(t s)) σ` is a classical pseudodifferential operator between bundles, since
its entries are `A` multiplied on both sides by smooth functions
(`toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionClassicalPseudodifferentialOperators`).

Conversely, localizing a classical pseudodifferential operator `P` between bundles in a chart over
whose source both bundles are trivialized gives a chart quantization: if `a` is the symbol of the
compression of `P` by `φ` and `ψ`
(`TauCeti.exists_quantizeSchwartzValue_eq_apply_chartCutoffSection`), then the chart quantization
of `a`, localized by cutoffs equal to `1` on the supports of `φ` and `ψ`, is
`s ↦ (φ ∘ e) · P ((ψ ∘ e) · s)`
(`OpenPartialHomeomorph.sectionChartQuantization_eq_smul_comp_comp_smul`,
`OpenPartialHomeomorph.exists_sectionChartQuantization_eq_smul_comp_comp_smul`). For arbitrary
cutoffs `φ₁` and `ψ₁` it is `s ↦ (φ₁ φ ∘ e) · P ((ψ₁ ψ ∘ e) · s)`
(`OpenPartialHomeomorph.sectionChartQuantization_eq_mul_smul_comp_comp_mul_smul`), so when `φ` and
`ψ` equal `1` on the supports of `φ₁` and `ψ₁` it is `s ↦ (φ₁ ∘ e) · P ((ψ₁ ∘ e) · s)`
(`OpenPartialHomeomorph.sectionChartQuantization_eq_smul_comp_comp_smul_of_eq_one`). Chart
quantizations in two charts with the same inverse over the supports of the cutoffs are equal
(`OpenPartialHomeomorph.sectionChartQuantization_eq_of_eqOn_symm`).

## Main definitions

* `OpenPartialHomeomorph.sectionCutoffPushforwardSchwartz`: a section `s` of `E` read in a chart
  and a frame, as the Schwartz function `y ↦ ψ(y) t(s(e⁻¹ y))`.
* `OpenPartialHomeomorph.sectionChartQuantization`: the chart quantization of a symbol with values
  in `V →L[ℂ] W`, from the sections of `E` to those of `F`.

## Main results

* `OpenPartialHomeomorph.sectionCutoffPushforwardSchwartz_sectionChartQuantization`: read in its
  own chart through a cutoff equal to `1` on its output cutoff `φ`, the chart quantization is
  `φ · Op(a) v`, for the reading `v` of the input section; a reading through one cutoff turns into
  the reading through another by multiplication
  (`OpenPartialHomeomorph.smulLeftCLM_sectionCutoffPushforwardSchwartz`).
* `OpenPartialHomeomorph.eq_chartCutoffSection_sectionCutoffPushforwardSchwartz`: a section
  vanishing wherever a cutoff `ψ`, read on `M`, is not `1` is rebuilt from its reading through `ψ`.
* `OpenPartialHomeomorph.chartCutoffSection_quantizeSchwartzValue_eq_sum`: the quantization of a
  symbol, not necessarily classical, localized in a chart, as a sum of scalar quantizations of its
  entries.
* `OpenPartialHomeomorph.isSectionProperlySupported_sectionChartQuantization`: the chart
  quantization is properly supported; pointwise, it vanishes where its output cutoff does
  (`OpenPartialHomeomorph.cutoffPullback_ne_zero_of_sectionChartQuantization_apply_ne_zero`).
* `OpenPartialHomeomorph.sectionChartQuantization_eq_sum`: the chart quantization as a sum of
  scalar chart quantizations of the entries of the symbol.
* `OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators`:
  a chart quantization of a classical symbol of order `m` is a classical pseudodifferential
  operator of order `m` between bundles.
* `OpenPartialHomeomorph.sectionChartQuantization_eq_smul_comp_comp_smul`: localization, the chart
  quantization of the symbol of a chart compression of `P` by `φ` and `ψ` is `(φ ∘ e) P (ψ ∘ e)`.
* `OpenPartialHomeomorph.sectionChartQuantization_eq_of_eqOn_symm`: the chart quantization only
  depends on the inverse of the chart over the supports of the cutoffs.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1
  (pseudodifferential operators between sections of vector bundles).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
* R. Melrose, *Introduction to Microlocal Analysis*, §5.3.
-/

public section

noncomputable section

open Bundle Filter Set TauCeti
open scoped ContDiff Distributions Manifold SchwartzMap Topology

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {m : ℝ}

namespace OpenPartialHomeomorph

omit [ChartedSpace (CoordinateSpace n) M] [T2Space M] in
/-- At a point `x` of the source of `e` with `φ (e x) ≠ 0`, a function `ρ` equal to `1` on
`e⁻¹(supp φ)` takes the value `1`, and `x` lies in every set containing `e⁻¹(supp φ)`. -/
private theorem eq_one_and_mem_of_apply_ne_zero {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    {φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {U : Set M} (hφ : e.symm '' tsupport φ ⊆ U)
    {ρ : M → ℝ} (hρφ : ∀ y ∈ tsupport φ, ρ (e.symm y) = 1) {x : M} (hx : x ∈ e.source)
    (hφx : φ (e x) ≠ 0) : ρ x = 1 ∧ x ∈ U := by
  have hxφ : e x ∈ tsupport φ := subset_tsupport _ hφx
  exact ⟨by simpa [e.left_inv hx] using hρφ (e x) hxφ, hφ ⟨e x, hxφ, e.left_inv hx⟩⟩

variable {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)

include he

variable (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
  (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']

/-! ### Reading a section in a chart and a frame -/

section Reading

omit [T2Space M] in
/-- The frame coefficients of a section read in a chart and a frame are the readings of its cut-off
frame coefficients, for a cutoff `ρ` equal to `1` on `e⁻¹(supp ψ)`. -/
private theorem apply_smul_continuousLinearMapAt_eq (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    {ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ : tsupport ρ ⊆ t.baseSet)
    (hρψ : ∀ y ∈ tsupport ψ, ρ (e.symm y) = 1) (ℓ : V →L[ℂ] ℂ)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (y : CoordinateSpace n) :
    ℓ (ψ y • t.continuousLinearMapAt ℂ (e.symm y) (s (e.symm y))) =
      e.cutoffPushforwardSchwartz he ψ (t.cutoffFrameCoeff ρ hρ ℓ s) y := by
  rw [cutoffPushforwardSchwartz_apply, Trivialization.cutoffFrameCoeff_apply]
  by_cases hy : ψ y = 0
  · simp [hy]
  · simp [hρψ y (subset_tsupport _ hy)]

/-- The reading `y ↦ ψ(y) t(s(e⁻¹ y))` of a section is smooth: in a basis of `V`, its coordinates
are the readings of cut-off frame coefficients of `s`. -/
private theorem contDiff_smul_continuousLinearMapAt [FiniteDimensional ℂ V]
    (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (hψ : e.symm '' tsupport ψ ⊆ t.baseSet)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ContDiff ℝ ∞ fun y ↦ ψ y • t.continuousLinearMapAt ℂ (e.symm y) (s (e.symm y)) := by
  obtain ⟨ρ, hρ, hρψ⟩ := e.exists_tsupport_subset_eq_one he ψ
    (t.open_baseSet.mem_nhdsSet.2 hψ)
  set b := Module.finBasis ℂ V
  have h : (fun y ↦ ψ y • t.continuousLinearMapAt ℂ (e.symm y) (s (e.symm y))) = fun y ↦
      ∑ i, e.cutoffPushforwardSchwartz he ψ
        (t.cutoffFrameCoeff ρ hρ (b.coord i).toContinuousLinearMap s) y • b i := by
    funext y
    simp_rw [← apply_smul_continuousLinearMapAt_eq he t ψ hρ hρψ]
    exact (b.sum_repr _).symm
  rw [h]
  exact ContDiff.sum fun i _ ↦ (SchwartzMap.smooth _ ⊤).smul contDiff_const

/-- **Reading a section in a chart and a frame.** For a trivialization `t` of `E` in its atlas and
a cutoff `ψ` with compact support in the target of the chart `e` such that `e⁻¹(supp ψ)` lies in the
base set of `t`, the compactly supported smooth function `y ↦ ψ(y) t(s(e⁻¹ y))` on `ℝⁿ`, as a
Schwartz function, complex-linear in the section `s` of `E`. -/
def sectionCutoffPushforwardSchwartz [FiniteDimensional ℂ V] (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (hψ : e.symm '' tsupport ψ ⊆ t.baseSet) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] 𝓢(CoordinateSpace n, V) where
  toFun s := HasCompactSupport.toSchwartzMap
    (f := fun y ↦ ψ y • t.continuousLinearMapAt ℂ (e.symm y) (s (e.symm y)))
    ψ.hasCompactSupport.smul_right (contDiff_smul_continuousLinearMapAt he t ψ hψ s)
  map_add' s s' := by
    ext y
    simp [smul_add]
  map_smul' c s := by
    ext y
    simp [smul_comm (ψ y) c]

@[simp]
theorem sectionCutoffPushforwardSchwartz_apply [FiniteDimensional ℂ V]
    (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (hψ : e.symm '' tsupport ψ ⊆ t.baseSet)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (y : CoordinateSpace n) :
    e.sectionCutoffPushforwardSchwartz he t ψ hψ s y =
      ψ y • t.continuousLinearMapAt ℂ (e.symm y) (s (e.symm y)) :=
  (rfl)

/-- **Changing the chart of a reading.** If two charts have the same inverse on the support of the
cutoff `ψ`, read as a test function on both chart targets, then reading a section through either
chart, in the same frame, gives the same Schwartz function. -/
theorem sectionCutoffPushforwardSchwartz_congr [FiniteDimensional ℂ V]
    {e' : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {ψ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)}
    (hψψ' : (ψ : CoordinateSpace n → ℝ) = ψ') (h : EqOn e.symm e'.symm (tsupport ψ))
    (hψ : e.symm '' tsupport ψ ⊆ t.baseSet) (hψ' : e'.symm '' tsupport ψ' ⊆ t.baseSet) :
    e.sectionCutoffPushforwardSchwartz he t ψ hψ =
      e'.sectionCutoffPushforwardSchwartz he' t ψ' hψ' := by
  ext s y
  rw [sectionCutoffPushforwardSchwartz_apply, sectionCutoffPushforwardSchwartz_apply, ← hψψ']
  by_cases hy : ψ y = 0
  · simp [hy]
  · rw [h (subset_tsupport _ hy)]

/-- Reading `τ s` with the cutoff `ψ` in a chart and a frame gives the reading of `ψ s` with the
cutoff `τ`, both cutoffs being read on `M` through the chart: both are
`y ↦ ψ(y) τ(y) t(s(e⁻¹ y))`. -/
theorem sectionCutoffPushforwardSchwartz_smul_comm [FiniteDimensional ℂ V]
    (ψ τ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (hψ : e.symm '' tsupport ψ ⊆ t.baseSet) (hτ : e.symm '' tsupport τ ⊆ t.baseSet)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    e.sectionCutoffPushforwardSchwartz he t ψ hψ (e.complexCutoffPullback he τ 1 • s) =
      e.sectionCutoffPushforwardSchwartz he t τ hτ (e.complexCutoffPullback he ψ 1 • s) := by
  ext y
  simp only [sectionCutoffPushforwardSchwartz_apply,
    ContMDiffSection.smul_apply_of_normedAlgebra]
  by_cases hy : y ∈ e.target
  · simp only [complexCutoffPullback_apply_of_mem he _ _ (e.map_target hy),
      e.right_inv hy, ContMDiffMap.coe_one, Pi.one_apply, map_smul]
    simp only [Complex.real_smul, mul_one, ← smul_assoc]
    rw [mul_comm]
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (ψ.tsupport_subset h),
      image_eq_zero_of_notMem_tsupport fun h ↦ hy (τ.tsupport_subset h), zero_smul, zero_smul]

/-- **Changing the cutoff of a reading.** Multiplying the reading of `s` through `Ξ` by a smooth
compactly supported `ρ` with `Ξ = 1` on the support of `ρ` gives the reading of `s` through `ρ`. -/
theorem smulLeftCLM_sectionCutoffPushforwardSchwartz [FiniteDimensional ℂ V]
    {Ξ ρ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hΞ : e.symm '' tsupport Ξ ⊆ t.baseSet)
    (hρ : e.symm '' tsupport ρ ⊆ t.baseSet) (hΞρ : EqOn Ξ 1 (Function.support ρ))
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    SchwartzMap.smulLeftCLM V ρ (e.sectionCutoffPushforwardSchwartz he t Ξ hΞ s) =
      e.sectionCutoffPushforwardSchwartz he t ρ hρ s := by
  refine SchwartzMap.ext fun z ↦ ?_
  rw [SchwartzMap.smulLeftCLM_apply_apply (ρ.hasCompactSupport.hasTemperateGrowth ρ.contDiff),
    sectionCutoffPushforwardSchwartz_apply, sectionCutoffPushforwardSchwartz_apply]
  by_cases hz : ρ z = 0
  · rw [hz, zero_smul, zero_smul]
  · rw [hΞρ hz, Pi.one_apply, one_smul]

/-- **Coordinates of the reading of a section.** For a cutoff `ρ` on `M`, supported in the base set
of `t` and equal to `1` on `e⁻¹(supp ψ)`, the composition of the reading of `s` with a functional
`ℓ` on `V` is the reading in the chart of the cut-off frame coefficient `ρ ℓ(t s)`. -/
theorem postcompCLM_sectionCutoffPushforwardSchwartz [FiniteDimensional ℂ V]
    (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (hψ : e.symm '' tsupport ψ ⊆ t.baseSet)
    {ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ : tsupport ρ ⊆ t.baseSet)
    (hρψ : ∀ y ∈ tsupport ψ, ρ (e.symm y) = 1) (ℓ : V →L[ℂ] ℂ)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    (e.sectionCutoffPushforwardSchwartz he t ψ hψ s).postcompCLM ℓ =
      e.cutoffPushforwardSchwartz he ψ (t.cutoffFrameCoeff ρ hρ ℓ s) := by
  ext y
  rw [SchwartzMap.postcompCLM_apply, sectionCutoffPushforwardSchwartz_apply,
    apply_smul_continuousLinearMapAt_eq he t ψ hρ hρψ]

/-- **A section localized in a chart is the chart cut-off section of its reading.** Let `ψ` be a
cutoff in a chart `e` whose source lies in the base set of `t`. A smooth section `s` that vanishes
wherever `ψ`, read on `M` through `e`, is not `1` is the section `t⁻¹ ((ψ w) ∘ e)` of its reading
`w = ψ · t(s ∘ e⁻¹)`. -/
theorem eq_chartCutoffSection_sectionCutoffPushforwardSchwartz [FiniteDimensional ℂ V]
    (hE : e.source ⊆ t.baseSet) (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (hs : ∀ x, s x ≠ 0 → e.cutoffPullback he ψ 1 x = 1) :
    s = t.chartCutoffSection he hE ψ (e.sectionCutoffPushforwardSchwartz he t ψ
      ((e.symm_image_tsupport_subset_source ψ).trans hE) s) := by
  ext x
  by_cases hx : x ∈ e.source
  · rw [t.chartCutoffSection_apply_of_mem he hE _ _ hx, sectionCutoffPushforwardSchwartz_apply,
      e.left_inv hx]
    by_cases hsx : s x = 0
    · rw [hsx, map_zero, smul_zero, smul_zero, ← t.symmL_apply (R := ℂ) (hE hx), map_zero]
    · have hψ : ψ (e x) = 1 := by
        rw [← e.cutoffPullback_one_apply_of_mem he _ hx]
        exact hs x hsx
      rw [hψ, one_smul, one_smul, ← t.symmL_apply (R := ℂ) (hE hx),
        t.symmL_continuousLinearMapAt (hE hx)]
  · rw [t.chartCutoffSection_apply_of_notMem he hE _ _ hx]
    by_contra hsx
    have h := hs x hsx
    rw [e.cutoffPullback_apply_of_notMem he _ _ hx] at h
    exact zero_ne_one h

/-- **A quantization localized in a chart, in bases.** Let `T` be a symbol with values in
`V →L[ℂ] W`, and let `w` be a Schwartz function with values `Op(T) (ψ · t(s ∘ e⁻¹))`. Let `(bₖ)` be
a basis of `V` and `(cₗ)` a basis of `W`, and let `ρ` and `ρ'` be real smooth functions on `M`,
supported in the base sets of `t` and `t'` and equal to `1` on `e⁻¹(supp ψ)` and `e⁻¹(supp φ)`. Then
the section `t'⁻¹ ((φ w) ∘ e)` is the sum over `l` and `k` of the cut-off frame sections
`ρ' t'⁻¹ cₗ` multiplied by the scalar quantizations, localized by `φ` in the chart, of the entries
`cₗ* ∘ T ∘ bₖ` applied to the cut-off frame coefficients `ρ bₖ*(t s)`. -/
theorem chartCutoffSection_quantizeSchwartzValue_eq_sum [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W] (hF : e.source ⊆ t'.baseSet) (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (hψ : e.symm '' tsupport ψ ⊆ t.baseSet) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (bV : Module.Basis ι ℂ V) (bW : Module.Basis κ ℂ W)
    {ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ : tsupport ρ ⊆ t.baseSet)
    (hρψ : ∀ y ∈ tsupport ψ, ρ (e.symm y) = 1)
    {ρ' : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ' : tsupport ρ' ⊆ t'.baseSet)
    (hρ'φ : ∀ y ∈ tsupport φ, ρ' (e.symm y) = 1) (T : Symbol n V W m)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) {w : 𝓢(CoordinateSpace n, W)}
    (hw : ⇑w = quantizeSchwartzValue T.coefficient
      (e.sectionCutoffPushforwardSchwartz he t ψ hψ s)) :
    t'.chartCutoffSection he hF φ w = ∑ l, ∑ k,
      e.complexCutoffPullback he φ (ContMDiffMap.ofContDiff
        (quantizeSchwartzValue
          (T.map (Symbol.entryMap (bW.coord l).toContinuousLinearMap (bV k))).coefficient
          (e.cutoffPushforwardSchwartz he ψ
            (t.cutoffFrameCoeff ρ hρ (bV.coord k).toContinuousLinearMap s)))
        (Symbol.contDiff_quantizeSchwartzValue _ _)) • t'.cutoffFrameSection ρ' hρ' (bW l) := by
  rw [t'.chartCutoffSection_eq_sum he hF φ w ρ' hρ' hρ'φ bW]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_smul, ← map_sum]
  congr 2
  ext y
  simp only [ContMDiffMap.coe_sum, ContMDiffMap.coe_ofContDiff, Finset.sum_apply,
    SchwartzMap.coe_postcompCLM, Function.comp_apply, hw]
  rw [Symbol.apply_quantizeSchwartzValue_eq_sum T bV]
  simp_rw [postcompCLM_sectionCutoffPushforwardSchwartz he t ψ hψ hρ hρψ]

end Reading

/-! ### The chart quantization -/

section Quantization

/-- The section `x ↦ t'⁻¹ₓ (φ(e x) g(e x))` of `F`, extended by `0` off the chart source, is smooth
for every smooth `g : ℝⁿ → W`: in a basis of `W`, it is a sum of cut-off frame sections with
smooth coefficients. -/
private theorem contMDiff_symmL_cutoffPullback_smul [FiniteDimensional ℂ W]
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (hφ : e.symm '' tsupport φ ⊆ t'.baseSet)
    {g : CoordinateSpace n → W} (hg : ContDiff ℝ ∞ g) :
    ContMDiff 𝓘(ℝ, CoordinateSpace n) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, W)) ∞ fun x ↦
      TotalSpace.mk' W x (t'.symmL ℂ x (e.cutoffPullback he φ 1 x • g (e x))) := by
  obtain ⟨ρ, hρ, hρφ⟩ := e.exists_tsupport_subset_eq_one he φ
    (t'.open_baseSet.mem_nhdsSet.2 hφ)
  set b := Module.finBasis ℂ W
  set S := ∑ j, e.complexCutoffPullback he φ (ContMDiffMap.ofContDiff (fun y ↦ b.coord j (g y))
      (((b.coord j).toContinuousLinearMap.restrictScalars ℝ).contDiff.comp hg)) •
    t'.cutoffFrameSection ρ hρ (b j)
  have h (x : M) : t'.symmL ℂ x (e.cutoffPullback he φ 1 x • g (e x)) = S x := by
    rw [ContMDiffSection.coe_sum, Finset.sum_apply]
    by_cases hx : x ∈ e.source
    · simp only [ContMDiffSection.smul_apply_of_normedAlgebra,
        e.complexCutoffPullback_apply_of_mem he _ _ hx,
        Trivialization.cutoffFrameSection_apply, e.cutoffPullback_one_apply_of_mem he _ hx]
      by_cases hφx : φ (e x) = 0
      · simp [hφx]
      obtain ⟨hρx, hxt⟩ := eq_one_and_mem_of_apply_ne_zero hφ hρφ hx hφx
      simp only [hρx, one_smul, ← t'.symmL_apply (R := ℂ) hxt, ← map_smul, ← map_sum]
      congr 1
      conv_lhs => rw [← b.sum_repr (g (e x)), Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [← smul_assoc, Complex.real_smul]
    · simp [e.cutoffPullback_apply_of_notMem he _ _ hx,
        e.complexCutoffPullback_apply_of_notMem he _ _ hx]
  simp_rw [h]
  exact S.contMDiff

/-- The **quantization of a symbol `a` with values in `V →L[ℂ] W` in the chart `e` and the frames
`t` of `E` and `t'` of `F`**, localized by cutoffs `φ` and `ψ` with compact supports in the chart
target such that `e⁻¹(supp φ)` lies in the base set of `t'` and `e⁻¹(supp ψ)` in that of `t`: the
operator

`s ↦ (x ↦ t'⁻¹ₓ (φ(e x) · Op(a) (ψ · t(s ∘ e⁻¹)) (e x)))`

from the smooth sections of `E` to those of `F`, extended by `0` off the chart source. Here `Op(a)`
is the left quantization of `a` on Schwartz functions. -/
def sectionChartQuantization [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (hφ : e.symm '' tsupport φ ⊆ t'.baseSet)
    (hψ : e.symm '' tsupport ψ ⊆ t.baseSet) (a : ClassicalSymbol n V W m) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ where
  toFun s := ⟨fun x ↦ t'.symmL ℂ x (e.cutoffPullback he φ 1 x •
      quantizeSchwartzValue a.toSymbol.coefficient (e.sectionCutoffPushforwardSchwartz he t ψ hψ s)
        (e x)),
    contMDiff_symmL_cutoffPullback_smul he t' φ hφ (a.toSymbol.contDiff_quantizeSchwartzValue _)⟩
  map_add' s s' := by
    ext x
    obtain ⟨C, -, hC⟩ := a.toSymbol.exists_bound_coefficient_slice (e x)
    simp [quantizeSchwartzValue_add_right
      (a.toSymbol.continuous_coefficient_slice (e x)).aestronglyMeasurable hC, smul_add]
  map_smul' c s := by
    ext x
    simp [quantizeSchwartzValue_smul_right, smul_comm (e.cutoffPullback he φ 1 x) c]

end Quantization

section Basic

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
  (hφ : e.symm '' tsupport φ ⊆ t'.baseSet) (hψ : e.symm '' tsupport ψ ⊆ t.baseSet)
  (a : ClassicalSymbol n V W m)

/-- The chart quantization of `a` at `x` is `t'⁻¹ₓ (φ(e x) · Op(a) v (e x))`, with `φ ∘ e` extended
by `0` off the chart source, for the reading `v = ψ · t(s ∘ e⁻¹)` of the section `s`. -/
theorem sectionChartQuantization_apply (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) :
    e.sectionChartQuantization he t t' φ ψ hφ hψ a s x =
      t'.symmL ℂ x (e.cutoffPullback he φ 1 x • quantizeSchwartzValue a.toSymbol.coefficient
        (e.sectionCutoffPushforwardSchwartz he t ψ hψ s) (e x)) :=
  (rfl)

/-- On the chart source, the chart quantization of `a` is `t'⁻¹ (φ · Op(a) v)` read through the
chart, for the reading `v = ψ · t(s ∘ e⁻¹)` of the section `s`. -/
theorem sectionChartQuantization_apply_of_mem (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) {x : M}
    (hx : x ∈ e.source) :
    e.sectionChartQuantization he t t' φ ψ hφ hψ a s x =
      t'.symmL ℂ x (φ (e x) • quantizeSchwartzValue a.toSymbol.coefficient
        (e.sectionCutoffPushforwardSchwartz he t ψ hψ s) (e x)) := by
  rw [sectionChartQuantization_apply, e.cutoffPullback_one_apply_of_mem he _ hx]

/-- Off the chart source, the chart quantization vanishes. -/
theorem sectionChartQuantization_apply_of_notMem (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    {x : M} (hx : x ∉ e.source) : e.sectionChartQuantization he t t' φ ψ hφ hψ a s x = 0 := by
  rw [sectionChartQuantization_apply, e.cutoffPullback_apply_of_notMem he _ _ hx, zero_smul,
    map_zero]

/-- At the point `e⁻¹ y` of a chart target, the chart quantization of `a` is
`t'⁻¹ (φ(y) · Op(a) v (y))`, for the reading `v = ψ · t(s ∘ e⁻¹)` of the section `s`. -/
theorem sectionChartQuantization_apply_symm (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    {y : CoordinateSpace n} (hy : y ∈ e.target) :
    e.sectionChartQuantization he t t' φ ψ hφ hψ a s (e.symm y) =
      t'.symmL ℂ (e.symm y) (φ y • quantizeSchwartzValue a.toSymbol.coefficient
        (e.sectionCutoffPushforwardSchwartz he t ψ hψ s) y) := by
  rw [sectionChartQuantization_apply_of_mem he _ _ _ _ _ _ _ _ (e.map_target hy), e.right_inv hy]

/-- **Reading a chart quantization in its own chart.** Read in the chart `e` and the frame `t'`
through a cutoff `Ξ` equal to `1` on the support of the output cutoff `φ`, the chart quantization
of `a` is `φ · Op(a) v`, for the reading `v = ψ · t(s ∘ e⁻¹)` of the section `s`. -/
theorem sectionCutoffPushforwardSchwartz_sectionChartQuantization
    {Ξ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hΞ : e.symm '' tsupport Ξ ⊆ t'.baseSet)
    (hΞφ : EqOn Ξ 1 (Function.support φ)) (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (z : CoordinateSpace n) :
    e.sectionCutoffPushforwardSchwartz he t' Ξ hΞ (e.sectionChartQuantization he t t' φ ψ hφ hψ a s)
        z =
      φ z • quantizeSchwartzValue a.toSymbol.coefficient
        (e.sectionCutoffPushforwardSchwartz he t ψ hψ s) z := by
  rw [sectionCutoffPushforwardSchwartz_apply]
  by_cases hz : z ∈ e.target
  swap
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (Ξ.tsupport_subset h), zero_smul,
      image_eq_zero_of_notMem_tsupport fun h ↦ hz (φ.tsupport_subset h), zero_smul]
  rw [sectionChartQuantization_apply_symm he _ _ _ _ _ _ _ _ hz]
  by_cases hφz : φ z = 0
  · rw [hφz, zero_smul, map_zero, map_zero, smul_zero]
  rw [hΞφ hφz, Pi.one_apply, one_smul,
    Trivialization.continuousLinearMapAt_symmL t' (hφ ⟨z, subset_tsupport _ hφz, rfl⟩)]

/-- The chart quantization only depends on the full symbol, also for classical symbols of
different orders. -/
theorem sectionChartQuantization_congr {m' : ℝ} {b : ClassicalSymbol n V W m'}
    (h : a.toSymbol.coefficient = b.toSymbol.coefficient) :
    e.sectionChartQuantization he t t' φ ψ hφ hψ a =
      e.sectionChartQuantization he t t' φ ψ hφ hψ b := by
  ext s x
  rw [sectionChartQuantization_apply, sectionChartQuantization_apply, h]

/-- The chart quantization is additive in the full symbol, also for classical symbols of different
orders: if the full symbol of `a` is the sum of those of `b` and `c`, then
`Op_e(a) = Op_e(b) + Op_e(c)`. -/
theorem sectionChartQuantization_eq_add {m₁ m₂ : ℝ} {b : ClassicalSymbol n V W m₁}
    {c : ClassicalSymbol n V W m₂}
    (h : a.toSymbol.coefficient = b.toSymbol.coefficient + c.toSymbol.coefficient) :
    e.sectionChartQuantization he t t' φ ψ hφ hψ a =
      e.sectionChartQuantization he t t' φ ψ hφ hψ b +
        e.sectionChartQuantization he t t' φ ψ hφ hψ c := by
  ext s x
  rw [LinearMap.add_apply, ContMDiffSection.coe_add, Pi.add_apply, sectionChartQuantization_apply,
    sectionChartQuantization_apply, sectionChartQuantization_apply, h,
    Symbol.quantizeSchwartzValue_coefficient_add, smul_add, map_add]

/-- The chart quantization is homogeneous in the full symbol, also for classical symbols of
different orders: if the full symbol of `a` is `c` times that of `b`, then
`Op_e(a) = c • Op_e(b)`. -/
theorem sectionChartQuantization_eq_smul {m₁ : ℝ} {b : ClassicalSymbol n V W m₁} (c : ℂ)
    (h : a.toSymbol.coefficient = c • b.toSymbol.coefficient) :
    e.sectionChartQuantization he t t' φ ψ hφ hψ a =
      c • e.sectionChartQuantization he t t' φ ψ hφ hψ b := by
  ext s x
  rw [LinearMap.smul_apply, ContMDiffSection.coe_smul_of_normedAlgebra, Pi.smul_apply,
    sectionChartQuantization_apply, sectionChartQuantization_apply, h,
    quantizeSchwartzValue_smul_left, smul_comm (e.cutoffPullback he φ 1 x) c, map_smul]

/-- The chart quantization is additive in the symbol: `Op_e(a + b) = Op_e(a) + Op_e(b)`. -/
theorem sectionChartQuantization_add (b : ClassicalSymbol n V W m) :
    e.sectionChartQuantization he t t' φ ψ hφ hψ (a + b) =
      e.sectionChartQuantization he t t' φ ψ hφ hψ a +
        e.sectionChartQuantization he t t' φ ψ hφ hψ b :=
  sectionChartQuantization_eq_add he t t' φ ψ hφ hψ (a + b)
    (by rw [ClassicalSymbol.toSymbol_add, Symbol.coefficient_add])

/-- The chart quantization is homogeneous in the symbol: `Op_e(c • a) = c • Op_e(a)`. -/
theorem sectionChartQuantization_smul (c : ℂ) :
    e.sectionChartQuantization he t t' φ ψ hφ hψ (c • a) =
      c • e.sectionChartQuantization he t t' φ ψ hφ hψ a :=
  sectionChartQuantization_eq_smul he t t' φ ψ hφ hψ (c • a) c
    (by rw [ClassicalSymbol.toSymbol_smul, Symbol.coefficient_smul])

/-- The chart quantization of the zero symbol is the zero operator. -/
@[simp]
theorem sectionChartQuantization_zero :
    e.sectionChartQuantization he t t' φ ψ hφ hψ (0 : ClassicalSymbol n V W m) = 0 := by
  rw [← zero_smul ℂ (0 : ClassicalSymbol n V W m), sectionChartQuantization_smul, zero_smul]

/-- A smooth factor `θ` equal to `1` on the support of `φ` can be dropped from the symbol:
`θ(x) a(x, ξ)` and `a` have the same chart quantization by `φ` and `ψ`. -/
theorem sectionChartQuantization_smulLeft {θ : CoordinateSpace n → ℂ} (hθ : ContDiff ℝ ∞ θ)
    (hθφ : ∀ y ∈ tsupport φ, θ y = 1) :
    e.sectionChartQuantization he t t' φ ψ hφ hψ (ClassicalSymbol.smulLeft hθ a) =
      e.sectionChartQuantization he t t' φ ψ hφ hψ a := by
  ext s x
  by_cases hx : x ∈ e.source
  · rw [sectionChartQuantization_apply_of_mem he t t' φ ψ hφ hψ _ s hx,
      sectionChartQuantization_apply_of_mem he t t' φ ψ hφ hψ a s hx,
      ClassicalSymbol.toSymbol_smulLeft, Symbol.quantizeSchwartzValue_smulLeft]
    by_cases hφx : φ (e x) = 0
    · simp [hφx]
    · rw [hθφ _ (subset_tsupport _ hφx), one_smul]
  · rw [sectionChartQuantization_apply_of_notMem he t t' φ ψ hφ hψ _ s hx,
      sectionChartQuantization_apply_of_notMem he t t' φ ψ hφ hψ a s hx]

/-- **Changing the chart of a chart quantization.** If two charts have the same inverse on the
supports of the cutoffs `φ` and `ψ`, read as test functions on both chart targets, then the
quantizations of `a` in either chart, with the same frames, are the same operator. -/
theorem sectionChartQuantization_eq_of_eqOn_symm {e' : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ' ψ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hφφ' : (φ : CoordinateSpace n → ℝ) = φ')
    (hψψ' : (ψ : CoordinateSpace n → ℝ) = ψ') (h : EqOn e.symm e'.symm (tsupport φ ∪ tsupport ψ))
    (hφ' : e'.symm '' tsupport φ' ⊆ t'.baseSet) (hψ' : e'.symm '' tsupport ψ' ⊆ t.baseSet) :
    e.sectionChartQuantization he t t' φ ψ hφ hψ a =
      e'.sectionChartQuantization he' t t' φ' ψ' hφ' hψ' a := by
  -- The readings of a section and the pullbacks of `φ` through the two charts agree, and where
  -- the pullbacks do not vanish, so do the two charts.
  ext s x
  rw [sectionChartQuantization_apply, sectionChartQuantization_apply,
    e.sectionCutoffPushforwardSchwartz_congr he t he' hψψ' (h.mono subset_union_right) hψ hψ',
    ← e.cutoffPullback_congr he he' hφφ' (h.mono subset_union_left)]
  by_cases hx : e.cutoffPullback he φ 1 x = 0
  · simp [hx]
  have hxs : x ∈ e.source := by_contra fun h ↦ hx (cutoffPullback_apply_of_notMem he _ _ h)
  rw [cutoffPullback_one_apply_of_mem he _ hxs] at hx
  have hφt : tsupport φ ⊆ e'.target := by
    rw [show tsupport (φ : CoordinateSpace n → ℝ) = tsupport φ' by rw [hφφ']]
    exact φ'.tsupport_subset
  rw [(mem_source_and_apply_eq_of_eqOn_symm hφt (h.mono subset_union_left) hxs
    (subset_tsupport _ hx)).2]

/-- The chart quantization is supported in the image of the support of `φ` under the inverse of
the chart. -/
theorem tsupport_sectionChartQuantization_subset (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    (e.sectionChartQuantization he t t' φ ψ hφ hψ a s).tsupport ⊆ e.symm '' tsupport φ := by
  refine (ContMDiffSection.tsupport_subset_iff
    (e.isCompact_symm_image_tsupport φ).isClosed).2 fun x hx ↦ ?_
  rw [sectionChartQuantization_apply, image_eq_zero_of_notMem_tsupport
    (f := e.cutoffPullback he φ 1) (by rwa [tsupport_cutoffPullback_one]), zero_smul, map_zero]

/-- The chart quantization is nonzero only where its output cutoff `φ`, read on `M`, is nonzero. -/
theorem cutoffPullback_ne_zero_of_sectionChartQuantization_apply_ne_zero
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) {x : M}
    (hx : e.sectionChartQuantization he t t' φ ψ hφ hψ a s x ≠ 0) :
    e.cutoffPullback he φ 1 x ≠ 0 := fun h0 ↦
  hx (by rw [sectionChartQuantization_apply, h0, zero_smul, map_zero])

/-- The chart quantization only sees its input on the image of the support of `ψ` under the
inverse of the chart: it vanishes on every section vanishing there. -/
theorem sectionChartQuantization_eq_zero {s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hs : ∀ p ∈ e.symm '' tsupport ψ, s p = 0) :
    e.sectionChartQuantization he t t' φ ψ hφ hψ a s = 0 := by
  have hv : e.sectionCutoffPushforwardSchwartz he t ψ hψ s = 0 := by
    ext y
    rw [sectionCutoffPushforwardSchwartz_apply, zero_apply]
    by_cases hy : y ∈ tsupport ψ
    · rw [hs _ (mem_image_of_mem _ hy), map_zero, smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  ext x
  rw [sectionChartQuantization_apply, hv, quantizeSchwartzValue_zero_right, smul_zero, map_zero,
    ContMDiffSection.coe_zero, Pi.zero_apply]

/-- The chart quantization only depends on its input on the image of the support of `ψ` under
the inverse of the chart: inputs agreeing there have the same image. The hypothesis is `Set.EqOn`
unfolded, since sections are dependent functions. -/
theorem sectionChartQuantization_apply_eq_of_eqOn {s s' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (h : ∀ ⦃p⦄, p ∈ e.symm '' tsupport ψ → s p = s' p) :
    e.sectionChartQuantization he t t' φ ψ hφ hψ a s =
      e.sectionChartQuantization he t t' φ ψ hφ hψ a s' := by
  rw [← sub_eq_zero, ← map_sub]
  exact sectionChartQuantization_eq_zero he t t' φ ψ hφ hψ a fun p hp ↦ by
    rw [ContMDiffSection.coe_sub, Pi.sub_apply, h hp, sub_self]

/-- A cutoff `ρ` equal to `1` on the support of `φ`, read on `M` through the chart, leaves the chart
quantization unchanged: its output is supported in `e⁻¹(supp φ)`. -/
theorem complexCutoffPullback_smul_sectionChartQuantization_of_eq_one
    {ρ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hρ : ∀ y ∈ tsupport φ, ρ y = 1)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    e.complexCutoffPullback he ρ 1 • e.sectionChartQuantization he t t' φ ψ hφ hψ a s =
      e.sectionChartQuantization he t t' φ ψ hφ hψ a s := by
  ext x
  rw [ContMDiffSection.smul_apply_of_normedAlgebra]
  by_cases hx : x ∈ e.source
  · rw [sectionChartQuantization_apply_of_mem he t t' φ ψ hφ hψ a s hx,
      e.complexCutoffPullback_apply_of_mem he _ _ hx, ← map_smul]
    congr 1
    by_cases hφx : φ (e x) = 0
    · simp [hφx]
    · simp [hρ _ (subset_tsupport _ hφx)]
  · rw [sectionChartQuantization_apply_of_notMem he t t' φ ψ hφ hψ a s hx, smul_zero]

/-- **Chart quantizations between bundles are properly supported.** For every compact set, one may
take `K' = e⁻¹(supp φ) ∪ e⁻¹(supp ψ)`: the output is always supported in `e⁻¹(supp φ)`, and it
vanishes when the input vanishes near `e⁻¹(supp ψ)`. -/
theorem isSectionProperlySupported_sectionChartQuantization :
    IsSectionProperlySupported (e.sectionChartQuantization he t t' φ ψ hφ hψ a) :=
  isSectionProperlySupported_iff.2 fun _ _ ↦ ⟨e.symm '' tsupport φ ∪ e.symm '' tsupport ψ,
    (e.isCompact_symm_image_tsupport φ).union (e.isCompact_symm_image_tsupport ψ),
    fun s _ ↦ (tsupport_sectionChartQuantization_subset he t t' φ ψ hφ hψ a s).trans
      subset_union_left,
    fun s hs p _ ↦ by
      rw [sectionChartQuantization_eq_zero he t t' φ ψ hφ hψ a fun q hq ↦
        (hs.filter_mono (nhdsSet_mono subset_union_right)).self_of_nhdsSet q hq,
        ContMDiffSection.coe_zero, Pi.zero_apply]⟩

/-- **The chart quantization in bases.** Let `(bᵢ)` be a basis of `V` and `(cⱼ)` a basis of `W`,
and let `ρ` and `ρ'` be real smooth functions on `M`, supported in the base sets of `t` and `t'`
and equal to `1` on `e⁻¹(supp ψ)` and `e⁻¹(supp φ)`. Then the chart quantization of `a` is the sum
over `i` and `j` of the scalar chart quantizations of the entries `cⱼ* ∘ a ∘ bᵢ` of `a`, applied
to the cut-off frame coefficients `ρ bᵢ*(t s)` and multiplied by the cut-off frame sections
`ρ' t'⁻¹ cⱼ`. -/
theorem sectionChartQuantization_eq_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (bV : Module.Basis ι ℂ V) (bW : Module.Basis κ ℂ W)
    {ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ : tsupport ρ ⊆ t.baseSet)
    (hρψ : ∀ y ∈ tsupport ψ, ρ (e.symm y) = 1)
    {ρ' : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ' : tsupport ρ' ⊆ t'.baseSet)
    (hρ'φ : ∀ y ∈ tsupport φ, ρ' (e.symm y) = 1) :
    e.sectionChartQuantization he t t' φ ψ hφ hψ a = ∑ i, ∑ j,
      (LinearMap.toSpanSingleton _ _ (t'.cutoffFrameSection ρ' hρ' (bW j))).restrictScalars ℂ ∘ₗ
        e.chartQuantization he φ ψ
          (a.map (Symbol.entryMap (bW.coord j).toContinuousLinearMap (bV i))) ∘ₗ
          t.cutoffFrameCoeff ρ hρ (bV.coord i).toContinuousLinearMap := by
  ext s x
  simp only [LinearMap.sum_apply, ContMDiffSection.coe_sum, Finset.sum_apply,
    LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply,
    ContMDiffSection.smul_apply_of_normedAlgebra, Trivialization.cutoffFrameSection_apply]
  by_cases hx : x ∈ e.source
  · simp only [sectionChartQuantization_apply_of_mem he t t' φ ψ hφ hψ a s hx,
      e.chartQuantization_apply_of_mem he φ ψ _ _ (cutoffPushforwardSchwartz_apply he ψ _) hx]
    by_cases hφx : φ (e x) = 0
    · simp [hφx]
    obtain ⟨hρx, hxt⟩ := eq_one_and_mem_of_apply_ne_zero hφ hρ'φ hx hφx
    -- Expand `Op(a) v` in the basis `(cⱼ)`, and each coordinate in the entries of `a`.
    have key : quantizeSchwartzValue a.toSymbol.coefficient
        (e.sectionCutoffPushforwardSchwartz he t ψ hψ s) (e x) = ∑ j, (∑ i,
          quantizeSchwartzValue
            (a.map (Symbol.entryMap (bW.coord j).toContinuousLinearMap (bV i))).toSymbol.coefficient
            (e.cutoffPushforwardSchwartz he ψ
              (t.cutoffFrameCoeff ρ hρ (bV.coord i).toContinuousLinearMap s)) (e x)) • bW j := by
      conv_lhs => rw [← bW.sum_repr (quantizeSchwartzValue a.toSymbol.coefficient _ (e x))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Module.Basis.coord_apply, ← LinearMap.coe_toContinuousLinearMap',
        Symbol.apply_quantizeSchwartzValue_eq_sum a.toSymbol bV]
      simp_rw [postcompCLM_sectionCutoffPushforwardSchwartz he t ψ hψ hρ hρψ,
        ClassicalSymbol.toSymbol_map]
    simp only [hρx, one_smul, ← t'.symmL_apply (R := ℂ) hxt]
    rw [key, Finset.smul_sum, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_assoc, map_smul, Finset.smul_sum, Finset.sum_smul]
  · simp [sectionChartQuantization_apply_of_notMem he t t' φ ψ hφ hψ a s hx,
      e.chartQuantization_apply_of_notMem he φ ψ _ _ hx]

/-- **Chart quantizations are classical pseudodifferential operators between bundles.** The
quantization of a classical symbol of order `m` with values in `V →L[ℂ] W` in a chart of the
maximal atlas and frames of `E` and `F`, localized by cutoffs with compact supports in the chart
target, is a classical pseudodifferential operator of order `m` from the sections of `E` to those
of `F`. -/
theorem sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators :
    e.sectionChartQuantization he t t' φ ψ hφ hψ a ∈
      sectionClassicalPseudodifferentialOperators m := by
  obtain ⟨ρ, hρ, hρψ⟩ := e.exists_tsupport_subset_eq_one he ψ
    (t.open_baseSet.mem_nhdsSet.2 hψ)
  obtain ⟨ρ', hρ', hρ'φ⟩ := e.exists_tsupport_subset_eq_one he φ
    (t'.open_baseSet.mem_nhdsSet.2 hφ)
  rw [sectionChartQuantization_eq_sum he t t' φ ψ hφ hψ a (Module.finBasis ℂ V)
    (Module.finBasis ℂ W) hρ hρψ hρ' hρ'φ]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionClassicalPseudodifferentialOperators
      (e.chartQuantization_mem_classicalPseudodifferentialOperators he φ ψ _) t ρ hρ _ _

end Basic

/-! ### Localization -/

section Localization

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (hE : e.source ⊆ t.baseSet)
  (hF : e.source ⊆ t'.baseSet)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

include hE hF

/-- **Localization.** Let `e` be a chart whose source lies in the base sets of `t` and `t'`, and
let `a` be the symbol of the compression `u ↦ φ · t' (P (t⁻¹ ((ψ u) ∘ e))) ∘ e⁻¹` of an operator
`P` from the sections of `E` to those of `F`. For all cutoffs `φ₁` and `ψ₁`, the chart quantization
of `a` localized by `φ₁` and `ψ₁` is `s ↦ (φ₁ φ ∘ e) · P ((ψ₁ ψ ∘ e) · s)`, where the cutoffs are
read on `M` through the chart and extended by `0`. -/
theorem sectionChartQuantization_eq_mul_smul_comp_comp_mul_smul
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {a : ClassicalSymbol n V W m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        φ y • t'.continuousLinearMapAt ℂ (e.symm y)
          (P (t.chartCutoffSection he hE ψ u) (e.symm y)))
    (φ₁ ψ₁ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    e.sectionChartQuantization he t t' φ₁ ψ₁
        ((e.symm_image_tsupport_subset_source φ₁).trans hF)
        ((e.symm_image_tsupport_subset_source ψ₁).trans hE) a =
      (e.complexCutoffPullback he φ₁ 1 * e.complexCutoffPullback he φ 1) •
        (P ∘ₗ ((e.complexCutoffPullback he ψ₁ 1 * e.complexCutoffPullback he ψ 1) •
          LinearMap.id)) := by
  -- The chart cut-off section of the reading of `s` by `ψ₁`, cut off by `ψ`, is `(ψ₁ ψ ∘ e) s`.
  have hsec (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
      t.chartCutoffSection he hE ψ (e.sectionCutoffPushforwardSchwartz he t ψ₁
        ((e.symm_image_tsupport_subset_source ψ₁).trans hE) s) =
        (e.complexCutoffPullback he ψ₁ 1 * e.complexCutoffPullback he ψ 1) • s := by
    ext y
    rw [ContMDiffSection.smul_apply_of_normedAlgebra]
    by_cases hy : y ∈ e.source
    · rw [t.chartCutoffSection_apply_of_mem he hE _ _ hy, sectionCutoffPushforwardSchwartz_apply,
        e.left_inv hy, ContMDiffMap.coe_mul, Pi.mul_apply,
        e.complexCutoffPullback_apply_of_mem he _ _ hy,
        e.complexCutoffPullback_apply_of_mem he _ _ hy, smul_smul,
        ← t.symmL_apply (R := ℂ) (hE hy), ← Complex.coe_smul, map_smul,
        t.symmL_continuousLinearMapAt (hE hy)]
      simp [Complex.real_smul, mul_comm]
    · simp [t.chartCutoffSection_apply_of_notMem he hE _ _ hy,
        e.complexCutoffPullback_apply_of_notMem he _ _ hy]
  ext s x
  rw [LinearMap.smul_apply, ContMDiffSection.smul_apply_of_normedAlgebra, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.id_apply]
  by_cases hx : x ∈ e.source
  · rw [sectionChartQuantization_apply_of_mem he t t' _ _ _ _ a s hx, ha, e.left_inv hx, hsec,
      ContMDiffMap.coe_mul, Pi.mul_apply, e.complexCutoffPullback_apply_of_mem he _ _ hx,
      e.complexCutoffPullback_apply_of_mem he _ _ hx, smul_smul, ← Complex.coe_smul, map_smul,
      t'.symmL_continuousLinearMapAt (hF hx)]
    simp [Complex.real_smul]
  · simp [sectionChartQuantization_apply_of_notMem he t t' _ _ _ _ a s hx,
      e.complexCutoffPullback_apply_of_notMem he _ _ hx]

/-- **Localization by larger cutoffs.** Let `e` be a chart whose source lies in the base sets of
`t` and `t'`, and let `a` be the symbol of the compression
`u ↦ φ · t' (P (t⁻¹ ((ψ u) ∘ e))) ∘ e⁻¹` of an operator `P` from the sections of `E` to those of
`F`. For cutoffs `φ₁` and `ψ₁` equal to `1` on the supports of `φ` and `ψ`, the chart quantization
of `a` localized by `φ₁` and `ψ₁` is `s ↦ (φ ∘ e) · P ((ψ ∘ e) · s)`, where `φ` and `ψ` are read on
`M` through the chart and extended by `0`. -/
theorem sectionChartQuantization_eq_smul_comp_comp_smul {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    {a : ClassicalSymbol n V W m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        φ y • t'.continuousLinearMapAt ℂ (e.symm y)
          (P (t.chartCutoffSection he hE ψ u) (e.symm y)))
    {φ₁ ψ₁ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφ₁ : ∀ y ∈ tsupport φ, φ₁ y = 1)
    (hψ₁ : ∀ y ∈ tsupport ψ, ψ₁ y = 1) :
    e.sectionChartQuantization he t t' φ₁ ψ₁
        ((e.symm_image_tsupport_subset_source φ₁).trans hF)
        ((e.symm_image_tsupport_subset_source ψ₁).trans hE) a =
      e.complexCutoffPullback he φ 1 • (P ∘ₗ (e.complexCutoffPullback he ψ 1 • LinearMap.id)) := by
  rw [sectionChartQuantization_eq_mul_smul_comp_comp_mul_smul he t t' hE hF ha, mul_comm,
    complexCutoffPullback_one_mul_complexCutoffPullback_one_of_tsupport_subset he hφ₁, mul_comm,
    complexCutoffPullback_one_mul_complexCutoffPullback_one_of_tsupport_subset he hψ₁]

/-- **Localization by smaller cutoffs.** Let `e` be a chart whose source lies in the base sets of
`t` and `t'`, and let `a` be the symbol of the compression
`u ↦ φ · t' (P (t⁻¹ ((ψ u) ∘ e))) ∘ e⁻¹` of an operator `P` from the sections of `E` to those of
`F`. For cutoffs `φ₁` and `ψ₁` on whose supports `φ` and `ψ` equal `1`, the chart quantization of
`a` localized by `φ₁` and `ψ₁` is `s ↦ (φ₁ ∘ e) · P ((ψ₁ ∘ e) · s)`: the symbol `a` is a full
symbol of `P` over the region where `φ` and `ψ` equal `1`. -/
theorem sectionChartQuantization_eq_smul_comp_comp_smul_of_eq_one
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {a : ClassicalSymbol n V W m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        φ y • t'.continuousLinearMapAt ℂ (e.symm y)
          (P (t.chartCutoffSection he hE ψ u) (e.symm y)))
    {φ₁ ψ₁ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφ₁ : ∀ y ∈ tsupport φ₁, φ y = 1)
    (hψ₁ : ∀ y ∈ tsupport ψ₁, ψ y = 1) :
    e.sectionChartQuantization he t t' φ₁ ψ₁
        ((e.symm_image_tsupport_subset_source φ₁).trans hF)
        ((e.symm_image_tsupport_subset_source ψ₁).trans hE) a =
      e.complexCutoffPullback he φ₁ 1 •
        (P ∘ₗ (e.complexCutoffPullback he ψ₁ 1 • LinearMap.id)) := by
  rw [sectionChartQuantization_eq_mul_smul_comp_comp_mul_smul he t t' hE hF ha,
    complexCutoffPullback_one_mul_complexCutoffPullback_one_of_tsupport_subset he hφ₁,
    complexCutoffPullback_one_mul_complexCutoffPullback_one_of_tsupport_subset he hψ₁]

/-- **Localized operators between bundles are chart quantizations.** Let `P` be a classical
pseudodifferential operator of order `m` from the sections of `E` to those of `F`, and `e` a chart
whose source lies in the base sets of `t` and `t'`. For cutoffs `φ` and `ψ` with compact supports in
the chart target, the operator `s ↦ (φ ∘ e) · P ((ψ ∘ e) · s)`, with `φ` and `ψ` read on `M`
through the chart and extended by `0`, is the chart quantization of a classical symbol of order `m`
with values in `V →L[ℂ] W`. -/
theorem exists_sectionChartQuantization_eq_smul_comp_comp_smul
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    ∃ (φ₁ ψ₁ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (a : ClassicalSymbol n V W m),
      e.sectionChartQuantization he t t' φ₁ ψ₁
          ((e.symm_image_tsupport_subset_source φ₁).trans hF)
          ((e.symm_image_tsupport_subset_source ψ₁).trans hE) a =
        e.complexCutoffPullback he φ 1 •
          (P ∘ₗ (e.complexCutoffPullback he ψ 1 • LinearMap.id)) := by
  obtain ⟨a, ha⟩ := exists_quantizeSchwartzValue_eq_apply_chartCutoffSection he t hE hP t' hF φ ψ
  obtain ⟨χ, hχ⟩ := φ.exists_eventually_eq_one_nhdsSet_tsupport_union (n := ⊤) ψ
  exact ⟨χ, χ, a, sectionChartQuantization_eq_smul_comp_comp_smul he t t' hE hF ha
    (fun y hy ↦ hχ.self_of_nhdsSet y (Or.inl hy)) fun y hy ↦ hχ.self_of_nhdsSet y (Or.inr hy)⟩

end Localization

end OpenPartialHomeomorph
