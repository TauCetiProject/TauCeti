/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Reading
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Symbol.Quantization
import TauCeti.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.UnitFrequency
import TauCeti.Topology.VectorBundle.FrameReading

/-!
# Continuous homogeneous symbols between vector bundles

Let `E` and `F` be complex vector bundles with finite-dimensional model fibres `V` and `W` over a
manifold `M` modelled on `ℝⁿ`. The principal symbols of the classical pseudodifferential operators
`Γ(E) → Γ(F)` of order `m` are the *smooth* positively homogeneous families of linear maps
`s(x, ξ) : E_x → F_x`, `ξ ∈ T*ₓM` (`TauCeti.sectionHomogeneousCotangentSymbols`). Their limits,
uniformly on the unit covectors, are only continuous. This file defines the space of *continuous*
positively homogeneous families of degree `m`
(`TauCeti.continuousSectionHomogeneousCotangentSymbols`), the symbols of the operators in the norm
closure of the classical operators of order `m`.

Continuity is tested on the readings of `s` in charts `c` of `M` and trivializations `t` of `E` and
`t'` of `F` (`Bundle.Trivialization.chartFrameReading`), as functions of a position `y` and a
frequency `u` with values in the linear maps `V → W`. A reading is meaningful where the point
`c⁻¹ y` lies in the base sets of `t` and `t'`, and homogeneous families have a singularity at the
zero frequency, so readings are considered on the open set
`Bundle.Trivialization.chartFrameDomain t t' c` of the pairs `(y, u)` with `c⁻¹ y` in the base sets
and `u ≠ 0`.

## Main definitions

* `Bundle.Trivialization.chartFrameDomain`: the positions over the base sets of two trivializations
  and the nonzero frequencies, in a chart.
* `TauCeti.continuousSectionHomogeneousCotangentSymbols n V E W F m`: the continuous positively
  homogeneous `Hom(E, F)`-valued symbols of degree `m` on the cotangent bundle.

## Main results

* `TauCeti.sectionHomogeneousCotangentSymbols_le_continuousSectionHomogeneousCotangentSymbols`:
  smooth homogeneous symbols are continuous.
* `TauCeti.eq_of_forall_chartFrameReading_eq`: positively homogeneous families are determined by
  their readings at unit frequencies over the cutoffs of a partition of unity.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5.
-/

public section

noncomputable section

open Bundle Set TauCeti
open scoped ContDiff Manifold Distributions Topology

/-! ### The domain of the readings -/

namespace Bundle.Trivialization

section Domain

variable {n : ℕ} {M V W : Type*} [TopologicalSpace M] [TopologicalSpace V] [TopologicalSpace W]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] {F : M → Type*}
  [TopologicalSpace (TotalSpace W F)]

/-- The domain of the readings in a chart `c` of `M` and trivializations `t`, `t'` of `E`, `F`: the
pairs `(y, u)` of a position `y` in the target of `c` with `c⁻¹ y` in the base sets of `t` and `t'`,
and a frequency `u ≠ 0`. -/
def chartFrameDomain (t : Trivialization V (π V E)) (t' : Trivialization W (π W F))
    (c : OpenPartialHomeomorph M (CoordinateSpace n)) :
    Set (CoordinateSpace n × CoordinateSpace n) :=
  (c.target ∩ c.symm ⁻¹' (t.baseSet ∩ t'.baseSet)) ×ˢ {u | u ≠ 0}

variable {t : Trivialization V (π V E)} {t' : Trivialization W (π W F)}
  {c : OpenPartialHomeomorph M (CoordinateSpace n)}

@[simp]
theorem mem_chartFrameDomain {z : CoordinateSpace n × CoordinateSpace n} :
    z ∈ t.chartFrameDomain t' c ↔
      (z.1 ∈ c.target ∧ c.symm z.1 ∈ t.baseSet ∧ c.symm z.1 ∈ t'.baseSet) ∧ z.2 ≠ 0 :=
  Iff.rfl

variable (t t' c) in
theorem isOpen_chartFrameDomain : IsOpen (t.chartFrameDomain t' c) :=
  (c.isOpen_inter_preimage_symm (t.open_baseSet.inter t'.open_baseSet)).prod isOpen_ne

/-- The positions over the support of a chart cutoff `θ` and the unit frequencies lie in the domain
of the readings when the image of the support lies in the base sets. -/
theorem tsupport_prod_sphere_subset_chartFrameDomain {θ : 𝓓(⟨c.target, c.open_target⟩, ℝ)}
    (hθ : c.symm '' tsupport θ ⊆ t.baseSet ∩ t'.baseSet) :
    tsupport θ ×ˢ Metric.sphere (0 : CoordinateSpace n) 1 ⊆ t.chartFrameDomain t' c :=
  fun z hz ↦ ⟨⟨θ.tsupport_subset hz.1, hθ (mem_image_of_mem _ hz.1)⟩,
    ne_zero_of_mem_unit_sphere ⟨z.2, hz.2⟩⟩

end Domain

end Bundle.Trivialization

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  {m : ℝ}

open Bundle.Trivialization (chartFrameDomain chartFrameReading chartFrameReading_apply
  mem_chartFrameDomain frameReading_apply)

/-! ### Homogeneous families are determined by readings at unit frequencies -/

/-- **Positively homogeneous families are determined at unit frequencies.** Let `cᵢ` be charts with
cutoffs `θᵢ` whose pullbacks add up to `1`, supported over trivializations `Tᵢ`, `T'ᵢ` of `E`, `F`.
Two positively homogeneous families of the same degree that vanish at the zero covectors and have
the same readings at the unit frequencies over the supports of the `θᵢ` are equal. -/
theorem eq_of_forall_chartFrameReading_eq [T2Space M] {ι : Type*} [Fintype ι]
    {c : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {θ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}
    (T : ι → Trivialization V (π V E)) [∀ i, (T i).IsLinear ℂ]
    (T' : ι → Trivialization W (π W F)) [∀ i, (T' i).IsLinear ℂ]
    (hθ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (θ i) 1 x = 1)
    (hθT : ∀ i, (c i).symm '' tsupport (θ i) ⊆ (T i).baseSet ∩ (T' i).baseSet)
    {G G' : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hG₀ : ∀ x, G x 0 = 0) (hG'₀ : ∀ x, G' x 0 = 0)
    (hG : ∀ x ξ (r : ℝ), 0 < r → G x (r • ξ) = ((r ^ m : ℝ) : ℂ) • G x ξ)
    (hG' : ∀ x ξ (r : ℝ), 0 < r → G' x (r • ξ) = ((r ^ m : ℝ) : ℂ) • G' x ξ)
    (h : ∀ i, ∀ y ∈ tsupport (θ i), ∀ u : CoordinateSpace n, ‖u‖ = 1 →
      chartFrameReading (T i) (T' i) (c i) G (y, u) =
        chartFrameReading (T i) (T' i) (c i) G' (y, u)) :
    G = G' := by
  funext x ξ
  by_cases hξ : ξ = 0
  · rw [hξ, hG₀, hG'₀]
  obtain ⟨i, y, hy, rfl, u, hu, r, hr, rfl⟩ :=
    exists_mem_tsupport_eq_smul_innerSL_comp_mvfderiv hc (hθ x) hξ
  have hb := hθT i (mem_image_of_mem _ hy)
  rw [hG _ _ _ hr, hG' _ _ _ hr]
  refine congrArg _ (((T i).frameReadingEquiv ℂ (T' i) hb.1 hb.2).injective ?_)
  simpa only [chartFrameReading_apply, Trivialization.frameReadingEquiv_apply] using h i y hy u hu

/-! ### Continuous homogeneous symbols -/

variable [VectorBundle ℂ V E] [VectorBundle ℂ W F]

variable (n V E W F m) in
/-- The **continuous positively homogeneous `Hom(E, F)`-valued symbols of degree `m`** on the
cotangent bundle: the families of linear maps `s(x, ξ) : E_x → F_x`, for `x ∈ M` and `ξ ∈ T*ₓM`,
that vanish at the zero covector, satisfy `s(x, r ξ) = r ^ m s(x, ξ)` for `r > 0`, and whose
readings in the charts of the maximal atlas and the trivializations of `E` and `F` in their atlases
are continuous at the nonzero frequencies. -/
def continuousSectionHomogeneousCotangentSymbols :
    Submodule ℂ ((x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x) where
  carrier := {s | (∀ x, s x 0 = 0) ∧
    (∀ x ξ (r : ℝ), 0 < r → s x (r • ξ) = ((r ^ m : ℝ) : ℂ) • s x ξ) ∧
    ∀ c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M,
      ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
        (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'],
        ContinuousOn (chartFrameReading t t' c s) (chartFrameDomain t t' c)}
  zero_mem' := by
    refine ⟨fun x ↦ rfl, fun x ξ r _ ↦ by simp, fun c _ t _ t' _ ↦ ?_⟩
    exact continuousOn_const.congr fun z _ ↦ t.chartFrameReading_zero t' c z
  add_mem' {s s'} hs hs' := by
    refine ⟨fun x ↦ by simp [hs.1 x, hs'.1 x], fun x ξ r hr ↦ by
      simp [hs.2.1 x ξ r hr, hs'.2.1 x ξ r hr], fun c hc t _ t' _ ↦ ?_⟩
    exact ((hs.2.2 c hc t t').add (hs'.2.2 c hc t t')).congr fun z _ ↦
      t.chartFrameReading_add t' c s s' z
  smul_mem' a s hs := by
    refine ⟨fun x ↦ by simp [hs.1 x], fun x ξ r hr ↦ by
      simp [hs.2.1 x ξ r hr, smul_comm a], fun c hc t _ t' _ ↦ ?_⟩
    exact ((hs.2.2 c hc t t').const_smul a).congr fun z _ ↦
      t.chartFrameReading_const_smul t' c a s z

variable {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}

theorem mem_continuousSectionHomogeneousCotangentSymbols_iff :
    s ∈ continuousSectionHomogeneousCotangentSymbols n V E W F m ↔
      (∀ x, s x 0 = 0) ∧
      (∀ x ξ (r : ℝ), 0 < r → s x (r • ξ) = ((r ^ m : ℝ) : ℂ) • s x ξ) ∧
      ∀ c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M,
        ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
          (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'],
          ContinuousOn (chartFrameReading t t' c s) (chartFrameDomain t t' c) :=
  Iff.rfl

variable [T2Space M] [FiniteDimensional ℂ W] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

/-- The readings of a smooth homogeneous symbol are continuous at the nonzero frequencies. -/
theorem continuousOn_chartFrameReading_of_mem_sectionHomogeneousCotangentSymbols
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E W F m)
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] :
    ContinuousOn (chartFrameReading t t' c s) (chartFrameDomain t t' c) := by
  intro z hz
  obtain ⟨⟨hzc, hzt⟩, hz0⟩ := mem_chartFrameDomain.1 hz
  -- Near `z` the reading is the smooth matrix of `s` through a cutoff equal to `1` near `c⁻¹ y`.
  obtain ⟨φ, hφ, hφ1⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one
    (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)
    ((t.open_baseSet.inter t'.open_baseSet).mem_nhds hzt)
  obtain ⟨A, hA, hAs⟩ := exists_contDiffOn_frameMatrix hs hc hφ
  have hAz : ContinuousAt A z := hA.continuousOn.continuousAt
    ((c.open_target.prod isOpen_ne).mem_nhds ⟨hzc, hz0⟩)
  refine (hAz.congr ?_).continuousWithinAt
  have hsymm : ContinuousAt (fun q : CoordinateSpace n × CoordinateSpace n ↦ c.symm q.1) z :=
    (c.continuousAt_symm hzc).comp continuousAt_fst
  filter_upwards [hsymm.eventually hφ1, hsymm.eventually (t.open_baseSet.mem_nhds hzt.1)]
    with q hq hqt
  ext v
  rw [hAs q hq, chartFrameReading_apply, frameReading_apply, t.symmL_apply hqt]

/-- **Smooth homogeneous symbols are continuous.** -/
theorem sectionHomogeneousCotangentSymbols_le_continuousSectionHomogeneousCotangentSymbols :
    sectionHomogeneousCotangentSymbols n V E W F m ≤
      continuousSectionHomogeneousCotangentSymbols n V E W F m :=
  fun _ hs ↦ ⟨apply_zero_of_mem_sectionHomogeneousCotangentSymbols hs,
    fun x ξ _ hr ↦ apply_smul_covector_of_mem_sectionHomogeneousCotangentSymbols hs x ξ hr,
    fun _ hc t _ t' _ ↦
      continuousOn_chartFrameReading_of_mem_sectionHomogeneousCotangentSymbols hs hc t t'⟩

end TauCeti
