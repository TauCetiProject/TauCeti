/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Density.Integral
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartCutoffs
public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocallyIntegrable
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Geometry.Manifold.Density.Regularity
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Distributional sections of locally integrable sections

Let `W → M` be a smooth real vector bundle with model fibre `G` over a manifold modelled on a
finite-dimensional space `E`. Its distributional sections (`TauCeti.BundleDistribution`) act on the
tests `φ` of the dual-density bundle `W →L |Λ|` (`TauCeti.DualDensityTest`). A section `u` of `W`
pairs with such a test to the density `x ↦ φ x (u x)`, which can be integrated over `M` without a
measure (`TauCeti.integralDensity`). When `M` is Hausdorff, σ-compact and boundaryless, this
construction sends a locally integrable `u` to the distributional section
`TauCeti.BundleDistribution.ofSection I G u`. This is the bundle
analogue of Mathlib's `Distribution.ofFun`, and follows its convention: the functional is zero when
`u` is not locally integrable, and `TauCeti.BundleDistribution.ofSection_apply` /
`TauCeti.BundleDistribution.ofSection_eq_zero_of_not_locallyIntegrableSection` correspond to
`Distribution.ofFun_apply` / `Distribution.ofFun_eq_zero`.

Local integrability and almost everywhere equality are checked on chart covers in
`TauCeti.Geometry.Manifold.VectorBundle.Section.LocallyIntegrable`. The distributional section of
a locally integrable section depends only on these representatives up to almost everywhere
equality (`TauCeti.BundleDistribution.ofSection_congr_ae`).

In a preferred chart the paired density is the pointwise pairing of the local representatives
(`TauCeti.RoughDensity.inChartAt_pairing`). On a compact subset of the common chart and frame
domain, the test gives a continuous field of covectors and the section is integrable. The same
argument works for any continuous dual-density section whose pairing has compact support on a
`C¹` manifold with corners (`TauCeti.LocallyIntegrableSection.integrableDensity_of_continuous`).
For tests the compact support is automatic (`TauCeti.LocallyIntegrableSection.integrableDensity`).

For a test function `ψ` extended through a restriction of a preferred chart, the pairing is the
integral of `ψ` against the local representative of `u` (`TauCeti.integralDensity_chartTestCLM`).
Every test supported in a fixed compact set is a finite sum of such extensions along chart cutoffs
(`TauCeti.ChartCutoffs`). This proves continuity of the pairing on each fixed-compact support stage
and hence on the test space. The local representative of the resulting distribution is the
distribution of the local representative of `u`
(`TauCeti.chartDistributionCLM_ofSection_apply_apply`).

## Main declarations

* `TauCeti.BundleDistribution.ofSection`: the distributional section of a section, zero unless
  the section is locally integrable, with `TauCeti.BundleDistribution.ofSection_apply`,
  `TauCeti.BundleDistribution.ofSection_zero`, `TauCeti.BundleDistribution.ofSection_add` (for
  bundle tests `TauCeti.BundleDistribution.ofSection_coe_add`),
  `TauCeti.BundleDistribution.ofSection_smul` and `TauCeti.BundleDistribution.ofSection_sum`; it
  only depends on the readings almost everywhere (`TauCeti.BundleDistribution.ofSection_congr_ae`).
* `TauCeti.trivializationAt_scalarDensity_apply_one`, `TauCeti.coordChangeL_scalarDensity_apply`:
  the preferred frames of the scalar dual densities `ℝ →L |Λ|` read a dual density through its value
  at `1`, and change by the absolute determinant of the chart transition.
* `TauCeti.integralDensity_chartTestCLM`: the pairing with a test extended through a restriction
  of a preferred chart.
* `TauCeti.chartDistributionCLM_ofSection_apply_apply`: the local representative.

## References

* J. J. Duistermaat, J. A. C. Kolk, *Distributions: Theory and Applications*, Birkhäuser, 2010,
  §§16, 19 (densities and distributional sections on manifolds).
* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 16, Densities.
-/

public section

noncomputable section

open Bundle Set MeasureTheory
open scoped Manifold ContDiff Distributions

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-! ### Preferred frames of dual densities -/

section PreferredFrames

variable [IsManifold I 1 M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℝ G W]

/-- **Paired densities in preferred charts.** Read in the preferred chart at `α` and the fixed basis
of the model, the density `x ↦ φ x (u x)` paired from a section `φ` of the dual-density bundle and
a section `u` of `W` is the reading of `φ` in the preferred frame of the dual-density bundle,
applied to the reading of `u` in the preferred trivialization of `W`. -/
theorem RoughDensity.inChartAt_pairing (φ : (x : M) → W x →L[ℝ] DensityBundle I M x)
    (u : (x : M) → W x)
    (α : M) {y : E} (hy : y ∈ (extChartAt I α).target)
    (hyb : (extChartAt I α).symm y ∈ (trivializationAt G W α).baseSet) :
    RoughDensity.inChartAt (fun x ↦ φ x (u x)) (Module.finBasis ℝ E) α y =
      (trivializationAt (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x) α
        ⟨(extChartAt I α).symm y, φ ((extChartAt I α).symm y)⟩).2
        (trivializationAt G W α ⟨(extChartAt I α).symm y, u ((extChartAt I α).symm y)⟩).2 := by
  have hxd : (extChartAt I α).symm y ∈ (trivializationAt ℝ (DensityBundle I M) α).baseSet := by
    simpa [TauCeti.Density.trivializationAt_eq, ← extChartAt_source] using
      (extChartAt I α).map_target hy
  rw [RoughDensity.inChartAt_finBasis_eq_trivializationAt _ α hy, hom_trivializationAt_apply,
    ContinuousLinearMap.inCoordinates_eq hyb hxd,
    Trivialization.apply_eq_prod_continuousLinearEquivAt ℝ _ _ hyb]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  rw [Trivialization.continuousLinearEquivAt_apply]

/-- In the preferred frame at `α`, a scalar dual density `L : ℝ →L |Λ|` at a point of the chart
domain is read through its value `L 1`, read in the preferred frame of the density line. -/
theorem trivializationAt_scalarDensity_apply_one {α x : M} (hα : x ∈ (extChartAt I α).source)
    (L : Trivial M ℝ x →L[ℝ] DensityBundle I M x) :
    (trivializationAt (ℝ →L[ℝ] ℝ) (fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) α
      ⟨x, L⟩).2 1 = (trivializationAt ℝ (DensityBundle I M) α ⟨x, L 1⟩).2 := by
  classical
  -- The paired densities in a chart only see the value of the section at the point.
  let φ : (y : M) → Trivial M ℝ y →L[ℝ] DensityBundle I M y := Pi.single x L
  have h := RoughDensity.inChartAt_pairing (G := ℝ) (W := Trivial M ℝ) φ (fun _ ↦ (1 : ℝ)) α
    ((extChartAt I α).map_source hα) (by simp)
  rw [RoughDensity.inChartAt_finBasis_eq_trivializationAt _ α ((extChartAt I α).map_source hα),
    (extChartAt I α).left_inv hα] at h
  simpa [φ] using h.symm

/-- The preferred frames of the scalar dual densities at `α` and `β` differ by the absolute
determinant of the derivative of the chart transition `ext_β ∘ ext_α⁻¹`. -/
theorem coordChangeL_scalarDensity_apply {α β x : M}
    (hα : x ∈ (extChartAt I α).source) (hβ : x ∈ (extChartAt I β).source) (w : ℝ →L[ℝ] ℝ) :
    (trivializationAt (ℝ →L[ℝ] ℝ) (fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) β).coordChangeL
      ℝ (trivializationAt (ℝ →L[ℝ] ℝ) (fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) α) x w =
      |(fderivWithin ℝ (extChartAt I β ∘ (extChartAt I α).symm) (range I)
        (extChartAt I α x)).det| • w := by
  have hb (γ : M) (hγ : x ∈ (extChartAt I γ).source) : x ∈ (trivializationAt (ℝ →L[ℝ] ℝ)
      (fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) γ).baseSet := by
    rw [hom_trivializationAt_baseSet, DensityBundle.baseSet_trivializationAt]
    exact ⟨by simp, by rwa [← extChartAt_source (I := I)]⟩
  ext
  rw [Trivialization.coordChangeL_apply _ _ ⟨hb β hβ, hb α hα⟩,
    trivializationAt_scalarDensity_apply_one hα,
    DensityBundle.trivializationAt_apply_eq_abs_det_mul hα hβ,
    ← trivializationAt_scalarDensity_apply_one hβ, Trivialization.apply_mk_symm _ (hb β hβ)]
  simp

/-! ### Restrictions of a preferred chart -/

section ChartRestriction

variable {α : M} (c : OpenPartialHomeomorph M E)
  (hct : c.source ⊆ (trivializationAt (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle I M x) α).baseSet)
  (hcα : ∀ x ∈ c.source, c x = extChartAt I α x)

include hct

/-- A chart whose source lies over the base set of the preferred frame of the dual-density bundle
at `α` has its source in the chart source and in the base set of `W` at `α`. -/
theorem source_subset_of_subset_baseSet :
    c.source ⊆ (chartAt H α).source ∩ (trivializationAt G W α).baseSet := by
  intro x hx
  have h := hct hx
  rw [hom_trivializationAt_baseSet, DensityBundle.baseSet_trivializationAt] at h
  exact ⟨h.2, h.1⟩

include hcα

/-- A restriction of the preferred chart at `α` has the inverse of the preferred chart. -/
theorem symm_eq_extChartAt_symm {y : E} (hy : y ∈ c.target) :
    c.symm y = (extChartAt I α).symm y := by
  have hx := c.map_target hy
  have hxs : c.symm y ∈ (extChartAt I α).source := by
    rw [extChartAt_source]
    exact (source_subset_of_subset_baseSet c hct hx).1
  rw [← c.right_inv hy, c.left_inv hx, hcα _ hx, (extChartAt I α).left_inv hxs]

/-- The target of a restriction of the preferred chart at `α` lies where the readings at `α` are
defined. -/
theorem target_subset_inter_preimage_baseSet :
    c.target ⊆ (extChartAt I α).target ∩
      (extChartAt I α).symm ⁻¹' (trivializationAt G W α).baseSet := by
  intro y hy
  have hx := c.map_target hy
  have h := source_subset_of_subset_baseSet c hct hx
  refine ⟨?_, by rw [mem_preimage, ← symm_eq_extChartAt_symm c hct hcα hy]; exact h.2⟩
  rw [← c.right_inv hy, hcα _ hx]
  exact (extChartAt I α).map_source (by rw [extChartAt_source]; exact h.1)

variable [MeasurableSpace E] [BorelSpace E] {u : (x : M) → W x} in
/-- The reading at `α` of a locally integrable section is locally integrable on the target of a
restriction of the preferred chart at `α`. -/
theorem LocallyIntegrableSection.locallyIntegrableOn_target
    (hu : LocallyIntegrableSection I G u) :
    LocallyIntegrableOn (FirstJetBundle.localRep I G u α) c.target (Module.finBasis ℝ E).addHaar :=
  (hu.locallyIntegrableOn α).mono_set (target_subset_inter_preimage_baseSet c hct hcα)

end ChartRestriction

/-! ### Pairing with a continuous dual-density section -/

variable [MeasurableSpace E] [BorelSpace E] {u : (x : M) → W x} in
/-- Pairing a locally integrable section with a continuous dual-density section gives an
integrable density whenever the pairing has compact support. Only the pairing itself needs
compact support, so either factor may supply it. -/
theorem LocallyIntegrableSection.integrableDensity_of_continuous
    (hu : LocallyIntegrableSection I G u) (φ : (x : M) → W x →L[ℝ] DensityBundle I M x)
    (hφ : Continuous fun x ↦ TotalSpace.mk' (G →L[ℝ] ℝ) x (φ x))
    (hc : IsCompact (_root_.tsupport (α := Density E (Module.finrank ℝ E))
      fun x ↦ φ x (u x))) : IntegrableDensity fun x ↦ φ x (u x) := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  choose U K hU hx _ hs hK ht hb hUK using fun α : M ↦
    exists_precompact_extChartAt_neighborhood_of_isOpen (I := I)
      (trivializationAt (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x) α).open_baseSet
      (FiberBundle.mem_baseSet_trivializationAt _ _ α)
  refine RoughDensity.integrableDensity_of_open_cover _ hc (Module.finBasis ℝ E) id U hU
    (fun α ↦ by simpa only [id, extChartAt_source] using hs α)
    (fun x _ ↦ mem_iUnion.2 ⟨x, hx x⟩) fun α ↦ ?_
  have hW : K α ⊆ (extChartAt I α).symm ⁻¹' (trivializationAt G W α).baseSet := by
    intro y hy
    have h := hb α hy
    rw [mem_preimage, hom_trivializationAt_baseSet] at h
    exact h.1
  have hi := (hu.locallyIntegrableOn α).integrableOn_compact_subset (subset_inter (ht α) hW)
    (hK α)
  have hcoord := (hφ.continuousOn_localRep I α).mono
    (subset_inter (ht α) (hb α))
  refine IntegrableOn.mono_set ?_ (hUK α)
  refine (hi.continuousOn_clm_apply hcoord (hK α)).congr_fun ?_ (hK α).measurableSet
  intro y hy
  simp only [FirstJetBundle.localRep_apply]
  exact (RoughDensity.inChartAt_pairing φ u α (ht α hy) (hW hy)).symm

end PreferredFrames

/-! ### Pairing sections with dual-density tests -/

variable [IsManifold I ∞ M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℝ G W]

local notation "𝒯" => trivializationAt (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x)

section Pairing

variable [MeasurableSpace E] [BorelSpace E] {u : (x : M) → W x}

/-- Pairing a locally integrable section with a dual-density test gives an integrable density.
This is local on the compact support of the test, even for manifolds with boundary. -/
theorem LocallyIntegrableSection.integrableDensity (hu : LocallyIntegrableSection I G u)
    (φ : DualDensityTest I M G W) : IntegrableDensity fun x ↦ φ x (u x) :=
  let σ := (BundleTest.ofCompactlySupported I _ _).symm φ
  hu.integrableDensity_of_continuous φ φ.contMDiff.continuous
    ((ContMDiffSection.mem_compactlySupported.1 σ.property).of_isClosed_subset
      (isClosed_tsupport _) (σ.val.closure_clm_section_apply_ne_zero_subset u))

/-- Pairing a locally integrable section with dual-density tests, as a linear functional. -/
private def BundleDistribution.ofSectionₗ (hu : LocallyIntegrableSection I G u) :
    DualDensityTest I M G W →ₗ[ℝ] ℝ where
  toFun φ := integralDensity fun x ↦ φ x (u x)
  map_add' φ ψ := by
    have h : (fun x ↦ (φ + ψ) x (u x) : RoughDensity I M (Module.finrank ℝ E)) =
        (fun x ↦ φ x (u x)) + fun x ↦ ψ x (u x) := by
      funext x
      rw [BundleTest.add_apply]
      -- Sums of maps and of densities are both pointwise.
      rfl
    rw [h, integralDensity_add (hu.integrableDensity φ) (hu.integrableDensity ψ)]
  map_smul' a φ := by
    have h : (fun x ↦ (a • φ) x (u x) : RoughDensity I M (Module.finrank ℝ E)) =
        a • fun x ↦ φ x (u x) := by
      funext x
      rw [BundleTest.smul_apply]
      -- Multiples of maps and of densities are both pointwise.
      rfl
    rw [h, integralDensity_smul, smul_eq_mul, RingHom.id_apply]

end Pairing

variable [T2Space M] [I.Boundaryless] [SigmaCompactSpace M] in
/-- Chart cutoffs along the preferred charts restricted to the base sets of the preferred
trivializations of the dual-density bundle. -/
private theorem exists_chartCutoffs :
    ∃ A : ChartCutoffs I M ⊤ M, (∀ α, (A.chart α).source ⊆ (𝒯 α).baseSet) ∧
      ∀ α, ∀ x ∈ (A.chart α).source, A.chart α x = extChartAt I α x := by
  obtain ⟨A, hA⟩ := ChartCutoffs.exists_chart_eq
    (baseSetChart (G →L[ℝ] ℝ) I (fun x ↦ W x →L[ℝ] DensityBundle I M x))
    (contMDiffOn_baseSetChart (n := ((⊤ : ℕ∞) : ℕ∞ω)) _)
    (contMDiffOn_baseSetChart_symm (n := ((⊤ : ℕ∞) : ℕ∞ω)) _) (mem_baseSetChart_source _)
  refine ⟨A, fun α ↦ hA ▸ baseSetChart_source_subset _ α, fun α x _ ↦ ?_⟩
  rw [hA, coe_baseSetChart]

/-! ### Pairing a section with a test in one chart -/

variable [MeasurableSpace E] [BorelSpace E] [ContMDiffVectorBundle ∞ G W I] [T2Space M]
  {u : (x : M) → W x}

section ChartPairing

variable {α : M}
  (c : OpenPartialHomeomorph M E) (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source)
  (hct : c.source ⊆ (trivializationAt (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle I M x) α).baseSet)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The density paired with a test extended through a chart has compact support in the chart
source. -/
private theorem isCompact_tsupport_pairing_chartTestCLM_and_subset_source
    (ψ : 𝓓(⟨c.target, c.open_target⟩, G →L[ℝ] ℝ)) :
    IsCompact (_root_.tsupport (α := Density E (Module.finrank ℝ E)) fun x ↦
        ((𝒯 α).chartTestCLM c hc hct ψ) x (u x)) ∧
      _root_.tsupport (α := Density E (Module.finrank ℝ E)) (fun x ↦
        ((𝒯 α).chartTestCLM c hc hct ψ) x (u x)) ⊆ c.source := by
  rw [Bundle.Trivialization.coe_chartTestCLM]
  let σ := (𝒯 α).chartTestSection (n := ⊤) c hc hct ψ
  have hsub := σ.val.closure_clm_section_apply_ne_zero_subset u
  have hK := ContMDiffSection.mem_compactlySupported.1 σ.property
  exact ⟨hK.of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans ((𝒯 α).tsupport_chartTestSection_subset_source c hc hct ψ)⟩

variable (hcα : ∀ x ∈ c.source, c x = extChartAt I α x)

include hcα

omit [MeasurableSpace E] [BorelSpace E] in
/-- In a restriction `c` of the preferred chart at `α`, the density paired from a section `u` and
the extension of a test function `ψ` through `c` and the preferred frame is read as
`y ↦ ψ y (u read at y)`. -/
private theorem inChartAt_chartTestCLM (ψ : 𝓓(⟨c.target, c.open_target⟩, G →L[ℝ] ℝ)) (y : E) :
    RoughDensity.inChartAt
        (fun x ↦ ((𝒯 α).chartTestCLM c hc hct ψ) x (u x)) (Module.finBasis ℝ E) α y =
      ψ y (FirstJetBundle.localRep I G u α y) := by
  by_cases hy : y ∈ c.target
  · have hx := c.map_target hy
    have hyt := target_subset_inter_preimage_baseSet c hct hcα hy
    rw [RoughDensity.inChartAt_pairing _ _ _ hyt.1 hyt.2, ← symm_eq_extChartAt_symm c hct hcα hy,
      Bundle.Trivialization.chartTestCLM_apply_of_mem _ _ _ _ _ hx, c.right_inv hy,
      Trivialization.symmL_apply _ (hct hx), Trivialization.apply_mk_symm _ (hct hx),
      FirstJetBundle.localRep_apply, symm_eq_extChartAt_symm c hct hcα hy]
  · rw [ψ.zero_on_compl hy, Pi.zero_apply, zero_apply]
    by_cases hyt : y ∈ (extChartAt I α).target
    · have hxc : (extChartAt I α).symm y ∉ c.source := fun hx ↦ by
        have h := c.map_source hx
        rw [hcα _ hx, (extChartAt I α).right_inv hyt] at h
        exact hy h
      rw [RoughDensity.inChartAt_of_mem_target _ _ _ hyt,
        Bundle.Trivialization.chartTestCLM_apply_of_notMem _ _ _ _ _ hxc]
      -- The zero map gives the zero density, whose value on any basis is zero.
      rfl
    · exact RoughDensity.inChartAt_of_notMem_target _ _ _ hyt

/-- The density paired from a section with locally integrable reading and a test extended through a
restriction of the preferred chart at `α` and the preferred frame is integrable. -/
private theorem integrableDensity_chartTestCLM
    (hu : LocallyIntegrableOn (FirstJetBundle.localRep I G u α) c.target
      (Module.finBasis ℝ E).addHaar)
    (ψ : 𝓓(⟨c.target, c.open_target⟩, G →L[ℝ] ℝ)) :
    IntegrableDensity fun x ↦
      ((𝒯 α).chartTestCLM c hc hct ψ) x (u x) := by
  obtain ⟨hK, hs⟩ := isCompact_tsupport_pairing_chartTestCLM_and_subset_source c hc hct ψ (u := u)
  rw [RoughDensity.integrableDensity_iff_of_tsupport_subset_chart (Module.finBasis ℝ E) α hK
    (hs.trans fun x hx ↦ (source_subset_of_subset_baseSet c hct hx).1)]
  have h := ψ.integrable_bilin (ContinuousLinearMap.id ℝ (G →L[ℝ] ℝ)) hu
    (μ := (Module.finBasis ℝ E).addHaar)
  exact h.congr (ae_of_all _ fun y ↦ (inChartAt_chartTestCLM c hc hct hcα ψ y).symm)

/-- The integral of the density paired from a locally integrable section and a test extended
through a restriction of the preferred chart at `α` and the preferred frame is the integral of the
test against the reading of the section, provided that reading is locally integrable on the chart
target. -/
theorem integralDensity_chartTestCLM
    (hu : LocallyIntegrableOn (FirstJetBundle.localRep I G u α) c.target
      (Module.finBasis ℝ E).addHaar)
    (ψ : 𝓓(⟨c.target, c.open_target⟩, G →L[ℝ] ℝ)) :
    integralDensity (fun x ↦
      ((𝒯 α).chartTestCLM c hc hct ψ) x (u x)) =
      TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.id ℝ (G →L[ℝ] ℝ))
        (Module.finBasis ℝ E).addHaar (FirstJetBundle.localRep I G u α) ψ := by
  obtain ⟨-, hs⟩ := isCompact_tsupport_pairing_chartTestCLM_and_subset_source c hc hct ψ (u := u)
  rw [integralDensity_eq_integral_inChartAt (integrableDensity_chartTestCLM c hc hct hcα hu ψ)
      (Module.finBasis ℝ E) α fun x hx ↦ by
        rw [extChartAt_source]
        exact (source_subset_of_subset_baseSet c hct (hs (subset_tsupport _ hx))).1,
    TestFunction.integralAgainstBilinCLM_eq_integral hu]
  simp_rw [inChartAt_chartTestCLM c hc hct hcα ψ, ContinuousLinearMap.id_apply]

end ChartPairing

/-! ### From local pairings to a global functional -/

section Global

/-- For a test supported in `K`, the pairing is the sum of its chart integrals over the
cutoffs meeting `K`. -/
private theorem integralDensity_eq_sum (hu : LocallyIntegrableSection I G u)
    (A : ChartCutoffs I M ⊤ M) (hA : ∀ α, (A.chart α).source ⊆ (𝒯 α).baseSet)
    (hAα : ∀ α, ∀ x ∈ (A.chart α).source, A.chart α x = extChartAt I α x)
    (φ : DualDensityTest I M G W) {K : Set M} (hK : IsCompact K)
    (hφ : closure {x | φ x ≠ 0} ⊆ K) :
    integralDensity (fun x ↦ φ x (u x)) = ∑ α ∈ A.meeting K hK,
      TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.id ℝ (G →L[ℝ] ℝ))
        (Module.finBasis ℝ E).addHaar (FirstJetBundle.localRep I G u α)
        (A.localize (fun α ↦ 𝒯 α) hA α φ) := by
  have hd : (fun x ↦ φ x (u x) : RoughDensity I M (Module.finrank ℝ E)) =
      ∑ α ∈ A.meeting K hK, fun x ↦ ((𝒯 α).chartTestCLM (A.chart α) (A.contMDiffOn_chart α)
        (hA α) (A.localize (fun α ↦ 𝒯 α) hA α φ)) x (u x) := by
    conv_lhs => rw [← A.sum_chartTestCLM_localize (fun α ↦ 𝒯 α) hA hK hφ]
    funext x
    rw [BundleTest.sum_apply, sum_apply, Finset.sum_apply]
  have hi (α : M) (_ : α ∈ A.meeting K hK) := hu.integrableDensity
    ((𝒯 α).chartTestCLM (A.chart α) (A.contMDiffOn_chart α) (hA α)
      (A.localize (fun α ↦ 𝒯 α) hA α φ))
  rw [hd, integralDensity_sum _ _ hi]
  exact Finset.sum_congr rfl fun α _ ↦ integralDensity_chartTestCLM _ _ _ (hAα α)
    (hu.locallyIntegrableOn_target (A.chart α) (hA α) (hAα α)) _

variable [I.Boundaryless] [SigmaCompactSpace M]

namespace BundleDistribution

/-- Pairing a locally integrable section with dual-density tests is continuous: on the tests
supported in a fixed compact set it is a finite sum of chart localizations integrated against the
readings of the section. -/
private theorem continuous_ofSectionₗ (hu : LocallyIntegrableSection I G u) :
    Continuous (ofSectionₗ hu) := by
  obtain ⟨A, hA, hAα⟩ := exists_chartCutoffs (I := I) (G := G) (W := W)
  let := ContMDiffSection.frameTopology (I := I) (n := ∞) (fun x : M ↦ 𝒯 x)
    (fun x ↦ ⟨_, (𝒯 x).open_baseSet⟩) fun _ ↦ subset_rfl
  refine (BundleTest.continuous_iff_continuous_comp (ofSectionₗ hu)).2 fun K ↦ ?_
  have heq : ⇑(ofSectionₗ hu) ∘ BundleTest.ofCompactlySupported _ _ _ ∘
      ContMDiffSection.ofSupportedIn K = fun σ ↦ ∑ α ∈ A.meeting K K.isCompact,
        TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.id ℝ (G →L[ℝ] ℝ))
          (Module.finBasis ℝ E).addHaar (FirstJetBundle.localRep I G u α)
          (A.localize (fun α ↦ 𝒯 α) hA α
            (BundleTest.ofCompactlySupported _ _ _ (ContMDiffSection.ofSupportedIn K σ))) :=
    funext fun σ ↦ integralDensity_eq_sum hu A hA hAα _ K.isCompact
      (BundleTest.tsupport_ofSupportedIn_subset K σ)
  rw [heq]
  exact continuous_finsetSum _ fun α _ ↦
    ((TestFunction.integralAgainstBilinCLM _ _ _).comp
      (A.localize (fun α ↦ 𝒯 α) hA α)).continuous.comp
      (BundleTest.continuous_ofSupportedIn K)

variable (I G) in
open scoped Classical in
/-- The **distributional section of a locally integrable section** `u` of `W`: the functional
`φ ↦ ∫ φ (u)` on the dual-density tests, integrating the density `x ↦ φ x (u x)`. This is the
bundle analogue of Mathlib's `Distribution.ofFun`, and follows its convention of being zero when
the input is not locally integrable. -/
def ofSection (u : (x : M) → W x) : BundleDistribution I M G W :=
  if hu : LocallyIntegrableSection I G u then
    -- Keep the compact-convergence type on this branch so `rw` can reduce the conditional
    -- in `ofSection_apply`. A bare record elaborates as an ordinary continuous linear map.
    show BundleDistribution I M G W from { ofSectionₗ hu with cont := continuous_ofSectionₗ hu }
  else 0

/-- A locally integrable section acts on a dual-density test by integrating the paired
density. -/
theorem ofSection_apply (hu : LocallyIntegrableSection I G u)
    (φ : DualDensityTest I M G W) :
    ofSection I G u φ = integralDensity fun x ↦ φ x (u x) := by
  rw [ofSection, dite_eq_left hu]
  -- The continuous linear map in the integrable branch applies `ofSectionₗ hu` to the test.
  rfl

/-- The distributional section of a section that is not locally integrable is zero. -/
theorem ofSection_eq_zero_of_not_locallyIntegrableSection
    (hu : ¬LocallyIntegrableSection I G u) : ofSection I G u = 0 :=
  dite_eq_right hu

/-- The distributional section of a section only depends on its readings almost everywhere where
they are defined: the analogue of Mathlib's `Distribution.ofFun_congr_ae`. -/
theorem ofSection_congr_ae {v : (x : M) → W x}
    (h : ∀ α, FirstJetBundle.localRep I G u α =ᵐ[(Module.finBasis ℝ E).addHaar.restrict
      ((extChartAt I α).target ∩ (extChartAt I α).symm ⁻¹' (trivializationAt G W α).baseSet)]
      FirstJetBundle.localRep I G v α) :
    ofSection I G u = ofSection I G v := by
  by_cases hu : LocallyIntegrableSection I G u
  · have hv : LocallyIntegrableSection I G v :=
      locallyIntegrableSection_def.2 fun α ↦ (hu.locallyIntegrableOn α).congr (h α)
    obtain ⟨A, hA, hAα⟩ := exists_chartCutoffs (I := I) (G := G) (W := W)
    ext φ
    rw [ofSection_apply hu, ofSection_apply hv,
      integralDensity_eq_sum hu A hA hAα φ
        (BundleTest.isCompact_tsupport φ) subset_rfl,
      integralDensity_eq_sum hv A hA hAα φ
        (BundleTest.isCompact_tsupport φ) subset_rfl]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [TestFunction.integralAgainstBilinCLM_congr_ae _ (ae_restrict_of_ae_restrict_of_subset
      (target_subset_inter_preimage_baseSet (A.chart α) (hA α) (hAα α)) (h α))]
  · rw [ofSection_eq_zero_of_not_locallyIntegrableSection hu,
      ofSection_eq_zero_of_not_locallyIntegrableSection fun hv ↦ hu
        (locallyIntegrableSection_def.2 fun α ↦ (hv.locallyIntegrableOn α).congr (h α).symm)]

/-! ### Linear operations on sections -/

/-- The distributional section of the zero section is zero. -/
@[simp]
theorem ofSection_zero :
    ofSection I G (fun x ↦ (0 : W x)) = 0 := by
  ext φ
  rw [ofSection_apply LocallyIntegrableSection.zero, zero_apply]
  simp only [map_zero]
  exact integralDensity_zero

/-- The distributional section of a sum of locally integrable sections is the sum of their
distributional sections. -/
theorem ofSection_add {u v : (x : M) → W x}
    (hu : LocallyIntegrableSection I G u) (hv : LocallyIntegrableSection I G v) :
    ofSection I G (fun x ↦ u x + v x) =
      ofSection I G u + ofSection I G v := by
  ext φ
  rw [add_apply, ofSection_apply (hu.add hv),
    ofSection_apply hu, ofSection_apply hv,
    ← integralDensity_add (hu.integrableDensity φ) (hv.integrableDensity φ)]
  congr 1
  funext x
  exact map_add (φ x) (u x) (v x)

/-- The distributional section of a sum of bundle tests is the sum of their distributional
sections. -/
@[simp]
theorem ofSection_coe_add (u v : BundleTest I G W) :
    ofSection I G (⇑u + ⇑v) =
      ofSection I G ⇑u + ofSection I G ⇑v :=
  ofSection_add (u.contMDiff.continuous.locallyIntegrableSection I)
    (v.contMDiff.continuous.locallyIntegrableSection I)

/-- The distributional section of a constant multiple of a section is the multiple of its
distributional section. -/
@[simp]
theorem ofSection_smul (u : (x : M) → W x) (a : ℝ) :
    ofSection I G (a • u) = a • ofSection I G u := by
  rw [Pi.smul_def]
  by_cases hu : LocallyIntegrableSection I G u
  · ext φ
    rw [smul_apply, ofSection_apply (hu.smul a),
      ofSection_apply hu, smul_eq_mul, ← integralDensity_smul]
    congr 1
    funext x
    exact map_smul (φ x) a (u x)
  · rcases eq_or_ne a 0 with rfl | ha
    · simp only [zero_smul]
      exact ofSection_zero
    · rw [ofSection_eq_zero_of_not_locallyIntegrableSection hu, smul_zero]
      refine ofSection_eq_zero_of_not_locallyIntegrableSection fun h ↦ hu ?_
      simpa [smul_smul, inv_mul_cancel₀ ha] using h.smul a⁻¹

/-- The distributional section of a finite sum of locally integrable sections is the sum of their
distributional sections. -/
theorem ofSection_sum {ι : Type*} (t : Finset ι) {u : ι → (x : M) → W x}
    (hu : ∀ i ∈ t, LocallyIntegrableSection I G (u i)) :
    ofSection I G (fun x ↦ ∑ i ∈ t, u i x) =
      ∑ i ∈ t, ofSection I G (u i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hu' (i : ι) (hi : i ∈ t) := hu i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [ofSection_add (hu a (Finset.mem_insert_self a t))
      (LocallyIntegrableSection.sum t hu'), ih hu']

end BundleDistribution

end Global

/-! ### Local representative of the distribution -/

variable {α : M}
  (c : OpenPartialHomeomorph M E) (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source)
  (hct : c.source ⊆ (trivializationAt (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle I M x) α).baseSet)
  (hcα : ∀ x ∈ c.source, c x = extChartAt I α x)
  [I.Boundaryless] [SigmaCompactSpace M] [FiniteDimensional ℝ G] in
include hcα in
/-- In a restriction of the preferred chart, the distribution of a locally integrable section
acts by integrating the test against the corresponding component of the local representative. -/
theorem chartDistributionCLM_ofSection_apply_apply (hu : LocallyIntegrableSection I G u)
    (φ : 𝓓(⟨c.target, c.open_target⟩, ℝ)) (v : G →L[ℝ] ℝ) :
    (𝒯 α).chartDistributionCLM c hc hct (BundleDistribution.ofSection I G u) φ v =
      ∫ y, φ y * v (FirstJetBundle.localRep I G u α y) ∂(Module.finBasis ℝ E).addHaar := by
  have hloc := hu.locallyIntegrableOn_target c hct hcα
  rw [Bundle.Trivialization.chartDistributionCLM_apply_apply, BundleDistribution.ofSection_apply hu,
    integralDensity_chartTestCLM c hc hct hcα hloc,
    TestFunction.integralAgainstBilinCLM_eq_integral hloc]
  simp

end TauCeti
