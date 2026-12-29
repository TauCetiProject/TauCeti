/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartCutoffs
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Pairing.Density
import TauCeti.Analysis.Distribution.TestFunction.Integral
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
and hence on the test space. When `G` is finite-dimensional, the local formula holds componentwise.
For each model covector `v : G →L[ℝ] ℝ`, the corresponding component acts on `ψ` by integrating
`ψ y * v (FirstJetBundle.localRep I G u α y)` against the Haar measure of the fixed model basis
(`TauCeti.chartDistributionCLM_ofSection_apply_apply`).

## Main declarations

* `TauCeti.BundleDistribution.ofSection`: the distributional section of a section, zero unless
  the section is locally integrable, with `TauCeti.BundleDistribution.ofSection_apply`,
  `TauCeti.BundleDistribution.ofSection_zero`, `TauCeti.BundleDistribution.ofSection_add` (for
  bundle tests `TauCeti.BundleDistribution.ofSection_coe_add`),
  `TauCeti.BundleDistribution.ofSection_smul` and `TauCeti.BundleDistribution.ofSection_sum`; it
  only depends on the readings almost everywhere (`TauCeti.BundleDistribution.ofSection_congr_ae`).
* `TauCeti.BundleDistribution.ofContMDiffSection`: the inclusion of the smooth sections into the
  distributional sections as a real-linear map, with
  `TauCeti.BundleDistribution.ofContMDiffSection_apply`.
* `TauCeti.BundleDistribution.smulLeftDualCLM_ofSection_of_locallyIntegrableSection`: the product of
  the distributional section of a locally integrable section `u` with a smooth function `f` is the
  distributional section of `f u`; for smooth sections,
  `TauCeti.BundleDistribution.smulLeftDualCLM_ofSection`.
* `TauCeti.integralDensity_chartTestCLM`: the pairing with a test extended through a restriction
  of a preferred chart.
* `TauCeti.chartDistributionCLM_ofSection_apply_apply`: the formula for each component when
  `G` is finite-dimensional.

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
    have hs := hct.trans (baseSet_trivializationAt_dualDensity _).le
    have hyt := c.toPartialEquiv.target_subset_inter_preimage_baseSet hs hcα hy
    have he : c.symm y = (extChartAt I α).symm y :=
      c.toPartialEquiv.symm_eq_extChartAt_symm (by
        rw [extChartAt_source]
        exact hs.trans inter_subset_left) hcα hy
    rw [RoughDensity.inChartAt_pairing _ _ _ hyt.1 hyt.2, ← he,
      Bundle.Trivialization.chartTestCLM_apply_of_mem _ _ _ _ _ hx, c.right_inv hy,
      Trivialization.symmL_apply _ (hct hx), Trivialization.apply_mk_symm _ (hct hx),
      FirstJetBundle.localRep_apply, he]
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
    ((hs.trans hct).trans ((baseSet_trivializationAt_dualDensity α).le.trans inter_subset_left))]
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
        have h := hct (hs (subset_tsupport _ hx))
        rw [baseSet_trivializationAt_dualDensity] at h
        exact h.1,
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
    (hu.locallyIntegrableOn_target (A.chart α).toPartialEquiv
      ((hA α).trans (baseSet_trivializationAt_dualDensity _).le) (hAα α)) _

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
      ((A.chart α).toPartialEquiv.target_subset_inter_preimage_baseSet
        ((hA α).trans (baseSet_trivializationAt_dualDensity _).le) (hAα α)) (h α))]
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

variable (I G W) in
/-- The inclusion of the smooth sections of `W` into the distributional sections, `u ↦ ofSection u`,
as a real-linear map. -/
def ofContMDiffSection : Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] BundleDistribution I M G W where
  toFun u := ofSection I G u
  map_add' u v := ofSection_add (u.contMDiff.continuous.locallyIntegrableSection I)
    (v.contMDiff.continuous.locallyIntegrableSection I)
  map_smul' a u := ofSection_smul u a

@[simp]
theorem ofContMDiffSection_apply (u : Cₛ^∞⟮I; G, W⟯) :
    ofContMDiffSection I G W u = ofSection I G u :=
  (rfl)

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

/-- The product of the distributional section of a locally integrable section `u` with a smooth
function `f` is the distributional section of `f u`: `∫ φ (f u) = ∫ (f φ) (u)`. -/
theorem smulLeftDualCLM_ofSection_of_locallyIntegrableSection (f : C^∞⟮I, M; ℝ⟯)
    (hu : LocallyIntegrableSection I G u) :
    BundleTest.smulLeftDualCLM f (ofSection I G u) = ofSection I G fun x ↦ f x • u x := by
  ext φ
  rw [BundleTest.smulLeftDualCLM_apply, ofSection_apply hu,
    ofSection_apply (hu.continuous_smul f.contMDiff.continuous)]
  congr 1
  funext x
  simp

/-- The product of the distributional section of a smooth section `u` with a smooth function `f` is
the distributional section of `f u`. -/
@[simp]
theorem smulLeftDualCLM_ofSection (f : C^∞⟮I, M; ℝ⟯) (u : Cₛ^∞⟮I; G, W⟯) :
    BundleTest.smulLeftDualCLM f (ofSection I G u) = ofSection I G ⇑(f • u) := by
  rw [smulLeftDualCLM_ofSection_of_locallyIntegrableSection f
    (u.contMDiff.continuous.locallyIntegrableSection I)]
  congr 1
  funext x
  simp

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
  have hloc := hu.locallyIntegrableOn_target c.toPartialEquiv
    (hct.trans (baseSet_trivializationAt_dualDensity _).le) hcα
  rw [Bundle.Trivialization.chartDistributionCLM_apply_apply, BundleDistribution.ofSection_apply hu,
    integralDensity_chartTestCLM c hc hct hcα hloc,
    TestFunction.integralAgainstBilinCLM_eq_integral hloc]
  simp

end TauCeti
